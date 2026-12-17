import Target

open Matrix Finset
open scoped ComplexOrder

private abbrev Qubit := Fin 2
private abbrev Mat := Matrix Qubit Qubit ℂ
private abbrev ChoiIndex := Qubit × Qubit

private noncomputable def innerValue (v w : Qubit → ℂ) : ℂ :=
  ∑ i, star (v i) * w i

private noncomputable def ketbra (v w : Qubit → ℂ) : Mat :=
  Matrix.vecMulVec v (star w)

private noncomputable def sandwich (K A : Mat) : Mat :=
  K * A * Matrix.conjTranspose K

private theorem sandwich_apply (K A : Mat) (i j : Qubit) :
    sandwich K A i j = ∑ b : Qubit, (∑ a : Qubit, K i a * A a b) * star (K j b) := by
  simp only [sandwich, Matrix.mul_apply, Matrix.conjTranspose_apply]

private def matrixUnit (i j : Qubit) : Mat := fun a b =>
  if a = i ∧ b = j then 1 else 0

private noncomputable def choi (F : Mat → Mat) : Matrix ChoiIndex ChoiIndex ℂ := fun p q =>
  F (matrixUnit p.1 q.1) p.2 q.2

private def cp (F : Mat → Mat) : Prop :=
  (choi F).conjTranspose = choi F ∧
    ∀ w : ChoiIndex → ℂ, 0 ≤ (∑ p, star (w p) * ((choi F).mulVec w) p).re

private theorem cp_of_psd {F : Mat → Mat} (h : (choi F).PosSemidef) : cp F :=
  ⟨h.isHermitian, fun w => (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg w)).1⟩

private noncomputable def x : Qubit → ℂ := ![1, 0]
private noncomputable def y : Qubit → ℂ := ![3 / 5, 4 / 5]

private noncomputable def K : Mat := !![1 / 2, 0; 0, 1]
private noncomputable def Y : Mat := !![3 / 5, 0; 4 / 5, 0]

private noncomputable def channel : Mat →ₗ[ℂ] Mat where
  toFun A := sandwich K A + (3 / 4 : ℂ) • sandwich Y A
  map_add' A B := by
    simp only [sandwich, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' r A := by
    simp only [RingHom.id_apply, sandwich, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_smul, mul_comm r]

private theorem choi_sandwich (K : Mat) :
    choi (sandwich K) = Matrix.vecMulVec (fun p : ChoiIndex => K p.2 p.1)
      (star (fun p : ChoiIndex => K p.2 p.1)) := by
  apply Matrix.ext
  intro p q
  simp [choi, sandwich, matrixUnit, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec, mul_ite, ite_mul, ite_and]

private theorem channel_cp : cp channel := by
  apply cp_of_psd
  have eq : choi channel = choi (sandwich K) + (3 / 4 : ℝ) • choi (sandwich Y) := by
    apply Matrix.ext
    intro p q
    simp [choi, channel, Complex.real_smul, Matrix.smul_apply]
  rw [eq, choi_sandwich, choi_sandwich]
  exact (posSemidef_vecMulVec_self_star _).add
    ((posSemidef_vecMulVec_self_star _).smul (by norm_num))

private theorem channel_trace (A : Mat) : (channel A).trace = A.trace := by
  norm_num [channel, sandwich_apply, K, Y, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, map_ofNat]
  ring

private noncomputable def R (t : ℝ) : Mat :=
  1 + ((Real.sqrt (1 - t) : ℂ)⁻¹ - 1) • ketbra x x

private noncomputable def B (t : ℝ) : Mat := ketbra (Matrix.mulVec (R t) y) x

private noncomputable def denom (t : ℝ) : ℝ := 1 - t * (1 - Complex.normSq (innerValue x y))

private noncomputable def elementaryInverse (t : ℝ) (A : Mat) : Mat :=
  sandwich (R t) A - (↑(t / denom t) : ℂ) • sandwich (B t) A

private theorem x_unit : innerValue x x = 1 := by norm_num [innerValue, x, Fin.sum_univ_two]

private theorem y_unit : innerValue y y = 1 := by
  norm_num [innerValue, y, Fin.sum_univ_two, map_ofNat]

private theorem y_independent (r : ℂ) : y ≠ r • x := by
  intro eq
  have h := congrFun eq (1 : Qubit)
  norm_num [x, y] at h

private theorem xy_nonorthogonal : innerValue x y ≠ 0 := by
  norm_num [innerValue, x, y, Fin.sum_univ_two]

private theorem sqrt_high : Real.sqrt (1 - 3 / 4) = 1 / 2 := by
  rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_low : Real.sqrt (1 - 7 / 16) = 3 / 4 := by
  rw [show (1 - 7 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem R_high : R (3 / 4) = !![2, 0; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R, sqrt_high, ketbra, Matrix.vecMulVec, x, Matrix.smul_apply, Matrix.one_apply]

private theorem R_low : R (7 / 16) = !![4 / 3, 0; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R, sqrt_low, ketbra, Matrix.vecMulVec, x, Matrix.smul_apply, Matrix.one_apply]

private theorem B_high : B (3 / 4) = !![6 / 5, 0; 4 / 5, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B, R_high, ketbra, Matrix.vecMulVec,
    x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem B_low : B (7 / 16) = !![4 / 5, 0; 4 / 5, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B, R_low, ketbra, Matrix.vecMulVec,
    x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem denom_high : denom (3 / 4) = 13 / 25 := by
  norm_num [denom, innerValue, x, y, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.div_re, Complex.div_im, Complex.normSq]

private theorem denom_low : denom (7 / 16) = 18 / 25 := by
  norm_num [denom, innerValue, x, y, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.div_re, Complex.div_im, Complex.normSq]

private theorem high_identity (A : Mat) : channel (elementaryInverse (3 / 4) A) = A := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [channel, elementaryInverse, R_high, B_high, denom_high,
    sandwich_apply, K, Y, Matrix.smul_apply, Fin.sum_univ_two, map_ofNat] <;> ring

private theorem high_cp : cp (fun A => channel (elementaryInverse (3 / 4) A)) := by
  apply cp_of_psd
  simp_rw [high_identity]
  have hi : choi (fun A : Mat => A) = choi (sandwich 1) := by
    apply Matrix.ext
    intro p q
    simp [choi, sandwich]
  rw [hi, choi_sandwich]
  exact posSemidef_vecMulVec_self_star _

private noncomputable def testVector (p : ChoiIndex) : ℂ :=
  (!![12, -9; 0, -8] : Mat) p.1 p.2

private theorem low_quadratic :
    (∑ p, star (testVector p) *
      ((choi (fun A => channel (elementaryInverse (7 / 16) A))).mulVec testVector) p).re =
      -7 / 2 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, testVector, choi, matrixUnit, channel,
    elementaryInverse, R_low, B_low, denom_low, sandwich_apply, K, Y, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Complex.div_re, Complex.div_im, Complex.normSq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro rule
  have h := rule 2 (by decide) channel x y channel_cp channel_trace
    x_unit y_unit y_independent xy_nonorthogonal (3 / 4) (by norm_num) (by norm_num)
    high_cp (7 / 16) (by norm_num) (by norm_num)
  change cp (fun A => channel (elementaryInverse (7 / 16) A)) at h
  have bad := h.2 testVector
  rw [low_quadratic] at bad
  norm_num at bad
