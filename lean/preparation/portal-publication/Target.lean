import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let M := Matrix (Fin n) (Fin n) ℂ
    let inner (v w : Fin n → ℂ) : ℂ :=
      Finset.univ.sum (fun i => star (v i) * w i)
    let ketbra (v w : Fin n → ℂ) : M := Matrix.vecMulVec v (star w)
    let sandwich (K A : M) : M := K * A * Matrix.conjTranspose K
    let matrixUnit (i j : Fin n) : M :=
      fun a b => if a = i ∧ b = j then 1 else 0
    let cp (F : M → M) : Prop :=
      let choi : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
        fun p q => F (matrixUnit p.1 q.1) p.2 q.2
      Matrix.conjTranspose choi = choi ∧
        ∀ w : Fin n × Fin n → ℂ,
          0 ≤ (Finset.univ.sum (fun p => star (w p) * (Matrix.mulVec choi w) p)).re
    let elementaryInverse (t : ℝ) (x y : Fin n → ℂ) (A : M) : M :=
      let R : M := 1 + ((Real.sqrt (1 - t) : ℂ)⁻¹ - 1) • ketbra x x
      let B : M := ketbra (Matrix.mulVec R y) x
      let d : ℝ := 1 - t * (1 - Complex.normSq (inner x y))
      sandwich R A - (↑(t / d) : ℂ) • sandwich B A
    ∀ (Φ : M →ₗ[ℂ] M) (x y : Fin n → ℂ),
      cp Φ →
      (∀ A : M, Matrix.trace (Φ A) = Matrix.trace A) →
      inner x x = 1 → inner y y = 1 →
      (∀ c : ℂ, y ≠ c • x) → inner x y ≠ 0 →
      ∀ h : ℝ, 0 < h → h < 1 →
        cp (fun A => Φ (elementaryInverse h x y A)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ h →
          cp (fun A => Φ (elementaryInverse t x y A))
