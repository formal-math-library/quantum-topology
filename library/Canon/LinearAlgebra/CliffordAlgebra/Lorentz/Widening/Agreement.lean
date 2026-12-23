import Canon.LinearAlgebra.CliffordAlgebra.Lorentz

noncomputable section

namespace Lorentz.Agreement

/-- Two is invertible in `ℝ`, so that the associated bilinear form is defined. -/
local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- In `Canon.LinearAlgebra.CliffordAlgebra.Lorentz`, the associated bilinear form of the
Minkowski form is `∑ᵢ ηᵢ vᵢ wᵢ` with `η₀ = 1` and `ηᵢ = -1` for `i ≠ 0`.
Catalogue: qt-def-minkowski-space. -/
theorem associated_minkowskiForm_apply (n : ℕ) (v w : Fin n → ℝ) :
    QuadraticMap.associated (minkowskiForm n) v w =
      ∑ i : Fin n, (if (i : ℕ) = 0 then (1 : ℝ) else -1) * (v i * w i) := by
  rw [QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul]
  simp only [minkowskiForm, QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [one_smul, neg_smul, invOf_eq_inv] <;> ring

/-- In `Canon.LinearAlgebra.CliffordAlgebra.Lorentz`, the associated bilinear form of the
Minkowski form on the standard basis: `⟨e₀, e₀⟩ = 1`, `⟨eμ, eμ⟩ = -1` for `μ ≠ 0`, and
`⟨eμ, eν⟩ = 0` for `μ ≠ ν`; the printed inner product of signature `(1, n-1)`, time index `0`.
Catalogue: qt-def-minkowski-space. -/
theorem associated_minkowskiForm_single (n : ℕ) (μ ν : Fin n) :
    QuadraticMap.associated (minkowskiForm n) (Pi.single μ 1) (Pi.single ν 1) =
      if μ = ν then (if (μ : ℕ) = 0 then (1 : ℝ) else -1) else 0 := by
  rw [associated_minkowskiForm_apply]
  by_cases h : μ = ν
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single μ]
    · simp only [Pi.single_eq_same, mul_one]
    · intro b _ hb
      simp only [Pi.single_apply, hb, if_false, mul_zero]
    · intro hμ
      exact absurd (Finset.mem_univ μ) hμ
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = μ
    · subst hi
      simp only [Pi.single_apply, h, if_false, mul_zero]
    · simp only [Pi.single_apply, hi, if_false, zero_mul, mul_zero]

/-- In `Canon.LinearAlgebra.CliffordAlgebra.Lorentz`, the associated bilinear form of the
Minkowski form is the bilinear form of the matrix `η = diag(1, -1, …, -1)`.
Catalogue: qt-def-minkowski-space. -/
theorem associated_minkowskiForm_eq_toLinearMap₂' (n : ℕ) :
    QuadraticMap.associated (minkowskiForm n) =
      Matrix.toLinearMap₂' ℝ
        (Matrix.diagonal fun i : Fin n => if (i : ℕ) = 0 then (1 : ℝ) else -1) := by
  refine LinearMap.ext₂ fun v w => ?_
  rw [associated_minkowskiForm_apply, Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- In `Canon.LinearAlgebra.CliffordAlgebra.Lorentz`, a linear automorphism lies in the Lorentz
group iff it preserves the associated (polar) bilinear form of the Minkowski form.
Catalogue: qt-def-minkowski-space. -/
theorem mem_orthogonalGroup_iff_associated (n : ℕ) (g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    g ∈ orthogonalGroup n ↔ ∀ v w : Fin n → ℝ,
      QuadraticMap.associated (minkowskiForm n) (g v) (g w) =
        QuadraticMap.associated (minkowskiForm n) v w := by
  constructor
  · intro hg v w
    have hg' : ∀ u, minkowskiForm n (g u) = minkowskiForm n u := hg
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, ← map_add, hg', hg', hg']
  · intro h v
    change minkowskiForm n (g v) = minkowskiForm n v
    rw [← QuadraticMap.associated_eq_self_apply ℝ (minkowskiForm n) (g v), h,
      QuadraticMap.associated_eq_self_apply]

/-- In `Canon.LinearAlgebra.CliffordAlgebra.Lorentz`, a linear automorphism lies in the Lorentz
group iff its matrix `A` satisfies `Aᵀ η A = η` with `η = diag(1, -1, …, -1)`.
Catalogue: qt-def-minkowski-space. -/
theorem mem_orthogonalGroup_iff_matrix (n : ℕ) (g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    g ∈ orthogonalGroup n ↔
      Matrix.transpose (LinearMap.toMatrix' (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) *
          Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then (1 : ℝ) else -1) *
          LinearMap.toMatrix' (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then (1 : ℝ) else -1) := by
  rw [mem_orthogonalGroup_iff_associated, associated_minkowskiForm_eq_toLinearMap₂']
  set η : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then (1 : ℝ) else -1)
  set B : LinearMap.BilinForm ℝ (Fin n → ℝ) := Matrix.toLinearMap₂' ℝ η
  have key : (∀ v w : Fin n → ℝ, B (g v) (g w) = B v w) ↔
      B.compl₁₂ (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = B :=
    ⟨fun h => LinearMap.ext₂ h, fun h v w => LinearMap.congr_fun₂ h v w⟩
  rw [key, ← (LinearMap.toMatrix₂' ℝ).injective.eq_iff, LinearMap.toMatrix₂'_compl₁₂]
  simp only [B, LinearMap.toMatrix'_toLinearMap₂']

end Lorentz.Agreement
