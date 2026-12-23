import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Minkowski space

Minkowski space `ℝ^{1,n-1}` is the space of real `n`-tuples with its standard basis
`e₀, …, e_{n-1}` and the symmetric bilinear form of Lorentz signature for which the basis is
orthogonal, `e₀` has square `1` and the other basis vectors have square `-1`. Its group of linear
isometries is the orthogonal group `O_{1,n-1}`.

## Main definitions

* `MinkowskiSpace.form n`: the bilinear form of `ℝ^{1,n-1}` on `Fin n → ℝ`.
* `MinkowskiSpace.orthogonalGroup n`: the group `O_{1,n-1}` of its linear isometries.
-/

namespace MinkowskiSpace

/-- Minkowski space `ℝ^{1,n-1}`: the real vector space `Fin n → ℝ` with its standard basis
`e₀, …, e_{n-1}`, carrying the symmetric bilinear form `⟨·, ·⟩` given on basis vectors by
`⟨e₀, e₀⟩ = 1`, `⟨eᵢ, eᵢ⟩ = -1` for `1 ≤ i ≤ n - 1`, and `⟨e_μ, e_ν⟩ = 0` for `μ ≠ ν`; this
declaration is that form, so `⟨v, w⟩ = v₀ w₀ - v₁ w₁ - ⋯ - v_{n-1} w_{n-1}`.
Convention: `n = 0` is allowed and gives the zero form on the zero space.
See more: freed-hopkins-reflection-positivity-invertible-phases p.107 -/
noncomputable def form (n : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)

/-- The orthogonal group `O_{1,n-1}`: the group of isometries of Minkowski space `ℝ^{1,n-1}`,
that is, of the invertible linear maps `A` of `Fin n → ℝ` with `⟨A v, A w⟩ = ⟨v, w⟩` for all
vectors `v` and `w`.
See more: freed-hopkins-reflection-positivity-invertible-phases p.107 -/
noncomputable def orthogonalGroup (n : ℕ) : Subgroup ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) where
  carrier := {A | ∀ v w, form n (A v) (A w) = form n v w}
  one_mem' _ _ := rfl
  mul_mem' {A B} hA hB v w := (hA (B v) (B w)).trans (hB v w)
  inv_mem' {A} hA v w := by
    have h := hA (A.symm v) (A.symm w)
    rw [A.apply_symm_apply, A.apply_symm_apply] at h
    exact h.symm

end MinkowskiSpace
