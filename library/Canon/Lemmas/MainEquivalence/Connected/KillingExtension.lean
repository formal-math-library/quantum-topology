/-
The Killing form and extensions of the field.
-/
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Killing form under extensions of the field

A semilinear homomorphism of Lie algebras that carries a basis to a basis keeps the Killing form, so
the one Lie algebra is Killing if and only if the other is.

## Main results

* `LieAlgebra.killingForm_apply_of_basis`, `LieAlgebra.isKilling_iff_of_basis`.
-/

open Module

namespace LieAlgebra

/-- A semilinear homomorphism of Lie algebras that carries a basis to a basis keeps the Killing
form. -/
theorem killingForm_apply_of_basis {R S L M ι : Type*} [CommRing R] [CommRing S]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra S M] [Fintype ι] {ρ : R →+* S}
    {θ : L →ₛₗ[ρ] M} (hθ : ∀ u v, θ ⁅u, v⁆ = ⁅θ u, θ v⁆) (b : Basis ι R L) {c : Basis ι S M}
    (hb : ∀ i, θ (b i) = c i) (u v : L) :
    killingForm S M (θ u) (θ v) = ρ (killingForm R L u v) := by
  classical
  have h1 (w : L) (i : ι) : c.repr (θ w) i = ρ (b.repr w i) := by
    have h2 : θ w = ∑ j, ρ (b.repr w j) • c j := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smulₛₗ, hb]
    rw [h2, c.repr_sum_self]
  have h2 (w : L) : LinearMap.toMatrix c c (LieAlgebra.ad S M (θ w)) =
      (LinearMap.toMatrix b b (LieAlgebra.ad R L w)).map ρ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, ← h1,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, hθ, hb]
  rw [killingForm_apply_apply, killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace S c, LinearMap.trace_eq_matrix_trace R b,
    LinearMap.toMatrix_comp c c c, LinearMap.toMatrix_comp b b b, h2, h2, ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace ρ.toAddMonoidHom _).symm

/-- A Lie algebra is Killing if and only if the determinant of its Killing form is not zero. -/
theorem isKilling_iff_det_ne_zero {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Fintype ι] [DecidableEq ι] (b : Basis ι K L) :
    IsKilling K L ↔ (LinearMap.BilinForm.toMatrix b (killingForm K L)).det ≠ 0 := by
  rw [← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
  refine ⟨fun _ => IsKilling.killingForm_nondegenerate K L, fun h => ⟨?_⟩⟩
  exact LieSubmodule.toSubmodule_injective ((LieIdeal.coe_killingCompl_top K L).trans
    (LinearMap.separatingLeft_iff_ker_eq_bot.1 h.1))

/-- **Extensions of the field keep Killing Lie algebras**, in both directions. -/
theorem isKilling_iff_of_basis {R S L M ι : Type*} [Field R] [Field S]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra S M] [Fintype ι] {ρ : R →+* S}
    {θ : L →ₛₗ[ρ] M} (hθ : ∀ u v, θ ⁅u, v⁆ = ⁅θ u, θ v⁆) (b : Basis ι R L) {c : Basis ι S M}
    (hb : ∀ i, θ (b i) = c i) : IsKilling S M ↔ IsKilling R L := by
  classical
  rw [isKilling_iff_det_ne_zero c, isKilling_iff_det_ne_zero b, not_iff_not]
  have h1 : LinearMap.BilinForm.toMatrix c (killingForm S M) =
      (LinearMap.BilinForm.toMatrix b (killingForm R L)).map ρ := by
    ext i j
    rw [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
      ← killingForm_apply_of_basis hθ b hb, hb, hb]
  rw [h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_eq_zero]

end LieAlgebra
