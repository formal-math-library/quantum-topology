import Canon.Lemmas.RingTheory.OreFractionField
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The skew field of fractions of an Ore domain inside a division ring

Let `T` be an Ore domain and `f` an injective homomorphism from `T` to a division ring `D`. The
extension of `f` to the skew field of fractions of `T` identifies it with the set of the
fractions `f a * (f b)⁻¹` in `D`. When that set is the carrier of a subalgebra `S` of `D`, this
gives an isomorphism from the skew field of fractions onto `S`.

## Main definitions

* `OreLocalization.equivSubalgebra`: the isomorphism from the skew field of fractions of `T` onto
  a subalgebra of `D` whose elements are exactly the fractions of elements of the image of `T`.
-/

open scoped nonZeroDivisors

namespace OreLocalization

variable {T : Type*} [Ring T] [Nontrivial T] [NoZeroDivisors T] [OreSet T⁰]
  {K : Type*} [CommRing K] [Algebra K T] {D : Type*} [DivisionRing D] [Algebra K D]

/-- The extension of an injective homomorphism `f` to the skew field of fractions takes its
values in any subalgebra that contains the right fractions of the values of `f`. -/
theorem liftInjective_mem (f : T →ₐ[K] D) (hf : Function.Injective f) (S : Subalgebra K D)
    (hore : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v)
    (hS : ∀ a b : T, b ≠ 0 → f a * (f b)⁻¹ ∈ S) (y : OreLocalization T⁰ T) :
    liftInjective f hf y ∈ S := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_mul_inv hore y
  rw [map_mul, map_inv₀, liftInjective_numeratorHom, liftInjective_numeratorHom]
  exact hS a b hb

/-- The isomorphism from the skew field of fractions of an Ore domain `T` onto a subalgebra `S`
of a division ring, when `S` consists exactly of the right fractions `f a * (f b)⁻¹` of the
values of an injective homomorphism `f` from `T`. -/
noncomputable def equivSubalgebra (f : T →ₐ[K] D) (hf : Function.Injective f)
    (S : Subalgebra K D)
    (hore : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v)
    (hS : ∀ x, x ∈ S ↔ ∃ a b : T, b ≠ 0 ∧ x = f a * (f b)⁻¹) :
    OreLocalization T⁰ T ≃ₐ[K] S :=
  AlgEquiv.ofBijective
    ((liftInjective f hf).codRestrict S
      (liftInjective_mem f hf S hore fun a b hb => (hS _).2 ⟨a, b, hb, rfl⟩))
    ⟨fun y z h => liftInjective_injective f hf (congrArg Subtype.val h), fun x => by
      obtain ⟨a, b, hb, hx⟩ := (hS x).1 x.2
      refine ⟨numeratorHom a * (numeratorHom b)⁻¹, Subtype.ext ?_⟩
      change liftInjective f hf (numeratorHom a * (numeratorHom b)⁻¹) = x
      rw [map_mul, map_inv₀, liftInjective_numeratorHom, liftInjective_numeratorHom, hx]⟩

end OreLocalization
