/-
Isomorphism classes and chain conditions in the finite-dimensional representations of a group.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.TrivialRep
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Isomorphism classes and chain conditions in `FDRep k G`

For a field `k` and a group `G` in the same universe:

* `TensorCat.fdRep_exists_iso_fin`: every finite-dimensional representation of a monoid is
  isomorphic to a representation on a space of coordinates `Fin n → k`.
* `TensorCat.fdRep_small_skeleton`: the isomorphism classes of finite-dimensional
  representations form a set.
* `TensorCat.fdRep_isNoetherianObject`: every finite-dimensional representation of a group is a
  noetherian object; it has finite length.
-/

universe u

open CategoryTheory

namespace TensorCat

section Monoid

variable (k : Type u) [Field k] (G : Type u) [Monoid G]

/-- Every finite-dimensional representation is isomorphic to a representation on a space of
coordinates `Fin n → k`: the coordinates in a basis carry the action over. -/
theorem fdRep_exists_iso_fin (V : FDRep k G) :
    ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), Nonempty (V ≅ FDRep.of ρ) := by
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  refine ⟨Module.finrank k V, (e.conjRingEquiv : Module.End k V →* _).comp V.ρ,
    ⟨Action.mkIso e.toFGModuleCatIso fun g => ?_⟩⟩
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change e (V.ρ g x) = e (V.ρ g (e.symm (e x)))
  rw [e.symm_apply_apply]

/-- The isomorphism classes of finite-dimensional representations of `G` over `k` form a
set, for the universe of `k` and `G`. -/
theorem fdRep_small_skeleton : Small.{u} (Skeleton (FDRep k G)) := by
  let f : (Σ n : ℕ, Representation k G (Fin n → k)) → Skeleton (FDRep k G) := fun p =>
    toSkeleton (FDRep.of p.2)
  have hf : Function.Surjective f := fun x => by
    obtain ⟨n, ρ, ⟨e⟩⟩ := fdRep_exists_iso_fin k G ((fromSkeleton (FDRep k G)).obj x)
    exact ⟨⟨n, ρ⟩, (congr_toSkeleton_of_iso e).symm.trans (toSkeleton_fromSkeleton_obj x)⟩
  exact small_of_surjective hf

end Monoid

section Group

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- Every finite-dimensional representation of a group is a noetherian object: it has finite
length. -/
theorem fdRep_isNoetherianObject (X : FDRep k G) : IsNoetherianObject X :=
  ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
    (IsLocallyFinite.hasFiniteLength (k := k) X)).2

end Group

end TensorCat
