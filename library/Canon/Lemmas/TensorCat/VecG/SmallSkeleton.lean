import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecG.Tensor
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Isomorphism classes and chain conditions in `Vec_G^ω`

For every group `G`, every field `k` and every 3-cocycle `ω`:

* `TensorCat.VecG.exists_iso_fin`: every object of `Vec_G^ω` is isomorphic to one whose basis
  is indexed by an initial segment of the natural numbers.
* `TensorCat.VecG.small_skeleton`, `TensorCat.VecG.small_of_small_skeleton`: the isomorphism
  classes of objects of `Vec_G^ω` form a set, for the universe of the ground field, exactly
  when `G` is small for that universe.
* `TensorCat.VecG.isNoetherianObject`: every object of `Vec_G^ω` is noetherian.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Every object of `Vec_G^ω` is isomorphic to one whose basis is indexed by `Fin n`. -/
theorem exists_iso_fin (X : VecG k ω) :
    ∃ (n : ℕ) (d : Fin n → G), Nonempty (X ≅ Obj.of k ω (Fin n) d) :=
  ⟨Fintype.card X.ι, fun t => X.deg ((Fintype.equivFin X.ι).symm t),
    ⟨monoIso (Y := Obj.of k ω (Fin (Fintype.card X.ι))
      fun t => X.deg ((Fintype.equivFin X.ι).symm t)) (Fintype.equivFin X.ι)
      (fun i => congrArg X.deg ((Fintype.equivFin X.ι).symm_apply_apply i)) fun _ => 1⟩⟩

/-- The isomorphism classes of objects of `Vec_G^ω` form a set, for the universe of the
ground field, when `G` is small for that universe. -/
theorem small_skeleton [Small.{u} G] : Small.{u} (Skeleton (VecG k ω)) := by
  let f : (Σ n : ℕ, Fin n → G) → Skeleton (VecG k ω) := fun p =>
    toSkeleton (Obj.of k ω (Fin p.1) p.2)
  have hf : Function.Surjective f := fun x => by
    obtain ⟨n, d, ⟨e⟩⟩ := exists_iso_fin ω ((fromSkeleton (VecG k ω)).obj x)
    exact ⟨⟨n, d⟩, (congr_toSkeleton_of_iso e).symm.trans (toSkeleton_fromSkeleton_obj x)⟩
  exact small_of_surjective hf

/-- If the isomorphism classes of objects of `Vec_G^ω` form a set, for the universe of the
ground field, then `G` is small for that universe: the one-dimensional objects of distinct
degrees are not isomorphic. -/
theorem small_of_small_skeleton (h : Small.{u} (Skeleton (VecG k ω))) : Small.{u} G := by
  have hf : Function.Injective fun g : G => toSkeleton (single k ω g) := fun g g' hgg' =>
    single_iso_iff.1 (toSkeleton_eq_toSkeleton_iff.1 hgg')
  exact small_of_injective hf

/-- Every object of `Vec_G^ω` is noetherian: it has finite length. -/
theorem isNoetherianObject (X : VecG k ω) : IsNoetherianObject X := by
  have hT : IsTensor k (VecG k ω) := isTensor
  let _ := IsLocallyFinite.toAbelian k (VecG k ω)
  exact ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
    (hT.hasFiniteLength X)).2

end VecG

end TensorCat
