import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorGenerators

/-!
# Values of left adjoints generate

Let `L m` be functors between the homotopy categories of two presentable stable
infinity-categories, for `m` in a small set, each with a right adjoint.  If an object into which
there are no maps from the values of the `L m` is zero, then these values generate the target under
small colimits.

## Main results

* `SatakeTheory.Tori.generatesUnderColimits_of_adjunctions`: the generation.
* `SatakeTheory.Tori.generatesUnderColimits_of_preservesSmallColimits`: the same for maps that
  preserve small colimits.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open Limits (IsZero)

namespace SatakeTheory.Tori

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- **Values of left adjoints generate** a presentable stable infinity-category if they detect its
zero objects. -/
theorem generatesUnderColimits_of_adjunctions (hC : IsStableCategory C)
    (hCp : InfinityCat.IsPresentable.{w} C) (hD : IsStableCategory D)
    (hDp : InfinityCat.IsPresentable.{w} D) {M : Type*} [Small.{w} M]
    {L : M → hoFunctor.obj D ⥤ hoFunctor.obj C} {R : M → hoFunctor.obj C ⥤ hoFunctor.obj D}
    (adj : ∀ m, L m ⊣ R m)
    (h : ∀ Z : hoFunctor.obj C, (∀ m N, Subsingleton ((L m).obj N ⟶ Z)) → IsZero Z) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s | ∃ m N, Nonempty ((L m).obj N ≅ hoObj s)} := by
  obtain ⟨ι, r, hr⟩ := exists_orthogonal_family hD hDp
  choose s hs using fun q : M × ι =>
    Truncated.HomotopyCategory.mk_surjective ((L q.1).obj (hoObj (r q.2)))
  refine (generatesUnderColimits_of_orthogonal hC hCp s fun Z hZ => ?_).mono ?_
  · have hR : ∀ m, IsZero ((R m).obj (hoObj Z)) := fun m => by
      obtain ⟨Y, hY⟩ := Truncated.HomotopyCategory.mk_surjective ((R m).obj (hoObj Z))
      rw [← hY]
      refine hr Y fun i => ?_
      have h₁ : Subsingleton ((L m).obj (hoObj (r i)) ⟶ hoObj Z) := hs (m, i) ▸ hZ (m, i)
      have h₂ := ((adj m).homEquiv (hoObj (r i)) (hoObj Z)).symm.subsingleton
      rwa [← hY] at h₂
    obtain ⟨z₀, hz₀⟩ := hC.exists_zero
    exact isZeroVertex_of_iso ((isZero_hoObj hz₀).iso (h _ fun m N =>
      ((adj m).homEquiv N (hoObj Z)).subsingleton_congr.2 ⟨(hR m).eq_of_tgt⟩)) hz₀
  · rintro _ ⟨q, rfl⟩
    exact ⟨q.1, hoObj (r q.2), ⟨eqToIso (hs q).symm⟩⟩

/-- **Values of maps that preserve small colimits generate** a presentable stable
infinity-category if they detect its zero objects. -/
theorem generatesUnderColimits_of_preservesSmallColimits (hC : IsStableCategory C)
    (hCp : InfinityCat.IsPresentable.{w} C) (hD : IsStableCategory D)
    (hDp : InfinityCat.IsPresentable.{w} D) {M : Type*} [Small.{w} M] {f : M → (D ⟶ C)}
    (hf : ∀ m, PreservesSmallColimits.{w} (f m))
    (h : ∀ Z : hoFunctor.obj C,
      (∀ m N, Subsingleton ((hoFunctor.map (f m)).toFunctor.obj N ⟶ Z)) → IsZero Z) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s | ∃ m N, Nonempty ((hoFunctor.map (f m)).toFunctor.obj N ≅ hoObj s)} := by
  choose G hG using fun m => exists_adjunction_of_overObjects
    (C := ⟨D, inferInstance⟩) (D := ⟨C, inferInstance⟩) (ObjectProperty.homMk (f m))
    (exists_isStronglyFinal_overObjects hDp (hasSmallFillers_of_locallySmall hCp.2.1) (f m)
      ((preservesSmallColimits_iff _).1 (hf m)))
  exact generatesUnderColimits_of_adjunctions hC hCp hD hDp
    (fun m => (hG m).some.homotopyCategoryAdjunction) h

end SatakeTheory.Tori
