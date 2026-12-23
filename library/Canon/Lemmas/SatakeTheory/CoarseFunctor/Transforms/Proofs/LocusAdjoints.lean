import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointRestrictions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SlicePush

/-!
# Direct images of crystals from covers of loci

## Main results

* `SatakeTheory.IsLocusCover.isRightAdjoint_pull`: the direct images.
* `SatakeTheory.IsLocusCover.isIso_unit`: they restrict to the given crystals.
* `SatakeTheory.IsLocusCover.nonempty_pull_iso`: their values at the points of the cover.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.Transforms
  SatakeTheory.Transforms.Crystals

namespace SatakeTheory.IsLocusCover

variable {k : Type u} [Field k] [CharZero k] {S Q B : ClassicalPrestack k}
  {q : S.toBasedCategory ⥤ᵇ Q.toBasedCategory} {U : Set Q.obj} (hq : IsLocusCover q U)
include hq

/-- **Crystals on a cover of a locus** have direct images. -/
theorem isRightAdjoint_pull : (pull q).IsRightAdjoint :=
  Functor.IsUniversalArrowTo.isRightAdjoint fun K =>
    let ⟨N, i, _, hi⟩ := exists_iso_of_isLocusCover hq K
    ⟨N, i.hom, hi⟩

/-- The direct images restrict to the given crystals on the cover. -/
theorem isIso_unit {F : Transforms.Crystals S ⥤ Transforms.Crystals Q} (adj : F ⊣ pull q) :
    IsIso adj.unit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => ?_
  obtain ⟨N, i, -, hi⟩ := exists_iso_of_isLocusCover hq K
  obtain ⟨e, he⟩ := hi.exists_iso (adj.isUniversalArrowTo_unit K)
  exact he ▸ inferInstance

/-- **Direct images of inverse images** at the images of a point of the cover. -/
theorem nonempty_pull_iso {F : Transforms.Crystals S ⥤ Transforms.Crystals Q} (adj : F ⊣ pull q)
    (r : S.toBasedCategory ⥤ᵇ B.toBasedCategory) {C : CommAlgCat.{u} k}
    {a : (affinePoints C).toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {b : (affinePoints C).toBasedCategory ⥤ᵇ B.toBasedCategory} {z : S.obj}
    (m : q.obj z ⟶ a.obj (universalPoint C)) (n : r.obj z ⟶ b.obj (universalPoint C))
    {φ : S.p.obj z ⟶ C} (hm : imageMap a m = eqToHom (q.w_obj z) ≫ φ)
    (hn : imageMap b n = eqToHom (r.w_obj z) ≫ φ) :
    Nonempty ((pull r ⋙ F) ⋙ pull a ≅ pull b) := by
  have := hq.isIso_unit adj
  obtain ⟨i⟩ := nonempty_pull_iso_atPoint a q m hm
  obtain ⟨j⟩ := nonempty_pull_iso_atPoint b r n hn
  let P := pull (pointPrestack z) ⋙ pull (affineMap φ)
  let i₁ : (pull r ⋙ F) ⋙ pull a ≅ (pull r ⋙ F ⋙ pull q) ⋙ P :=
    Functor.isoWhiskerLeft (pull r ⋙ F)
      (i ≪≫ Functor.isoWhiskerRight (eqToIso (pull_comp (pointPrestack z) q)) _)
  let i₂ : (pull r ⋙ F ⋙ pull q) ⋙ P ≅ pull r ⋙ P :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (pull r) (asIso adj.unit).symm) P
  let i₃ : pull r ⋙ P ≅ atPoint r z ⋙ pull (affineMap φ) :=
    Functor.isoWhiskerRight (eqToIso (pull_comp (pointPrestack z) r).symm) (pull (affineMap φ))
  exact ⟨i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ j.symm⟩

end SatakeTheory.IsLocusCover
