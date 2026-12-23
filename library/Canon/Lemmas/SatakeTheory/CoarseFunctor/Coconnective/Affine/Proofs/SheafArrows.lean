import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe

/-!
# Arrows to pulled back sheaves, read on families of sections

Over a field of characteristic zero an arrow from a sheaf to a pulled back sheaf is universal in
the homotopy categories exactly when it is a universal arrow of quasicategories, and pullback
restricts the families of sections that sheaves are.  Every point of a prestack lies under an
initial point of the path replacement of an affine point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_initial_pathReplacement`
* `SatakeTheory.CoarseFunctor.whiskerLeft_underlyingPullback_family`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open DerivedGeometry DerivedGeometry.Prestack InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The identity point of an affine prestack is strongly initial in its path replacements. -/
theorem isStronglyInitial_incl_identityPoint {Q : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    (t : Spec A ⟶ Q) : IsStronglyInitial
      ((Hom.points (pathReplacement.incl t)).app (op ⦋0⦌) (Spec.identityPoint A)) := by
  have := animatedAlgebras.quasicategory k
  refine (isStronglyInitial_app_iff_of_trivialFibration
    (φ := Hom.points (fibreProduct.snd (𝟙 Q) t))
    (pathFibreProduct.trivialFibrations_snd_id t.hom Q.property) _).1 ?_
  have h : (Hom.points (pathReplacement.incl t ≫ fibreProduct.snd (𝟙 Q) t)).app (op ⦋0⦌)
      (Spec.identityPoint A) = Spec.identityPoint A := by
    rw [pathReplacement.incl_snd]
    rfl
  exact h.symm ▸ HomInitial.isStronglyInitial_identity A

/-- Every dg point of a prestack is the image of a strongly initial dg point of the path
replacement of an affine point. -/
theorem exists_initial_pathReplacement {Q : Prestack k} (l : (dgPoints Q : SSet.{u + 1}) _⦋0⦌) :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Q)
      (y : (dgPoints (pathReplacement t) : SSet.{u + 1}) _⦋0⦌), IsStronglyInitial y ∧
        (dgPointsMap (pathReplacement.proj t)).app _ y = l := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨x, R⟩, hl⟩ := l
  let A := (toAnimated k).app _ R
  have hid : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity A
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Q.property
    (Spec A).proj hid x (hl.trans (Spec.proj_identityPoint A).symm)
  let t : Spec A ⟶ Q := ObjectProperty.homMk (Over.homMk f hf)
  let y₀ : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Spec.identityPoint A, R), Spec.proj_identityPoint A⟩
  refine ⟨A, t, (dgPointsMap (pathReplacement.incl t)).app _ y₀, isStronglyInitial_dgPoint_of_point
    (isEquivalence_toAnimated k) _ (isStronglyInitial_incl_identityPoint t), ?_⟩
  rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, pathReplacement.incl_proj]
  exact Subtype.ext (Prod.ext hfx rfl)

/-- The two descriptions of the family of a map to the sections agree. -/
theorem whiskerLeft_family {K B E T L : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}
    (φ : L ⟶ (sectionsAt q G t : SSet.{u})) :
    K ◁ φ ≫ sectionsAt.family q G t = fibreSections.family φ := by
  rw [fibreSections.family, MonoidalClosed.uncurry_natural_left,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- Pullback of sheaves restricts the family of sections. -/
theorem whiskerLeft_underlyingPullback_family {X Y : Prestack k} (f : X ⟶ Y) :
    (dgPoints X : SSet.{u + 1}) ◁ underlyingPullback f ≫
        sectionsAt.family (moduleFamilyProj k) (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1})
          (InfinityCat.NFin.pt.{u + 1} 1) =
      dgPointsMap f ▷ _ ≫
        sectionsAt.family (moduleFamilyProj k) (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})
          (InfinityCat.NFin.pt.{u + 1} 1) := by
  have h := whiskerLeft_family (q := moduleFamilyProj k)
    (G := dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) (t := InfinityCat.NFin.pt.{u + 1} 1) (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact (whiskerLeft_family _).trans
    ((congrArg fibreSections.family (Category.id_comp _).symm).trans
      ((family_underlyingPullback f (𝟙 _)).trans (congrArg (dgPointsMap f ▷ _ ≫ ·) h.symm)))

end SatakeTheory.CoarseFunctor
