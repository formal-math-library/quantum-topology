import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SingleLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.EntryMarks
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.MarkedPoint
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# The framed prestack over a point

Maps to a derived stack from the neighbourhood of a point `x` of a curve are points of the stack, by
their value at `x`.  So the framed prestack over the subset `{x}` is the space of frames.  For
bundles and their trivialisations this is the point.

## Main results

* `SatakeTheory.CoarseFunctor.FramedFamily.isPointwiseEquivalence_pointValue`
* `SatakeTheory.CoarseFunctor.FramedFamily.isPointwiseEquivalence_toPoint`
* `SatakeTheory.CoarseFunctor.FramedFamily.isPointwiseEquivalence_toPoint_bundles`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement FurtherNotions SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections)

/-- The neighbourhood of the point, among those of the sets of entries of tuples. -/
theorem isPullback_pointTuple (W : Prestack k) (ι : Type u) [Finite ι] [Nonempty ι] :
    IsPullback (Hom.points ((spreads X W).map (pointTuple x ι) ≫ (tuplesSpreadIso X W ι).hom))
      (Hom.points (Prestack.toPoint ((spreads X W).obj (point x).obj)))
      (Hom.points (spreadProj X W ι)) (Hom.points (constantPoint ι x)) := by
  have hi {Y Z : Prestack k} (i : Y ≅ Z) : IsIso (Hom.points i.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map i.hom))
  have h₁ : IsPullback (Hom.points (tuplesSpreadIso X W ι).hom)
      (Hom.points (spreadOver.toBase X W _)) (Hom.points (spreadProj X W ι))
      (Hom.points (tuplesMarks X ι).inv) :=
    @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (hi (tuplesSpreadIso X W ι))
      (hi (tuplesMarks X ι).symm) ⟨congrArg Hom.points ((Iso.comp_inv_eq (tuplesMarks X ι)).2
        (((Iso.inv_comp_eq (tuplesSpreadIso X W ι)).1 (tuplesSpreadIso_inv_toBase X W ι)).trans
          (Category.assoc _ _ _).symm)).symm⟩
  have h₂ : IsPullback (Hom.points ((functorDeRham k).map (pointTuple x ι).index ≫
      (tuplesMarks X ι).inv)) (Hom.points (pointDeRham x).hom) (𝟙 _)
      (Hom.points (constantPoint ι x)) :=
    @IsPullback.of_vert_isIso _ _ _ _ _ _ _ _ _ _ (hi (pointDeRham x)) inferInstance
      ⟨(Category.comp_id _).trans
        (congrArg Hom.points ((pointDeRham x).hom_inv_id_assoc _)).symm⟩
  have h := ((spreadOver.isPullback_shrink_toBase W (pointTuple x ι).index (pointTuple_subset x ι)
    (pointTuple x ι).subset_le).paste_horiz h₁).paste_vert h₂
  rw [Category.comp_id] at h
  rw [show Prestack.toPoint ((spreads X W).obj (point x).obj) = spreadOver.toBase X W _ ≫
    (pointDeRham x).hom from Prestack.toPoint_ext _ _]
  exact h

variable [CharZero k] {B E : Prestack k} [IsSeparated X.hom] (hB : IsDerivedStack B.obj)

include hB in
/-- **Maps from the neighbourhood of a point** are points of the stack. -/
theorem isPointwiseEquivalence_pointValue : IsPointwiseEquivalence (prod.lift
    ((pointValue x B).app (point x)) (Prestack.toPoint ((spreads X B).obj (point x).obj))) := by
  have h := isPointwiseEquivalence_lift_baseChange
    (isPointwiseEquivalence_entryValue X hB (κ := PUnit.{u + 1}))
    ((isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp
      (Hom.points_proj (constantPoint PUnit.{u + 1} x)) (Prestack.point k).property)
    (isPullback_pointTuple x B PUnit.{u + 1})
  rw [Category.assoc, tuplesSpreadIso_hom_entryValue, map_markValue] at h
  exact h

include hB in
/-- **The framed prestack over a point** is contractible if the space of frames is. -/
theorem isPointwiseEquivalence_toPoint {e : E ⟶ B} (he : SSet.leftFibrations (Hom.points e))
    (hE : IsPointwiseEquivalence (Prestack.toPoint E)) :
    IsPointwiseEquivalence (Prestack.toPoint ((framedSpreads x e he).obj (point x))) := by
  have h := isPointwiseEquivalence_of_isPullback he hE (isPointwiseEquivalence_pointValue x hB)
    (strictPullback.isPullback_points ((pointValue x B).app (point x)) e he)
  exact (congrArg (fun a => IsPointwiseEquivalence a) (Prestack.toPoint_ext _ _)).mp h

/-- **Frames of bundles** are trivialisations, so over a point there is one framed bundle. -/
theorem isPointwiseEquivalence_toPoint_bundles {H : Type u} [CommRing H] [HopfAlgebra k H]
    {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η) :
    IsPointwiseEquivalence (Prestack.toPoint ((framedSpreads x _
      (pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H)))).obj (point x))) := by
  refine isPointwiseEquivalence_toPoint x hη.2.1 _ (isPointwiseEquivalence_of_rlp ?_)
  have hz : IsStronglyInitial (B.proj.app _ (η.left.app _ (trivialTorsor k H))) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have h := rlp_monomorphisms_pointSlice_proj B _ hz
  rw [← Hom.points_proj (Prestack.toPoint _)] at h
  exact h

end SatakeTheory.CoarseFunctor.FramedFamily

end
