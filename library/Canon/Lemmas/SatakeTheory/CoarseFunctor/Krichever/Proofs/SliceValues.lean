import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.PointValue
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.TrivialCoaction
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSlice
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts

/-!
# Sheaves on the slice under the trivial torsor are modules

The trivial torsor over the field is a dg point of the slice of a classifying stack under it, and
sheaves on the slice are given by their values there.  The value of a pullback is that of the
restriction to the trivial torsors.

## Main results

* `SatakeTheory.CoarseFunctor.exists_slicePoint_origin`: the dg point.
* `SatakeTheory.CoarseFunctor.exists_sliceValue`: the values.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Points

variable {k : Type u} [CommRing k] {Z : Prestack k} {b : Z.points _⦋0⦌}

/-- **A dg point of the slice** from an edge to a dg point. -/
private theorem exists_slicePoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hb : IsStronglyInitial (Z.proj.app _ b)) {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial (Z.proj.app _ z.1.1)) (i : SSet.Edge b z.1.1) :
    ∃ w : (dgPoints (pointSlice Z b) : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap (pointSlice.toBase Z b)).app _ w = z ∧ IsStronglyInitial w := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  let w : (pointSlice Z b).points _⦋0⦌ :=
    altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm i.edge) _
      (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, i.src_eq])
      (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, i.tgt_eq])
  have hw : (Hom.points (pointSlice.toBase Z b)).app _ w = z.1.1 := SSet.yonedaEquiv_const _
  have h := HomInitial.isStronglyInitial_identity b
  obtain ⟨d⟩ := h.nonempty_edge w
  have h₀ : IsStronglyInitial ((pointSlice Z b).proj.app _ (pointSlice.identityPoint Z b)) :=
    (congrArg (fun v => IsStronglyInitial (Z.proj.app _ v))
      (pointSlice.toBase_identityPoint Z b)).mpr hb
  have h₁ : IsStronglyInitial ((pointSlice Z b).proj.app _ w) :=
    (congrArg (fun v => IsStronglyInitial (Z.proj.app _ v)) hw).mpr hz
  obtain ⟨I⟩ := (pointSlice Z b).2.isInvertibleEdge_of_map (e := d.edge)
    ((h₀.isInvertibleEdge h₁ (d.map (pointSlice Z b).proj)).nonempty_invStruct.map
      fun I => I.ofEq rfl)
  exact ⟨⟨(w, z.1.2), (congrArg (Z.proj.app _) hw).trans z.2⟩, Subtype.ext (Prod.ext hw rfl),
    isStronglyInitial_dgPoint_of_point hT _ (h.of_invStruct (I.ofEq rfl : d.InvStruct))⟩

end Points

section Values

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}

/-- The trivial torsor over the field, as a dg point of the slice. -/
theorem exists_slicePoint_origin
    (hs : IsResolvedLift (nerveMap (TrivialTorsors.toBase k H)) η.left s) :
    ∃ w : (dgPoints (pointSlice Z (η.left.app _ (trivialTorsor k H))) : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap (pointSlice.toBase Z _)).app _ w = s.app _ (originVertex k H) ∧
        IsStronglyInitial w := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hb : Z.proj.app _ (η.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have ha : (s.app _ (originVertex k H)).1.2 = algebraVertex (resolvedGround k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) _).trans
      (resolutionsMap_origin k H)
  obtain ⟨-, l, -, h₀, h₁⟩ := hs
  exact exists_slicePoint hT (hb ▸ isStronglyInitial_ofAlgebraFunctor_ground k)
    ((show Z.proj.app _ (s.app _ (originVertex k H)).1.1 = _ from
      (s.app _ (originVertex k H)).2.trans (congrArg ((toAnimated k).app _) ha)) ▸
        hT.isStronglyInitial_app isStronglyInitial_resolvedGround)
    (InfinityCat.componentEdge l h₀ h₁ (originVertex k H))

/-- Evaluation at a point with a given algebra. -/
theorem exists_evaluation [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k}
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {A : (DGAlgebra k) _⦋0⦌}
    (hA : (dgPoints.algebra Y).app _ w = A) :
    ∃ E : (qcohMonoidal hm Y).total ⟶ Mod A, IsSymMonFunctor (qcohProj Y) (modProj A) E ∧
      InfinityCat.IsEquivalence E ∧ E ≫ (Mod A).ι = coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) w := by
  subst hA
  exact ⟨evaluation Y w, isSymMonFunctor_evaluation hm Y w,
    isEquivalence_evaluation_of_isStronglyInitial hm.1 Y hw, Subcomplex.lift_ι _ _⟩

/-- **Sheaves on the slice under the trivial torsor** are modules, by the value at the trivial
torsor of the restriction to the trivial torsors. -/
theorem exists_sliceValue [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hs : IsResolvedLift (nerveMap (TrivialTorsors.toBase k H)) η.left s) :
    ∃ w : (dgPoints (pointSlice Z (η.left.app _ (trivialTorsor k H))) : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap (pointSlice.toBase Z _)).app _ w = s.app _ (originVertex k H) ∧
      IsStronglyInitial w ∧ (dgPoints.algebra _).app _ w = algebraVertex (resolvedGround k) ∧
      ∃ E : (qcohMonoidal hm (pointSlice Z (η.left.app _ (trivialTorsor k H)))).total ⟶
          Mod (algebraVertex (resolvedGround k)),
        IsSymMonFunctor (qcohProj _) (modProj _) E ∧ InfinityCat.IsEquivalence E ∧
          E ≫ (Mod (algebraVertex (resolvedGround k))).ι = coCartesianSectionsEval
            (moduleFamilyProj k) (dgPoints.algebra _ ▷ NFin.{u + 1}) w ∧
          Prestack.pullback (pointSlice.toBase Z _) ≫ E =
            coCartesianSectionsRestrictTo (moduleFamilyProj k) s
              ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs.1)) ≫
                sectionsValue k H := by
  obtain ⟨w, hw, hi⟩ := exists_slicePoint_origin hs
  let p := pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))
  have hA : (dgPoints.algebra _).app _ w = algebraVertex (resolvedGround k) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra p)
      (op ⦋0⦌)) w).symm.trans ((congrArg ((dgPoints.algebra Z).app _) hw).trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) _).trans
      (resolutionsMap_origin k H)
  obtain ⟨E, hE, he, hι⟩ := exists_evaluation hm hi hA
  refine ⟨w, hw, hi, hA, E, hE, he, hι,
    (cancel_mono (Mod (algebraVertex (resolvedGround k))).ι).1 ?_⟩
  have h : Prestack.pullback p ≫ coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra _ ▷ NFin.{u + 1}) w = coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Z ▷ NFin.{u + 1}) ((dgPointsMap p).app _ w) :=
    ((congrArg (Prestack.pullback p ≫ ·) (Subcomplex.lift_ι _ _)).symm.trans
      (pullback_evaluation_ι p w)).trans (Subcomplex.lift_ι _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hι).trans (h.trans ?_))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).symm
  rw [hw]
  exact (coCartesianSectionsRestrictTo_comp_eval _ s _ _).symm

end Values

end SatakeTheory.CoarseFunctor

end
