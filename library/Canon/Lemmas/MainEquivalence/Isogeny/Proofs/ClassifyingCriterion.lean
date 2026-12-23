import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.LoopsTransfer
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartEquivalence

/-!
# Recognising classifying stacks

Let `G = Spec H` be an affine group of finite type and `θ` a map from the classifying prestack of
`G` to a derived stack `W`.  When the pairs of arrows of `W` out of the trivial torsor, with a
common end, are corepresented by the pair of the universal point of `G`, and every point of `W` is
étale locally reached from the trivial torsor, `W` is the classifying stack of `G`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.relationPoint`: the pair of the universal point.
* `SatakeTheory.MainEquivalence.isStronglyInitial_relationPoint`: it is initial for the classifying
  stack.
* `SatakeTheory.MainEquivalence.isUniversalMapTo_of_loops`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory InfinityCat.LeftLocalization LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The comparison of arrows out of a point with the slice under it is natural. -/
theorem altSliceOfSlice_postcomp {S W : SSet.{u}} (F : S ⟶ W) (x : S _⦋0⦌) :
    altSliceOfSlice x ≫ altSlice.postcomp F (SSet.const_comp x F) =
      sliceMap F x ≫ altSliceOfSlice (F.app _ x) := by
  have e : ((Δ[0] ◁ sliceMap F x) ▷ Δ[1]) ≫ toCylinder _ ≫ sliceEval (F.app _ x) =
      (toCylinder _ ≫ sliceEval x) ≫ F := by
    rw [reassoc_of% (whiskerRight_toCylinder (sliceMap F x)), sliceMap_sliceEval, Category.assoc]
  rw [altSliceOfSlice, altSliceOfSlice, altSlice.comp_lift]
  ext n s
  refine altSlice.obj_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e.symm)
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (sliceMap_sliceEnd F x).symm)

/-- The pairs of arrows out of a point with a common end, as the relation of the slice. -/
abbrev relationOfPairs {S : SSet.{u}} (x : S _⦋0⦌) :
    pullback (sliceEnd x) (sliceEnd x) ⟶ pullback (altSlice.forget (SSet.const x : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const x : Δ[0] ⟶ S)) :=
  pullback.map _ _ _ _ (altSliceOfSlice x) (altSliceOfSlice x) (𝟙 _)
    ((Category.comp_id _).trans (altSlice.lift_forget' _ _ _ _).symm)
    ((Category.comp_id _).trans (altSlice.lift_forget' _ _ _ _).symm)

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Naturally equivalent maps out of the classifying prestack have the same loops.** -/
theorem isInitialOver_torsorArrows_iff_of_areNaturallyEquivalentOver (hW : leftFibrations W.hom)
    {θ θ' : classifyingPoints k H ⟶ W} (h : AreNaturallyEquivalentOver W.hom θ.left θ'.left)
    (R : TrivialTorsors k H) :
    IsInitialOver (slicePairsSource (torsorVertex H θ))
        ((torsorArrows θ).app _ (universalPair R)) ↔
      IsInitialOver (slicePairsSource (torsorVertex H θ'))
        ((torsorArrows θ').app _ (universalPair R)) := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  obtain ⟨l, hl, hl'⟩ := pathFibreProduct.exists_map_of_areNaturallyEquivalentOver (f := 𝟙 W)
    (g := 𝟙 W) θ θ' (by rwa [Category.comp_id, Category.comp_id])
  have h₀ := isInitialOver_torsorArrows_comp_iff l
    (pathFibreProduct.rlp_monomorphisms_fst_id_of_isEquivalenceOver hW hW (𝟙 W)
      (CatTransfer.isEquivalenceOver_refl W.hom)) R
  have h₁ := isInitialOver_torsorArrows_comp_iff l
    (pathFibreProduct.trivialFibrations_snd_id (𝟙 W) hW) R
  rw [hl] at h₀
  rw [hl'] at h₁
  exact h₀.trans h₁.symm

/-- The trivial torsor over the ground ring. -/
abbrev groundTorsor (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    TrivialTorsors k H :=
  ⟨CommAlgCat.of k k, PUnit.unit⟩

/-- The universal pair of arrows out of the trivial torsor. -/
abbrev universalTorsorPair (η : classifyingPoints k H ⟶ S) :
    (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) _⦋0⦌ :=
  (torsorPairs η (groundTorsor k H)).app _ (universalArrow (groundTorsor k H))

/-- The universal pair goes to the universal pair. -/
theorem pullback_map_universalTorsorPair (η : classifyingPoints k H ⟶ S) (t : S ⟶ W) :
    (pullback.map _ _ _ _ (sliceMap t.left (torsorVertex H η)) (sliceMap t.left (torsorVertex H η))
      t.left (sliceMap_sliceEnd _ _).symm (sliceMap_sliceEnd _ _).symm).app _
        (universalTorsorPair η) = universalTorsorPair (η ≫ t) := by
  let v := torsorVertex H η
  let R := groundTorsor k H
  let m := pullback.map (sliceEnd v) (sliceEnd v) (sliceEnd (t.left.app _ v))
    (sliceEnd (t.left.app _ v)) (sliceMap t.left v) (sliceMap t.left v) t.left
    (sliceMap_sliceEnd _ _).symm (sliceMap_sliceEnd _ _).symm
  have hm : m ≫ pairsToArrows (t.left.app _ v) (t.left.app _ v) =
      pairsToArrows v v ≫ slicePairsMap t.left v := by
    refine pullback.hom_ext ?_ ?_
    · simp only [m, pairsToArrows, slicePairsMap, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [m, pairsToArrows, slicePairsMap, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, sliceMap]
  have h : torsorPairs η R ≫ m = torsorPairs (η ≫ t) R := by
    refine (isPullback_pairsToArrows _ _).hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc _ _ _).trans ((congrArg (torsorPairs η R ≫ ·) hm).trans ?_)).trans
      (torsorPairs_pairsToArrows (η ≫ t) R).symm
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ slicePairsMap t.left v) (torsorPairs_pairsToArrows η R)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (torsorArrows_slicePairsMap η t))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (universalArrow R)

variable (η : classifyingPoints k H ⟶ S)

/-- The points of a prestack with an arrow from the trivial torsor. -/
abbrev torsorForget : altSlice (SSet.const (torsorVertex H η) : Δ[0] ⟶ S.left) ⟶ S.left :=
  altSlice.forget _

/-- The universal point of `G`, as a pair of arrows out of the trivial torsor with a common end. -/
def relationPoint : (pullback (torsorForget η) (torsorForget η) : SSet.{u + 1}) _⦋0⦌ :=
  (relationOfPairs (torsorVertex H η)).app _ (universalTorsorPair η)

/-- It is initial when the loops at the trivial torsor are `G`. -/
theorem isStronglyInitial_relationPoint_iff [Quasicategory S.left] :
    IsStronglyInitial (relationPoint η) ↔ IsInitialOver (slicePairsSource (torsorVertex H η))
      ((torsorArrows η).app _ (universalPair (groundTorsor k H))) := by
  have := isIso_altSliceOfSlice (torsorVertex H η)
  have : IsIso (relationOfPairs (torsorVertex H η)) := inferInstance
  exact (isStronglyInitial_app_iff_of_isIso (relationOfPairs (torsorVertex H η)) _).trans
    (isInitialOver_torsorArrows_iff η (groundTorsor k H)).symm

/-- The universal pair goes to the universal pair. -/
theorem pullbackMap_relationPoint (t : S ⟶ W) :
    (AltSlices.pullbackMap t.left (SSet.const_comp (torsorVertex H η) t.left)).app _
      (relationPoint η) = relationPoint (η ≫ t) := by
  let v := torsorVertex H η
  have hm : relationOfPairs v ≫ AltSlices.pullbackMap t.left (SSet.const_comp v t.left) =
      pullback.map (sliceEnd v) (sliceEnd v) (sliceEnd (t.left.app _ v))
        (sliceEnd (t.left.app _ v)) (sliceMap t.left v) (sliceMap t.left v) t.left
          (sliceMap_sliceEnd _ _).symm (sliceMap_sliceEnd _ _).symm ≫
            relationOfPairs (t.left.app _ v) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact congrArg (_ ≫ ·) (altSliceOfSlice_postcomp t.left v)
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact congrArg (_ ≫ ·) (altSliceOfSlice_postcomp t.left v)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) _).trans
    (congrArg _ (pullback_map_universalTorsorPair η t))

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {S W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **The loops of a classifying stack are the group.** -/
theorem isStronglyInitial_relationPoint {η : classifyingPoints k H ⟶ S}
    (hη : IsUniversalMapTo IsDerivedStack η) : IsStronglyInitial (relationPoint η) :=
  have := animatedAlgebras.quasicategory k
  have : Quasicategory S.left := quasicategory_of_leftFibrations hη.1
  (isStronglyInitial_relationPoint_iff η).2 (isInitialOver_torsorArrows_of_finiteType hη _)

/-- **Recognising the classifying stack**: a map from the classifying prestack to a derived stack
is universal when its loops are the group and the trivial torsor reaches every point étale
locally. -/
theorem isUniversalMapTo_of_loops (hW : IsDerivedStack W) (θ : classifyingPoints k H ⟶ W)
    (hloop : IsStronglyInitial (relationPoint θ))
    (hcov : ∀ w, w ∈ locallyIn (etaleCoverings k) W
      {y | Nonempty (SSet.Edge (torsorVertex H θ) y)}) :
    IsUniversalMapTo IsDerivedStack θ := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  have : Quasicategory W.left := quasicategory_of_leftFibrations hW.1
  obtain ⟨S, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  have : Quasicategory S.left := quasicategory_of_leftFibrations hη.1
  obtain ⟨t, ht⟩ := (hη.2.2 W hW.1 hW).exists_comp_areNaturallyEquivalentOver hW.1 θ
  have he : IsEquivalenceOver S.hom W.hom t.left := by
    refine isEquivalenceOver_of_chartRelation hT hη.2.1 hW t (torsorVertex H η)
      (SSet.const_comp _ t.left) (exists_covering_edge_trivialTorsor hT hη) (fun w => ?_) ?_
    · obtain ⟨y, e, he, ⟨o⟩⟩ := hcov w
      obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent ht.areNaturallyEquivalent
        (trivialTorsor k H)
      obtain ⟨d, -⟩ := TwoCells.exists_homMk_eq i.hom
      exact ⟨y, e, he, ⟨(InfinityCat.exists_compStruct d o).choose⟩⟩
    · have hz : IsStronglyInitial (relationPoint (η ≫ t)) :=
        (isStronglyInitial_relationPoint_iff _).2
          ((isInitialOver_torsorArrows_iff_of_areNaturallyEquivalentOver hW.1 ht _).2
            ((isStronglyInitial_relationPoint_iff θ).1 hloop))
      rw [← pullbackMap_relationPoint η t] at hz
      have hrel {X : Over (animatedAlgebras k : SSet.{u + 1})} (hX : leftFibrations X.hom)
          (p : Δ[0] ⟶ X.left) [Quasicategory X.left] :
          leftFibrations (pullback.fst (altSlice.forget p) (altSlice.forget p) ≫
            altSlice.forget p ≫ X.hom) :=
        MorphismProperty.comp_mem leftHornInclusions.rlp _ _
          (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
            (altSlice.leftFibrations_forget p))
          (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
            (altSlice.leftFibrations_forget p) hX)
      have hw : AltSlices.pullbackMap t.left (SSet.const_comp (torsorVertex H η) t.left) ≫
          pullback.fst (altSlice.forget _) (altSlice.forget _) ≫ altSlice.forget _ ≫ W.hom =
            pullback.fst (altSlice.forget _) (altSlice.forget _) ≫ altSlice.forget _ ≫ S.hom := by
        rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% (altSlice.postcomp_forget t.left
          (SSet.const_comp (torsorVertex H η) t.left)), Over.w t]
      exact (leftFibrations.isEquivalence_of_isStronglyInitial (hrel hη.1 _) (hrel hW.1 _) _ hw
        (isStronglyInitial_relationPoint hη) hz).isEquivalenceOver
          (hrel hη.1 _).isCoCartesianFibration (hrel hW.1 _).isCoCartesianFibration hw
  refine ⟨hW.1, hW, fun V hV hPV => ?_⟩
  exact IsLocalAlong.of_areNaturallyEquivalentOver hV ht
    ((hη.2.2 V hV hPV).comp (isLocalAlong_of_isEquivalence t he.isEquivalence hV))

end SatakeTheory.MainEquivalence
