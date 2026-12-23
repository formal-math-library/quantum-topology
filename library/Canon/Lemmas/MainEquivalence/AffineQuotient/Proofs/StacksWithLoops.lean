import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.UniversalMapFullyFaithful
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.UniversalLoops
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.LoopsLifts
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassicalPointsClasses
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientPairs
import Canon.Lemmas.MainEquivalence.AffineQuotient.EquivariantMaps

/-!
# Stacks covered by a point with known loops

Let a derived stack have a point that covers it étale locally and whose loops are an affine
algebraic group `G`.  Then it is the classifying stack of `G`.

## Main results

* `MainEquivalence.hasUniversalLoops_of_comp`: the loops of a part of a stack.
* `MainEquivalence.isEquivalenceOver_of_hasUniversalLoops`: equivalences of stacks with the same
  loops.
* `MainEquivalence.exists_isEquivalence_comp_eq_of_hasUniversalLoops`: a stack covered by a point
  with loops `G` is the classifying stack of `G`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
open CartesianMonoidalCategory InfinityCat.LeftLocalization InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

/-- Slices along a left fibration are equivalent. -/
theorem isEquivalence_sliceMap_of_leftFibrations {X B : SSet.{u}} [Quasicategory X]
    [Quasicategory B] {Φ : X ⟶ B} (hΦ : leftFibrations Φ) (x : X _⦋0⦌) :
    IsEquivalence (sliceMap Φ x) := by
  obtain ⟨i, -, hi⟩ := exists_sliceEdge_eq (SSet.Edge.id x)
  have hi' : IsStronglyInitial ((sliceMap Φ x).app _ i) := by
    refine isStronglyInitial_of_sliceEdge_eq_id ?_
    rw [← map_sliceEdge_edge]
    exact (congrArg (Φ.app _) hi).trans (congrArg SSet.Edge.edge (SSet.Edge.map_id x Φ))
  exact SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd x) hΦ)
    (leftFibrations_sliceEnd (Φ.app _ x)) (sliceMap Φ x) (sliceMap_sliceEnd Φ x)
    (isStronglyInitial_of_sliceEdge_eq_id hi) hi'

/-- A map to a left fibration can be moved along a homotopy over its base. -/
theorem exists_comp_eq_of_areNaturallyEquivalentOver {B : SSet.{u}} [Quasicategory B]
    {T W S : Over B} {φ : W ⟶ S} (hφ : leftFibrations φ.left) (hW : leftFibrations W.hom)
    {τ : T ⟶ W} {g : T ⟶ S} (h : AreNaturallyEquivalentOver S.hom (τ ≫ φ).left g.left) :
    ∃ τ' : T ⟶ W, τ' ≫ φ = g ∧ AreNaturallyEquivalentOver W.hom τ.left τ'.left := by
  obtain ⟨K, K₀, K₁, hK, -⟩ := h.exists_invertibleTransformation
  have := leftAnodyne_ι₀ T.left φ.left hφ
  have sq : CommSq τ.left ι₀ φ.left K := ⟨K₀.symm⟩
  have hl : sq.lift ≫ W.hom = fst T.left Δ[1] ≫ T.hom := by
    rw [← Over.w φ, sq.fac_right_assoc, hK, Over.w (τ ≫ φ)]
  refine ⟨Over.homMk (ι₁ ≫ sq.lift) ?_, Over.OverMorphism.ext ?_,
    areNaturallyEquivalentOver_of_overHomotopy hW sq.lift sq.fac_left rfl hl⟩
  · rw [Category.assoc, hl, ι₁_fst_assoc]
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) sq.fac_right).trans K₁)

section Ring

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Universal loops in a part of a quasicategory closed under edges. -/
theorem hasUniversalLoops_of_comp {C C' : SSet.{u + 1}} [Quasicategory C] [Quasicategory C']
    {F : nerve (TrivialTorsors k H) ⟶ C} {Φ : C ⟶ C'} (hΦ : leftFibrations Φ)
    (hff : InfinityCat.IsFullyFaithful Φ) (h : HasUniversalLoops (F ≫ Φ)) :
    HasUniversalLoops F := fun R => by
  let v := originVertex F
  have hj := isEquivalence_sliceMap_of_leftFibrations hΦ v
  have : Quasicategory (slice v) := hj.1
  have : Quasicategory (slice (Φ.app _ v)) := hj.2.1
  have : Quasicategory (slice (originVertex (F ≫ Φ))) := hj.2.1
  let a := (originSlice F).app (op ⦋0⦌) (nerveEquiv.symm (Translation.universalObj k H R))
  have ha : (sliceMap Φ v).app _ a =
      (originSlice (F ≫ Φ)).app (op ⦋0⦌) (nerveEquiv.symm (Translation.universalObj k H R)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sliceOfNatTrans_comp
      (Translation.forgetPoint k H) F (L := 𝟭 _) (Translation.originArrow H) Φ) (op ⦋0⦌)) _
  have h₁ : IsUniversalArrow (sliceMap Φ v ≫ sliceEnd (Φ.app _ v)) (d := a)
      ((universalUnitEdge (F ≫ Φ) R).ofEq rfl
        (congrArg ((sliceEnd (Φ.app _ v)).app _) ha.symm)) :=
    ((h R).of_edge_eq ha rfl).comp_of_compStruct
      (isUniversalArrow_id_of_isHomotopyEquivalence _ fun y =>
        isFullyFaithful_iff.1 hj.isFullyFaithful_mapSpace a y)
      ((SSet.Edge.map_id _ _).symm ▸ SSet.Edge.CompStruct.compId _)
  exact IsUniversalArrow.of_comp
    (isUniversalArrow_id_of_isHomotopyEquivalence Φ fun y => isFullyFaithful_iff.1 hff _ y)
    (h₁.of_functor_eq (sliceMap_sliceEnd Φ v) ((universalUnitEdge F R).map Φ) rfl)
    (SSet.Edge.CompStruct.idComp _)

variable {S W : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)

/-- The self-intersection of a point with loops `G` is affine with a discrete algebra. -/
theorem exists_discretePoint_relation_of_hasUniversalLoops [Quasicategory S.left]
    (hS : leftFibrations S.hom) (h : HasUniversalLoops (C := S.left) η.left) :
    ∃ q : DiscretePoint (pullback.fst
        (altSlice.forget (SSet.const (torsorVertex H η) : Δ[0] ⟶ S.left))
        (altSlice.forget (SSet.const (torsorVertex H η) : Δ[0] ⟶ S.left)) ≫
      altSlice.forget _ ≫ S.hom), IsStronglyInitial q.pt := by
  obtain ⟨w, hw, hk⟩ := exists_isStronglyInitial_torsorIntersection η hS
    (isInitialOver_torsorArrows_of_hasUniversalLoops η h _)
  let v := torsorVertex H η
  let σ := altSlice.forget (SSet.const v : Δ[0] ⟶ S.left)
  have := isIso_altSliceOfSlice v
  have hσ : altSliceOfSlice v ≫ σ = sliceEnd v := by
    rw [altSliceOfSlice, altSlice.lift_forget']
  let m : pullback (sliceEnd v) (sliceEnd v) ⟶ pullback σ σ :=
    pullback.map _ _ _ _ (altSliceOfSlice v) (altSliceOfSlice v) (𝟙 _)
      ((Category.comp_id _).trans hσ.symm) ((Category.comp_id _).trans hσ.symm)
  have : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  refine ⟨⟨m.app _ w, CommAlgCat.of k (k ⊗[k] H), ?_⟩,
    (isStronglyInitial_app_iff_of_isIso m w).2 hw⟩
  refine Eq.trans ?_ hk
  have e : m ≫ pullback.fst σ σ ≫ σ ≫ S.hom =
      pullback.snd (sliceEnd v) (sliceEnd v) ≫ sliceEnd v ≫ S.hom := by
    rw [pullback.lift_fst_assoc, Category.assoc]
    exact (congrArg (pullback.fst (sliceEnd v) (sliceEnd v) ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.hom) hσ))).trans
        (pullback.condition_assoc S.hom)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) w

variable {η}

/-- **Equivalences of stacks with the same loops**, each covered by its point. -/
theorem isEquivalenceOver_of_hasUniversalLoops [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) [Quasicategory S.left] [Quasicategory W.left]
    (hS : IsDerivedStack S) (hW : IsDerivedStack W) (g : S ⟶ W)
    (hη : HasUniversalLoops (C := S.left) η.left)
    (hg : HasUniversalLoops (C := W.left) (η ≫ g).left)
    (hcovS : ∀ s, ∃ (y : S.left _⦋0⦌) (e : SSet.Edge s y),
      S.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge (torsorVertex H η) y))
    (hcovW : ∀ w, ∃ (y : W.left _⦋0⦌) (e : SSet.Edge w y),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge (torsorVertex H (η ≫ g)) y)) :
    IsEquivalenceOver S.hom W.hom g.left := by
  obtain ⟨c, u₀, u₁, hu⟩ := exists_universalPair (A := ActedFunctor.point (affineGroupFunctor k H))
    (A₀ := CommAlgCat.of k k) (fun R _ => CommAlgCat.ofHom (Algebra.ofId k R))
    (fun _ _ _ _ => rfl) (fun _ _ => CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  have hffS := isFullyFaithful_of_hasUniversalLoops η hT hS.1 hη
  have hffW := isFullyFaithful_of_hasUniversalLoops (η ≫ g) hT hW.1 hg
  exact isEquivalenceOver_of_chartPoints
    (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η hT hS hW g u₀ u₁ hu
    (fun _ _ d => exists_homotopyHom_imageEdge_eq
      (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) hffS d)
    (fun _ _ => imageEdge_injective
      (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) hffS)
    (fun _ _ d => exists_homotopyHom_imageEdge_eq
      (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) hffW d)
    (fun _ _ => imageEdge_injective
      (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) hffW)
    (exists_discretePoint_relation_of_hasUniversalLoops η hS.1 hη)
    (exists_discretePoint_relation_of_hasUniversalLoops (η ≫ g) hW.1 hg) hcovS hcovW

end Ring

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {S T W : Over (animatedAlgebras k)} {η : classifyingPoints k H ⟶ T}

/-- **A derived stack covered by a point with loops `G` is the classifying stack of `G`**, over a
stack under it. -/
theorem exists_isEquivalence_comp_eq_of_hasUniversalLoops (hη : IsUniversalMapTo IsDerivedStack η)
    (hS : IsDerivedStack S) (hW : IsDerivedStack W) {φ : W ⟶ S} (hφ : leftFibrations φ.left)
    {Ψ : classifyingPoints k H ⟶ W} (hΨ : HasUniversalLoops (C := W.left) Ψ.left)
    (hcov : ∀ w, ∃ (y : W.left _⦋0⦌) (e : SSet.Edge w y), W.hom.app _ e.edge ∈ etaleCoverings k ∧
      Nonempty (SSet.Edge (torsorVertex H Ψ) y)) {b : T ⟶ S}
    (h : AreNaturallyEquivalentOver S.hom (η ≫ b).left (Ψ ≫ φ).left) :
    ∃ θ : T ⟶ W, InfinityCat.IsEquivalence θ.left ∧ θ ≫ φ = b := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory T.left := quasicategory_of_leftFibrations hη.1
  have : Quasicategory W.left := quasicategory_of_leftFibrations hW.1
  obtain ⟨τ, hτ, hτ'⟩ := exists_comp_eq_of_areNaturallyEquivalentOver hφ hW.1
    (CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hS.1) h)
  obtain ⟨θ, hθ, hθ'⟩ := hη.exists_lift hS.1 hS hW.1 hW hφ hτ
  have hΨθ := hτ'.areNaturallyEquivalent.trans hθ'.areNaturallyEquivalent
  obtain ⟨l, -⟩ := hΨθ.symm.exists_edge (trivialTorsor k H)
  refine ⟨θ, (isEquivalenceOver_of_hasUniversalLoops hT hη.2.1 hW θ
    (hasUniversalLoops_of_isInitialOver_torsorArrows η
      (isInitialOver_torsorArrows_of_finiteType hη))
    (HasUniversalLoops.of_areNaturallyEquivalent (C := W.left) Ψ.left hΨ hΨθ)
    (exists_covering_edge_trivialTorsor hT hη) fun w => ?_).isEquivalence, hθ⟩
  obtain ⟨y, e, he, ⟨d⟩⟩ := hcov w
  exact ⟨y, e, he, ⟨(InfinityCat.exists_compStruct l d).choose⟩⟩

end MainEquivalence

end
