import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.PowerSheaf
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.MarkedValue

/-!
# Representations as sheaves over one label on the spaces of bundles

Representations of a group give sheaves on its classifying stack, and so sheaves over one label on
the spaces of bundles on the formal neighbourhoods of tuples, monoidally and commutatively.

## Main definitions and results

* `SatakeTheory.representationFunctor X hg`: the monoidal functor.
* `SatakeTheory.isExchanged_representationFunctor`: it is commutative.
* `SatakeTheory.exists_isGivenBy_representationFunctor`: its values are given by the representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
  (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}

section Functor

variable [Bialgebra k H] {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)

/-- The monoidal functor from representations to the sheaves over one label on the spaces of tuples
with a point of `W` at each label. -/
def valuedFunctor : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))) :=
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  valueFunctor (onlyValue_proj X W) (isCoCartesianFibration_moduleFamilyProj k)
    (hasPartitionExtensions_moduleFamilyProj k)
    (Prestack.isSymmetricMonoidal_qcoh W).isCoCartesianFibration
    (fun h => mem_chainsInto_oneLabelPart h) hg (leftFibrations_valuedPoints X W)
    (liftsAlongOutputs_valuedPoints X W)
    (hasTuples_valuedSheaves X W)

/-- The functor is commutative. -/
theorem isExchanged_valuedFunctor : (valuedFunctor X hg).IsExchanged := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  unfold valuedFunctor
  exact isExchanged_valueFunctor _ _ _ _ _ _ _ _ _ (reverseValued_toOperation X W)
    (reverseValued_toAlgebras X W) (reverseValued_comp_self X W)
    (fun {m} _ h => reverseValued_app_eq (n := m.unop.len) h) (range_reverseValued_le X W)
    (reverseValued_onlyValue X W)

variable (W) in
/-- Pullback along the values at the labels lies over the operators. -/
theorem pullFromValues_comp_indexFunctor :
    mapHomotopyCategory ((truncation 2).map (pullFromValues X W)) ⋙
      indexFunctor (representationFamily.proj X W) = indexFunctor
        (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) :=
  (mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg indexFunctor (pullFromValues_proj X W))

variable (W) in
/-- Pullback along the values at the labels keeps the values of operations. -/
theorem keepsAt_pullFromValues ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S)
    (x : ((truncation 2).obj (sheafFamily (valuedTuples.toOperation X W)
      (valuedTuples.toAlgebras X W))).HomotopyCategory) :
    KeepsAt (indexFunctor (sheafFamily.proj (valuedTuples.toOperation X W)
      (valuedTuples.toAlgebras X W))) (indexFunctor (representationFamily.proj X W))
      (mapHomotopyCategory ((truncation 2).map (pullFromValues X W))) f x := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_valuedSheaves X W
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  exact KeepsTransports.keepsAt (isCoCartesianFibration_valuedSheaves X W) (pullFromValues_proj X W)
    (fun _ _ he => isCoCartesianEdge_pullFromValues X W he) x

/-- **The monoidal functor from representations** to the sheaves over one label on the spaces of
bundles: evaluation at the label pulls back the sheaf on `W`. -/
def representationFunctor :
    OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor (representationFamily.proj X W)) :=
  (valuedFunctor X hg).map (pullFromValues_comp_indexFunctor X W) (keepsAt_pullFromValues X W)
    (hasTuples_valuedSheaves X W) (hasTuples_representationFamily X W)

/-- **The functor is commutative.** -/
theorem isExchanged_representationFunctor : (representationFunctor X hg).IsExchanged :=
  (isExchanged_valuedFunctor X hg).map (pullFromValues_comp_indexFunctor X W)
    (keepsAt_pullFromValues X W) (hasTuples_valuedSheaves X W) (hasTuples_representationFamily X W)

/-- The object of a representation is its sheaf on `W`, at the marked point. -/
theorem exists_representationFunctor_obj (V : FDComod.{u, u} k H) :
    ∃ O : (representationFamily X W) _⦋0⦌,
      (representationFunctor X hg).toFunctor.obj V = Truncated.HomotopyCategory.mk O ∧
      ∃ h : O.1 = wholeVertex 0, AreNaturallyEquivalentOver (moduleFamilyProj k)
        (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
        (markedEvaluation X W 0 ≫ Prestack.sectionMap _ ((Prestack.underlyingPullback
          (ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0))).app _ (sheafOfRep hg.1 V))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  obtain ⟨⟨σ, s⟩, hO, h, e⟩ := exists_valueFunctor_obj (isCoCartesianFibration_moduleFamilyProj k)
    (hasPartitionExtensions_moduleFamilyProj k)
    (Prestack.isSymmetricMonoidal_qcoh W).isCoCartesianFibration hg (onlyValue_proj X W)
    (fun h => mem_chainsInto_oneLabelPart h) (leftFibrations_valuedPoints X W)
    (liftsAlongOutputs_valuedPoints X W)
    (hasTuples_valuedSheaves X W) V
  obtain rfl : σ = wholeVertex 0 := h
  refine ⟨(pullFromValues X W).app _ ⟨_, s⟩,
    congrArg (mapHomotopyCategory ((truncation 2).map (pullFromValues X W))).obj hO, rfl, ?_⟩
  rw [sectionMap_pullback, ← Category.assoc, markedEvaluation_powerEval, Category.assoc,
    Category.assoc]
  exact (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) ((Category.id_comp _).trans
    (congrArg (wholeValues X W ≫ ·) (Category.id_comp s.1).symm))).mpr
      (CatTransfer.areNaturallyEquivalentOver_comp_left (wholeValues X W) e)

end Functor

/-- **The object of a representation is given by it**, if its sheaf on `W` is that of the
representation. -/
theorem exists_isGivenBy_representationFunctor {H : Type u} [CommRing H] [HopfAlgebra k H]
    {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
    (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)
    {η : classifyingPoints k H ⟶ W.obj} (V : FDComod.{u, u} k H)
    (hE : IsRepresentationSheaf (powerClassifyingMap η 1) (PowerRepresentation.ofComodule V)
      ((Prestack.underlyingPullback (ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0))).app _
        (sheafOfRep hg.1 V))) :
    ∃ O : (representationFamily X W) _⦋0⦌,
      (representationFunctor X hg).toFunctor.obj V = Truncated.HomotopyCategory.mk O ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) O := by
  obtain ⟨O, h, h', e⟩ := exists_representationFunctor_obj X hg V
  exact ⟨O, h, h', _, hE, e⟩

end SatakeTheory
