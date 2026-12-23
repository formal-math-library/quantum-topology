import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.ModuleMaps
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleObjectFibre
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourPointTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModulePointTuples

/-!
# The points at the inputs of an operation on the module

Over an operation with the module as output the tuple of points at the labels of a base colour and
the bundle with the tuple at the labels of the module are those of the parts at these inputs.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.ModuleFibre.actingTuple`: the tuple at some of the labels.
* `SatakeTheory.ModuleFibre.isTransportedMap_colourPoints`,
  `SatakeTheory.ModuleFibre.isTransportedMap_start`: the parts at the inputs.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsTheory LanglandsTheory.Hecke
open LanglandsSpectral

noncomputable section

namespace SatakeTheory.ModuleFibre

/-- The identity operation of a tuple at one of its colours. -/
abbrev colourIdentity (Y : HeckeActionOperad.{u + 1}) (a : Fin Y.points.index.card) :
    ColourOperation.{u + 1} :=
  keptOperationAt HeckeActionOperad.algebraEmbedding (ComposableArrows.mk₀ Y) a

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {n s : ℕ}

/-- **The tuple at the labels of a colour** of a bundle with a root and a tuple of points. -/
def actingTuple (L : StackLine (bunStack X (hopfGroup k H))) {n s : ℕ} (e : Fin (n + 1) → Fin s) :
    (rootedTuples L s).deRham ⟶ tuplesDeRham X (ULift.{u} (Fin (n + 1))) :=
  ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _) ≫
    stackTuples X (ULift.{u} (Fin s)) ≫ tuplesDiagonal X (ULift.map e)

omit [Algebra.FiniteType k H] [IsProper X.hom] in
/-- On dg points. -/
theorem dgPointsMap_actingTuple (e : Fin (n + 1) → Fin s) :
    Prestack.dgPointsMap (actingTuple L e) =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _)) ≫
        Prestack.dgPointsMap (stackTuples X (ULift.{u} (Fin s))) ≫
          Prestack.dgPointsMap (tuplesDiagonal X (ULift.map e)) :=
  (Prestack.dgPointsMap_comp _ _).trans (congrArg (_ ≫ ·) (Prestack.dgPointsMap_comp _ _))

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The tuple at some labels of a chain over an operation with the module as output. -/
theorem operationMap_actingTuple (ρ : ModuleOperation.{u + 1})
    (e : Fin (n + 1) → Fin ρ.tgt.size) :
    operationMap hG (startFunctor L ρ) ≫ Prestack.dgPointsMap (actingTuple L e) =
      tuplePoint (automorphicDgTuples_operations χ hχ) (automorphicDgTuples_toAlgebras χ hχ)
        (sameCluster_of_module (outputSlot_moduleOperation ρ)) (outputLabels ρ) ≫
          Prestack.dgPointsMap (tuplesDiagonal X (ULift.map e)) := by
  rw [← operationMap_stackTuples hG ρ, dgPointsMap_actingTuple]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (operationMap_comp hG _).symm).trans
      (Category.assoc _ _ _).symm)

omit [Algebra.FiniteType k H] [IsProper X.hom] in
/-- Points at the same labels. -/
theorem relabelPoints_id (L : StackLine (bunStack X (hopfGroup k H))) (s : ℕ) :
    relabelPoints L (id : Fin s → Fin s) = 𝟙 _ := by
  have h : relabel L (id : ULift.{u} (Fin s) → _) = BasedFunctor.id _ :=
    (DerivedFoundations.existsUnique_prodLift (ClassicalPrestack.fiberProductFst _ _)
      (ClassicalPrestack.fiberProductSnd _ _)).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact (congrArg (fun F => Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)) h).trans
    (Prestack.dgPointsMap_id _)

/-- The tuple at the labels of the colour is that of the part at the colour. -/
theorem isTransportedMap_colourPoints {Y : HeckeActionOperad.{u + 1}}
    {f : Y ⟶ HeckeActionOperad.moduleObject s} {a : Fin Y.points.index.card}
    (h : positionMap HeckeActionOperad.toFinPtd f (HeckeActionOperad.algebraEmbedding.toFun Y a) =
      some (tuplePosition.{u} s)) (hκ : (colourIdentity Y a).kept = oneOperation n false)
    (hρ : ∀ i j, (outputSlot (colourIdentity Y a).whole').SameCluster i j)
    {e : Fin (n + 1) → Fin s}
    (he : ∀ l, f.act a = some l → ∀ i, l i = e (oneColourLabel hκ i).down) :
    IsTransportedMap (globalAlgebras χ hχ) (toInput h)
    (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))))
    (operationMap hG (startFunctor L (mapOperation f)) ≫ Prestack.dgPointsMap (actingTuple L e))
    (tuplePoint (automorphicDgTuples_operations χ hχ) (automorphicDgTuples_toAlgebras χ hχ)
      hρ (oneColourLabels hκ)) := by
  refine (congrArg (fun z => IsTransportedMap (globalAlgebras χ hχ) (toInput h)
    (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1))))) z
      (tuplePoint (automorphicDgTuples_operations χ hχ) (automorphicDgTuples_toAlgebras χ hχ)
        hρ (oneColourLabels hκ))) (operationMap_actingTuple hG (mapOperation f) e)).mpr ?_
  refine isTransportedMap_tuplePoint _ _ _ _ _ _ (fun i => congrArg ULift.up ?_)
    (leftFibrations_globalOperations χ hχ hG)
  let t : CrossMap (mapOperation f) (colourIdentity Y a) :=
    (SubOperation.toOperation (ComposableArrows.mk₁ f)).map (toInput h)
  exact (moduleLabel_crossMap t i).trans (he _ t.act_post _)

/-- The bundle with a tuple of points is that of the part at the start. -/
theorem isTransportedMap_start {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z}
    (hf : IsIdle (mapOperation f)) : IsTransportedMap (globalAlgebras χ hχ)
      (toInput (π := HeckeActionOperad.toFinPtd.{u + 1})
        (ModuleOperation.positionsMap_modulePosition f))
      (Prestack.dgPoints.algebra (rootedTuples L Y.size).deRham)
      (operationMap hG (startFunctor L (mapOperation f)) ≫ relabelPoints L f.label)
      (operationMap hG (startFunctor L (identityOperation Y))) := by
  have h := isTransportedMap_toStart hG (f := f)
    (cutTupleTransport L (toStart f) (GlobalCut.start (identityOperation Y)))
  rw [cutTuple_lift L hf, operationMap_comp] at h
  exact h

end SatakeTheory.ModuleFibre

end
