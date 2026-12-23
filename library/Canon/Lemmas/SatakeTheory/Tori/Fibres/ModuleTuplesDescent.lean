import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsTheory.ModuleLabels.FromSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuples

/-!
# Sheaves on the spectral points over an operation with module output

The spectral points over the identity of the module with labels are the dg points of the local
systems with tuples, and those over any operation with module output are equivalent to them. So
coCartesian sections descend from the spectral points over an operation to the local systems with
tuples.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `SatakeTheory.moduleTuples_labelIdentity`: over the identity.
* `SatakeTheory.descends_moduleTuples`: sections descend.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration
open LanglandsSpectral (operationPoints PartTransport partSpace exists_partTransport)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The labels of the module. -/
def moduleLabels : Fin (outputSlot (labelIdentity.{u} n)).labels ≃ ULift.{u} (Fin n) :=
  (finCongr (labels_labelIdentity n)).trans Equiv.ulift.symm

/-- **Over the identity of the module** the points are those of local systems with a tuple. -/
theorem moduleTuples_labelIdentity :
    moduleTuples X W (outputSlot_labelIdentity n) (moduleLabels n) =
      labelPointsToDgPoints X W n := by
  refine dgPoints_hom_ext ?_
    ((moduleTuples_algebra _ _ _ _).trans (labelPointsToDgPoints_algebra _ _ _).symm)
  refine (modulePoint_points _ _ _ _).trans (Eq.trans ?_
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)).symm)
  refine pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
  · exact restrictToCurve_left_congr (Category.assoc _ _ _).symm _ _ _ _ rfl
  · refine (cancel_mono (labelTuples X n)).1 ?_
    rw [labelPoints.toTuples_labelTuples]
    refine (operationTuple_labelledTuples X W _ _).trans (Category.assoc _ _ _).symm

variable {X W n} {Y : HeckeActionOperad.{u + 1}} (f : Y ⟶ HeckeActionOperad.moduleObject n)

/-- The operation of a map to the module. -/
abbrev moduleOperation : HeckeOperation.{u} :=
  (SubOperation.toOperation (ComposableArrows.mk₁ f)).obj
    (LanglandsTheory.startPart (labelRoot.{u} n))

/-- The labels of its output. -/
def operationLabels : Fin (outputSlot (moduleOperation f)).labels ≃ ULift.{u} (Fin n) :=
  moduleLabels n

variable (X W) in
/-- The spectral points over a map to the module, as local systems with a tuple. -/
def operationSystems : operationPoints (dgOperations X W) (moduleOperation f) ⟶
    Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :=
  moduleTuples X W (outputSlot_labelIdentity n) (operationLabels f)

/-- They keep the dg algebras. -/
theorem operationSystems_algebra :
    operationSystems X W f ≫ Prestack.dgPoints.algebra _ =
      operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) (moduleOperation f) :=
  moduleTuples_algebra _ _ _ _

/-- **Transport to the identity of the module** keeps the local systems with their tuples. -/
theorem isTransportedMap_operationSystems :
    IsTransportedMap (dgAlgebrasOf X W)
      (LanglandsTheory.pushHom (π := HeckeActionOperad.toFinPtd) (σ := ComposableArrows.mk₁ f)
        (labelRoot.{u} n))
      (Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))))
      (operationSystems X W f) (labelPointsToDgPoints X W n) := by
  have h := isTransportedMap_moduleTuples (X := X) (W := W)
    (f := LanglandsTheory.pushHom (π := HeckeActionOperad.toFinPtd) (σ := ComposableArrows.mk₁ f)
      (labelRoot.{u} n)) (operationLabels f) (moduleLabels n) (φ := id)
    (fun i => congrArg (moduleLabels n) (slotLabel_id _ _ i))
    (outputSlot_labelIdentity n) (outputSlot_labelIdentity n)
  rw [tupleChange_id, Prestack.dgPointsMap_id, Category.comp_id] at h
  rw [← moduleTuples_labelIdentity]
  exact h

/-- **Sections descend from the spectral points over a map to the module** to the local systems with
a tuple. -/
theorem descends_operationSystems {E S : SSet.{u + 1}} [Quasicategory S] {q : E ⟶ S}
    (hq : InnerFibration q) (v : DGAlgebra k ⟶ S) :
    MarkedPair.Descends q
      (Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))) ≫ v)
      (operationSystems X W f) := by
  obtain ⟨t, h, hb, h₀, h₁⟩ := isTransportedMap_operationSystems (X := X) (W := W) f
  let A := Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n)))
  have hl : labelPointsToDgPoints X W n ≫ A ≫ v = labelPoints.toDGAlgebra X W n ≫ v := by
    rw [← Category.assoc, labelPointsToDgPoints_algebra]
  have ht : (t.target ≫ labelPointsToDgPoints X W n) ≫ A ≫ v =
      operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) (moduleOperation f) ≫ v :=
    (Category.assoc _ _ _).trans ((congrArg (t.target ≫ ·) hl).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) t.target_base)))
  refine (MarkedPair.descends_iff_of_homotopy hq h
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hb).trans (Category.assoc _ _ _))) h₀ h₁
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (operationSystems_algebra f))) ht).2 ?_
  refine (LanglandsTheory.SpectralFibre.descends_of_hasLiftingProperty hq _ _
    (hasLiftingProperty_labelPointsToDgPoints X W n)).comp ?_
  rw [hl]
  let g := (SubOperation.toOperation (ComposableArrows.mk₁ f)).map
    (LanglandsTheory.pushHom (π := HeckeActionOperad.toFinPtd) (labelRoot.{u} n))
  refine LanglandsTheory.Sections.descends_transport hq v (leftFibrations_dgPointsOver X W) g
    (fun C θ hθ A w hw hA => exists_dgPoints_lift X W θ (fun c => ?_) A w hw hA) t.target
    t.target_base t.path
    (t.path_toOperation.trans (congrArg (snd _ _ ≫ ·)
      (LanglandsTheory.Hecke.partEdge_toOperation _))) t.path_base t.ι₀_path t.ι₁_path
  have key : ∀ {ρ ρ' : HeckeOperation.{u}} (g : ρ ⟶ ρ') (_ : KeepsOutput g)
      (a : Arrow HeckeOperation.{u}), a = Arrow.mk (𝟙 ρ) ∨ a = Arrow.mk g →
        KeepsTuples X a.hom := by
    rintro ρ ρ' g hg a (rfl | rfl)
    exacts [KeepsOutput.keepsTuples ⟨rfl, rfl⟩, hg.keepsTuples]
  exact key g ⟨rfl, rfl⟩ _ (hθ c)

end SatakeTheory

end
