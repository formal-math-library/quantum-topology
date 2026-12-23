import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationTransport

/-!
# Bundles over an operation that only changes labels

Over an operation between tuples in which no colour acts on the module the chains are bundles with a
root and points at the labels of the end.  Up to homotopy the part at the start has the same bundle
and the points at the labels of the start, and the part at the end is the chain itself.

## Main definitions and results

* `SatakeTheory.ModuleFibre.relabelPoints`: the map of dg points of a change of labels.
* `SatakeTheory.ModuleFibre.exists_homotopy_toStart`, `SatakeTheory.ModuleFibre.exists_homotopy_toEnd`:
  the homotopies.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory.ModuleFibre

section Parts

variable {Y Z : HeckeActionOperad.{u}} (f : Y ⟶ Z)

/-- A map of tuples as an operation with the module as output. -/
abbrev mapOperation : ModuleOperation.{u} := ⟨Y, Z, f⟩

/-- The identity of its start is a part of it. -/
def toStart : mapOperation f ⟶ identityOperation Y where
  pre := 𝟙 Y
  post := f
  fac := by simp
  map_root := ModuleOperation.positionsMap_modulePosition f

/-- The identity of its end is a part of it. -/
def toEnd : mapOperation f ⟶ identityOperation Z where
  pre := f
  post := 𝟙 Z
  fac := by simp
  map_root := ModuleOperation.positionsMap_modulePosition (𝟙 Z)

end Parts

/-- The start of an operation by which no colour acts is its one cut. -/
theorem cutTuple_lift {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (L : StackLine (bunStack X G)) {ρ σ : ModuleOperation.{u + 1}} (hρ : IsIdle ρ) (o : ρ ⟶ σ)
    (c : GlobalCut σ) : cutTuple L (c.lift o) = startFunctor L ρ :=
  congrArg (cutTuple L) (hρ.subsingleton_globalCut.elim _ _)

section Labels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H))) {a b : ℕ}
  (φ : Fin a → Fin b)

/-- The map of dg points of a change of labels. -/
abbrev relabelPoints : (Prestack.dgPoints (rootedTuples L b).deRham : SSet.{u + 1}) ⟶
    (Prestack.dgPoints (rootedTuples L a).deRham : SSet.{u + 1}) :=
  Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (relabel L fun i => ULift.up (φ i.down)))

/-- It keeps the algebras. -/
theorem relabelPoints_algebra :
    relabelPoints L φ ≫ Prestack.dgPoints.algebra (rootedTuples L a).deRham =
      Prestack.dgPoints.algebra (rootedTuples L b).deRham :=
  Prestack.dgPointsMap_algebra _

end Labels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} (hf : IsIdle (mapOperation f))

include hf

/-- **The bundle and the points at the labels of the start** are, up to homotopy, those of the part
at the start. -/
theorem exists_homotopy_toStart
    {t : operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (mapOperation f)) ⟶
      operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (identityOperation Y))}
    (ht : (chainSpaceIso hG (mapOperation f)).hom ≫ t = Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (chainTransport hG (toStart f))) ≫
        (chainSpaceIso hG (identityOperation Y)).hom) :
    ∃ h : operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (mapOperation f)) ⊗ Δ[1] ⟶
          (Prestack.dgPoints (rootedTuples L Y.size).deRham : SSet.{u + 1}),
      h ≫ Prestack.dgPoints.algebra _ = fst _ _ ≫ operationPoints.base (globalOperations χ hχ)
        (globalAlgebras χ hχ) _ ∧
      ι₀ ≫ h = operationMap hG (startFunctor L (mapOperation f)) ≫ relabelPoints L f.label ∧
      ι₁ ≫ h = t ≫ operationMap hG (startFunctor L (identityOperation Y)) := by
  obtain ⟨h, hb, h₀, h₁⟩ :=
    exists_homotopy_cutTuple hG (toStart f) (GlobalCut.start (identityOperation Y)) ht
  rw [cutTuple_lift L hf] at h₀
  exact ⟨h, hb, h₀, h₁⟩

/-- **The bundle and the points at the end** are, up to homotopy, those of the chain. -/
theorem exists_homotopy_toEnd
    {t : operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (mapOperation f)) ⟶
      operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (identityOperation Z))}
    (ht : (chainSpaceIso hG (mapOperation f)).hom ≫ t = Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (chainTransport hG (toEnd f))) ≫
        (chainSpaceIso hG (identityOperation Z)).hom) :
    ∃ h : operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (mapOperation f)) ⊗ Δ[1] ⟶
          (Prestack.dgPoints (rootedTuples L Z.size).deRham : SSet.{u + 1}),
      h ≫ Prestack.dgPoints.algebra _ = fst _ _ ≫ operationPoints.base (globalOperations χ hχ)
        (globalAlgebras χ hχ) _ ∧
      ι₀ ≫ h = operationMap hG (startFunctor L (mapOperation f)) ∧
      ι₁ ≫ h = t ≫ operationMap hG (startFunctor L (identityOperation Z)) := by
  obtain ⟨h, hb, h₀, h₁⟩ := exists_homotopy_operationMap hG (toEnd f)
    (cutTupleTransport L (toEnd f) (GlobalCut.start (identityOperation Z))) ht
  rw [cutTuple_lift L hf] at h₀
  exact ⟨h, hb, h₀, h₁⟩

end SatakeTheory.ModuleFibre
end
