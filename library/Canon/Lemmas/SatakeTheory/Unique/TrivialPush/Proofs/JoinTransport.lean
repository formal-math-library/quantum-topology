import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialAdjunction
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedUnits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.CounitTransport
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.JoinCounits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.RestrictionCounits

/-!
# Transport of induction from the trivial bundles

Representations induced from sheaves on the tuples of points along a section are carried to each
other by the operations with at most one Hecke input.  Those induced from the trivial bundles are
also carried to each other by the joining of separate labels.

## Main results

* `SatakeTheory.transportsFinal_restrictToTuples`: transport along operators along which counits pull
  back.
* `SatakeTheory.transportsFinal_of_heckeInput`: transport along operators with one Hecke input.
* `SatakeTheory.transportsFinal_joinLabels`: transport along joins.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral Limits
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ W.obj}
  (hη : IsClassifyingStack k H η)

section

variable (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}

include hη in
/-- **Induction is transported** along operators along which counits pull back. -/
theorem transportsFinal_restrictToTuples
    (hN : ∀ c (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1})
      (leftFibrations_representationPoints X W) f c)
      (N : LiftedMaps (leftFibrations_representationPoints X W)
        (leftFibrations_lift_operationTuples X) (section_toOperation s) (section_toAlgebras s) M),
      N.PullsCounits) :
    TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) f := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  have := hR.1
  have := hT.1
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := innerFibration_moduleFamilyProj k
  obtain ⟨adj, σ, -, hσ₁, hσ₀, hσ, -⟩ :=
    exists_familyAdjunction s fun v y => exists_isHomUniversal_restrictToTuples hη s v y
  obtain ⟨c, hc⟩ := exists_natTrans_isFinalFrom (restrictToTuples_proj s) hσ₁ hσ₀ hσ
  have : Mono (s.left ≫ (representationPoints X W).hom) := by
    rw [Over.w s]
    exact inferInstanceAs (Mono (𝟙 _))
  have : Mono s.left := mono_of_mono s.left (representationPoints X W).hom
  exact transportsFinal_of_pullsCounits (leftFibrations_representationPoints X W)
    (leftFibrations_lift_operationTuples X) (section_toOperation s) (section_toAlgebras s) hR hT
    (liftsAlongOutputs_representationPoints X W) (liftsAlongOutputs_tuplePoints X) hN
    (keepsAt_restrictToTuples s) fun y => ⟨_, _, hc y⟩

include hη in
/-- **Induction is transported** along operators with at most one Hecke input over every output. -/
theorem transportsFinal_of_heckeInput (hf : ∀ a b c, f.index a = some c → f.index b = some c →
    (Y.colour a).isHecke = true → (Y.colour b).isHecke = true → a = b) :
    TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) f :=
  transportsFinal_restrictToTuples hη s fun c _ N =>
    pullsCounits_of_heckeInput hη N fun a b => hf a b c

end

attribute [local instance] DivisionRing.toRatAlgebra

include hη in
/-- **Induction from the trivial bundles is transported** along the joining of separate labels. -/
theorem transportsFinal_joinLabels {π : point k ⟶ W}
    {φ : spectralSpace X W ⟶ representationPoints X W}
    (hφ : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
      (spectralSpace X W) ≫ (mappingFibration.uncurry φ).left ≫ pullback.fst _ _ = tightValue X W)
    {Y : FactorisationOperad.{u + 1}} (hY : IsSeparate Y) :
    TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples (trivialBundles π φ)))
      (joinLabels Y) :=
  transportsFinal_restrictToTuples hη _ fun _ _ N => pullsCounits_joinLabels hη hφ hY N

end SatakeTheory

end
