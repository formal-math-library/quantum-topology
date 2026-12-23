import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.JoinedCounits
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.OneInputCounits
import Canon.Lemmas.SatakeTheory.Unique.Linear.LinearExtension
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialAdjunction
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedUnits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.CounitTransport

/-!
# Transport of representations induced along a section

Representations are induced from sheaves on the tuples of points along a section.  Operations with
at most one Hecke input over each output carry induced representations to induced ones, and so does
the joining of separate labels if the section is that of the trivial bundles.  As base colours
beside a tuple act on it with one Hecke input for each output, induction is linear over them.

## Main results

* `SatakeTheory.MainEquivalence.transportsFinal_restrictToTuples`: induction is transported along
  operators along which counits pull back.
* `SatakeTheory.MainEquivalence.transportsFinal_of_heckeInput`: it is transported along operators with
  at most one Hecke input over each output.
* `SatakeTheory.MainEquivalence.transportsFinal_joinLabels`: induction from the trivial bundles is
  transported along joins.
* `SatakeTheory.MainEquivalence.keepsTransports_of_transportsFinal`: universal edges are kept.
* `SatakeTheory.MainEquivalence.isCoCartesianEdge_of_linearArrows`: induction is linear over base
  colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  InfinityCat.vertArrows DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  ClassicalLanglands CartesianMonoidalCategory LanglandsSpectral Limits
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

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

end

/-- Two Hecke positions beside base colours that collapse to one position are equal. -/
theorem eq_of_collapseIndex {P : Fin 2 → Bool} {Y : FactorisationOperad.{u}}
    {p p' : Fin (2 * Y.index.card)} {a : Fin Y.index.card}
    (h : BesideBase.collapseIndex P p = some a) (h' : BesideBase.collapseIndex P p' = some a)
    (hp : ((BesideBase.doubledTuple Y).colour p).isHecke = true)
    (hp' : ((BesideBase.doubledTuple Y).colour p').isHecke = true) : p = p' :=
  BesideBase.position_ext ((BesideBase.isHecke_doubledTuple.1 hp).1.trans
    (BesideBase.isHecke_doubledTuple.1 hp').1.symm)
    ((BesideBase.collapseIndex_eq_some_iff.1 h).2.trans
      (BesideBase.collapseIndex_eq_some_iff.1 h').2.symm)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W}
  {σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)}
  (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) {G : tupleFamily X ⟶ representationFamily X W}
  (hσ₀ : σ ≫ π₀ _ _ _ = G) (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))

include hσ₁ hσ₀ hσ

/-- **Induction keeps universal edges** over operators along which final arrows are transported. -/
theorem keepsTransports_of_transportsFinal {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    (hf : TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) f) :
    KeepsTransports (tupleFamily.proj X) (representationFamily.proj X W) G f := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  have := hR.1
  have := hT.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  obtain ⟨c, hc⟩ := exists_natTrans_isFinalFrom (restrictToTuples_proj s) hσ₁ hσ₀ hσ
  have hG : G ≫ representationFamily.proj X W = tupleFamily.proj X := by
    rw [← hσ₀, ← restrictToTuples_proj s, Category.assoc]
    exact source_comp_proj hσ₁
  exact .of_keepsAt hR fun x y φ hφ => KeepsAt.of_transportsFinal (mapHo_restrictToTuples_comp s)
    (keepsAt_restrictToTuples s) (hasLifts_indexFunctor hR)
    ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hG)) c hc
    (hasLifts_indexFunctor hT) hf (IsHomLift.domain_eq _ f φ) (fun _ _ h => h) φ hφ

/-- **Induction is linear over base colours**: it keeps the universal edges over the operators by
which base colours beside a tuple act on it or are forgotten. -/
theorem isCoCartesianEdge_of_linearArrows [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η) (e : (tupleFamily X) _⦋1⦌)
    (he : IsCoCartesianEdge (tupleFamily.proj X) e)
    (h : (tupleFamily.proj X).app _ e ∈ BesideBase.linearArrows) :
    IsCoCartesianEdge (representationFamily.proj X W) (G.app _ e) := by
  have key {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) hf := keepsTransports_of_transportsFinal
    hσ₁ hσ₀ hσ (transportsFinal_of_heckeInput hη s (f := f) hf) e
  obtain ⟨Y, h | h | h⟩ := h
  exacts [key _ (fun _ _ _ => eq_of_collapseIndex (P := fun s => decide (s = 0))) h he,
    key _ (fun _ _ _ => eq_of_collapseIndex (P := fun s => decide (s = 1))) h he,
    key _ (fun _ _ _ => eq_of_collapseIndex (P := fun _ => true)) h he]

end SatakeTheory.MainEquivalence

end
