import Canon.Lemmas.SatakeTheory.Unique.Linear.LinearExtension
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.JoinTransport

/-!
# Induction from the tuples is linear over base colours

Representations are induced from the sheaves on tuples of points along a section.  Induction keeps
universal edges over the operators along which final arrows are transported.  Base colours beside a
tuple act on it with one Hecke input for each output, so induction is linear over them.

## Main results

* `SatakeTheory.keepsTransports_of_transportsFinal`: kept universal edges.
* `SatakeTheory.isCoCartesianEdge_of_linearArrows`: linearity.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory InfinityCat
  InfinityCat.vertArrows SSet DerivedGeometry LanglandsStatement LanglandsSpectral
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

/-- Two Hecke positions beside base colours that collapse to one position are equal. -/
theorem BesideBase.eq_of_collapseIndex {P : Fin 2 → Bool} {Y : FactorisationOperad.{u}}
    {p p' : Fin (2 * Y.index.card)} {a : Fin Y.index.card} (h : collapseIndex P p = some a)
    (h' : collapseIndex P p' = some a) (hp : ((doubledTuple Y).colour p).isHecke = true)
    (hp' : ((doubledTuple Y).colour p').isHecke = true) : p = p' :=
  position_ext ((isHecke_doubledTuple.1 hp).1.trans (isHecke_doubledTuple.1 hp').1.symm)
    ((collapseIndex_eq_some_iff.1 h).2.trans (collapseIndex_eq_some_iff.1 h').2.symm)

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
  exacts [key _ (fun _ _ _ => BesideBase.eq_of_collapseIndex (P := fun s => decide (s = 0))) h he,
    key _ (fun _ _ _ => BesideBase.eq_of_collapseIndex (P := fun s => decide (s = 1))) h he,
    key _ (fun _ _ _ => BesideBase.eq_of_collapseIndex (P := fun _ => true)) h he]

end SatakeTheory

end
