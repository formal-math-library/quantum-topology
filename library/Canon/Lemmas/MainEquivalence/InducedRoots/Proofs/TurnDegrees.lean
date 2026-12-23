import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairBundles
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TurnPairs
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalSources

/-!
# Degrees that are lost by two colours in turn

A representation of dimension one gives a line on each bundle. If two colours act in turn, a chain
over a field loses the sum of the degrees that its two steps lose.

## Main results

* `MainEquivalence.losesDegree_iff`: the degree that a chain over a field loses.
* `MainEquivalence.exists_losesDegree_pair`: two colours in turn.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsSpectral SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsStatement.HeckeActionOperad

namespace MainEquivalence

section Degrees

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) {z : (labelsActionFibre L e).obj}
  (hz : IsField ((labelsActionFibre L e).p.obj z))

include hW hz

/-- The degree that a chain over a field loses is the difference of the degrees of its bundles. -/
theorem losesDegree_iff {q q' w : ℤ}
    (h : HasFibreDegree (((labelsLast L e).obj z).fst.point.torsor.associatedBundle W) q)
    (h' : HasFibreDegree (((labelsFirst L e).obj z).fst.point.torsor.associatedBundle W) q') :
    losesDegree L e W w z ↔ q' = q + w := by
  refine ⟨fun hw => ?_, fun hw z' f hz' d hd => ?_⟩
  · have : Nontrivial ((labelsFirst L e).obj z).fst.point.algebra := hz.nontrivial
    exact eq_of_hasFibreDegree_of_hom (𝟙 _) hW (hw (𝟙 z) hz q h) h'
  · have : Nontrivial ((labelsLast L e).obj z').fst.point.algebra := hz'.nontrivial
    let g₁ : ((labelsLast L e).obj z).fst.point ⟶ ((labelsLast L e).obj z').fst.point :=
      ((labelsLast L e).map f).fst.point
    let g₂ : ((labelsFirst L e).obj z).fst.point ⟶ ((labelsFirst L e).obj z').fst.point :=
      ((labelsFirst L e).map f).fst.point
    rw [eq_of_hasFibreDegree_of_hom g₁ hW h hd, ← hw]
    exact hasFibreDegree_of_mapOver g₂.torsor h'

end Degrees

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {n r t s : ℕ}
  (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q) (e : Fin (t + 1) → Fin s)
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1)

include hW

/-- Chains over a field by which two colours act in turn lose the sum of the degrees that are lost
by each of them. -/
theorem exists_losesDegree_pair {z : (pairFibre L q hq e).obj}
    (hz : IsField ((pairFibre L q hq e).p.obj z)) :
    ∃ a b : ℤ, losesDegree L _ W a ((firstOfPair L q hq e).obj z) ∧
      losesDegree L _ W b ((laterOfPair L q hq e).obj z) ∧
        ∀ w, losesDegree L e W w ((joinOfPair L q hq e).obj z) → w = a + b := by
  obtain ⟨α⟩ := nonempty_firstOfPair_first L q hq e
  obtain ⟨β⟩ := nonempty_laterOfPair_last L q hq e
  obtain ⟨θ, -⟩ := exists_pairsOfPair L q hq e
  have key {E : BunPoint X (hopfGroup k H)} (hE : IsField E.algebra) :
      ∃ q, HasFibreDegree (E.torsor.associatedBundle W) q := by
    have := hE.isDomain
    exact exists_hasFibreDegree_of_isDomain (R := E.algebra)
      (StatementNotions.isInvertible_of_rank_one
        (hW ▸ E.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
  have hz₁ : IsField ((labelsActionFibre L _).p.obj ((firstOfPair L q hq e).obj z)) :=
    ((firstOfPair L q hq e).w_obj z).symm ▸ hz
  have hz₂ : IsField ((labelsActionFibre L _).p.obj ((laterOfPair L q hq e).obj z)) :=
    ((laterOfPair L q hq e).w_obj z).symm ▸ hz
  have hz₃ : IsField ((labelsActionFibre L _).p.obj ((joinOfPair L q hq e).obj z)) :=
    ((joinOfPair L q hq e).w_obj z).symm ▸ hz
  obtain ⟨a, ha⟩ := key (E := ((labelsFirst L _).obj ((firstOfPair L q hq e).obj z)).fst.point) hz₁
  obtain ⟨b, hb⟩ := key (E := ((labelsLast L _).obj ((firstOfPair L q hq e).obj z)).fst.point) hz₁
  obtain ⟨c, hc⟩ := key (E := ((labelsLast L _).obj ((laterOfPair L q hq e).obj z)).fst.point) hz₂
  have hb' := hasFibreDegree_of_mapOver (θ.toNatTrans.app z).fst.point.torsor hb
  have ha' := hasFibreDegree_of_mapOver (α.toNatTrans.app z).fst.point.torsor ha
  have hc' := hasFibreDegree_of_mapOver (β.toNatTrans.app z).fst.point.torsor hc
  exact ⟨a - b, b - c, (losesDegree_iff hW hz₁ hb ha).2 (by ring),
    (losesDegree_iff hW hz₂ hc hb').2 (by ring), fun w hw => by
      linarith [(losesDegree_iff hW hz₃ hc' ha').1 hw]⟩

end MainEquivalence

end
