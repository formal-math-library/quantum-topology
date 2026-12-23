/-
The structures that the triangles of a two-handle turned around join, for pure exchanges.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.OfficialExchanges
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureFamilies
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.TurnedStructures
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ModelTriples

/-!
# Triangles of pure exchanges

Let the circles of a two-handle turned around be a pure exchange of the pair `P` of handlebodies for
the pair `Q`.  The triangles from one `Spin^c` structure may end in several structures, but only one
of these has the pair `Q`.

## Main results

* `RefinedNotions.SignedNaturality.arePureExchanged_turned`: the circles.
* `RefinedNotions.SignedNaturality.HasTriangle.mem_spinGenerators_of_isPureExchange`: triangles that
  end at a generator with the label of `Q`.
* `RefinedNotions.SignedNaturality.HasTriangle.eq_of_isDiagramPair`: the structures.
-/

noncomputable section

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.OpenBook BasedSurface
open FurtherProofs.ContactClass hiding integralGroup
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal

namespace RefinedNotions.SignedNaturality

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {k : (reversed X₀).SpinClass} {s t t' : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path} {F : BasedSurface}
  {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {P Q : BodyPair F} (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
  (hP : IsDiagramPair k n₀.diagram d₀ P) (hPQ : IsPureExchange P Q)
  (hQ : IsDiagramPair t n.diagram d Q)
include hσ hP hPQ hQ

/-- **The circles of a two-handle turned around** are a pure exchange if the pairs are. -/
theorem arePureExchanged_turned :
    ArePureExchanged (E := pointed n₀.diagram (pos_of_turnedTwoHandle σ)) (0 : Fin 1)
      (pairTuples (E := pointed n₀.diagram (pos_of_turnedTwoHandle σ)) d₀ (0 : Fin 1) P)
      (pairTuples (E := pointed n₀.diagram (pos_of_turnedTwoHandle σ)) d₀ (0 : Fin 1) Q)
      ![n₀.diagram.lower, n₀.diagram.upper, σ.third] ![0, 1, 2] :=
  ⟨rfl, F, d₀, P, Q, hP.isReadOn, hPQ, rfl, rfl, isAdmissibleFamily_turned σ hσ hP hQ _⟩

/-- **The triangles from one structure** that end at generators with the label of the pair `Q` end
in one structure. -/
theorem HasTriangle.mem_spinGenerators_of_isPureExchange (ht : HasTriangle σ k t)
    {x : n₀.diagram.Generator} (hx : x ∈ n₀.diagram.spinGenerators k)
    {q : (turnedMulti σ).Generator 1 2} (hq : q ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2)
    {v : (turnedMulti σ).Generator 0 2}
    (hv : v.1 ∈ pairTuples (E := pointed n₀.diagram (pos_of_turnedTwoHandle σ)) d₀ (0 : Fin 1) Q
      n₀.diagram.lower σ.third)
    (ψ : (turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x q v) {y : n.diagram.Generator}
    (hy : Carries σ.surfaceEquiv.1 v.1 y.1) : y ∈ n.diagram.spinGenerators t := by
  obtain ⟨x', hx', q', hq', v', y', hy', hv', ⟨ψ'⟩⟩ := ht
  have H := arePureExchanged_turned hσ hP hPQ hQ
  have hM := areFamilies_tripleData σ.toTripleData (pos_of_turnedTwoHandle σ)
  have H' : IsPureSetting (turnedMulti σ) (0 : Fin 1) ![0, 1, 2] := H.isPureSetting hM
  obtain ⟨_, κ, hκ⟩ := H.exists_labelGenerators_eq hM
  obtain ⟨χ, -⟩ := hasOneTorsionClass_of_isPureIn H'.one (0 : Fin 1) (a := 1) (b := 2) (by decide)
    (H'.pure 1 2 rfl rfl) q' q hq' hq
  have h' := (mem_pairTuples_turned_iff (n := withClass n (isAdmissibleFor_hat
    (isAdmissible_turned σ).2 t)) σ hσ hP hQ hv' hy').2 hQ
  obtain ⟨φ⟩ := joinedPoints_of_isPureIn H'.one (i := 0) (l := 2) (by decide)
    (H'.span 0 1 2 rfl rfl rfl) (SpinClass.joined_of_mem_spinGenerators n₀.diagram hx' hx) ⟨χ⟩
      (((hκ 0 2 rfl).2 rfl).subset h') (((hκ 0 2 rfl).2 rfl).subset hv) ψ' ψ
  obtain ⟨hD, hD', -⟩ := RationalGrading.crossing_families n.diagram
  obtain ⟨hl, hu, -, -, -, hh, hh'⟩ := σ.surfaceEquiv.2.1
  obtain ⟨Ψ, -⟩ := exists_equiv_of_carries ((turnedMulti σ).isCurveFamily_curve 0)
    ((turnedMulti σ).isCurveFamily_curve 2) hD hD' hh hh' σ.intertwines hl hu hv' hy
  exact (SpinClass.mem_spinGenerators_iff_joined n.diagram hy').2 ⟨Ψ φ⟩

/-- **The triangles from one structure** end in one structure with the pair `Q`. -/
theorem HasTriangle.eq_of_isDiagramPair (hQ' : IsDiagramPair t' n.diagram d Q)
    (ht : HasTriangle σ k t) (ht' : HasTriangle σ k t') : t' = t := by
  obtain ⟨x, hx, q, hq, v, y, hy, hv, ⟨ψ⟩⟩ := ht'
  obtain ⟨u, -, hu⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram y
  have h' := (mem_pairTuples_turned_iff (n := withClass n (isAdmissibleFor_hat
    (isAdmissible_turned σ).2 t)) σ hσ hP hQ hv hy).2 hQ'
  exact (hu t' hy).trans (hu t (ht.mem_spinGenerators_of_isPureExchange hσ hP hPQ hQ hx hq h' ψ
    hv)).symm

omit hPQ in
/-- **A triangle that ends at a generator with the label** of the pair `Q` ends in a structure with
this pair. -/
theorem exists_hasTriangle_of_mem_pairTuples {x : n₀.diagram.Generator}
    (hx : x ∈ n₀.diagram.spinGenerators k) {q : (turnedMulti σ).Generator 1 2}
    (hq : q ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2) {v : (turnedMulti σ).Generator 0 2}
    (hv : v.1 ∈ pairTuples (E := pointed n₀.diagram (pos_of_turnedTwoHandle σ)) d₀ (0 : Fin 1) Q
      n₀.diagram.lower σ.third)
    (ψ : (turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x q v) :
    ∃ t, IsDiagramPair t n.diagram d Q ∧ HasTriangle σ k t := by
  obtain ⟨y, hy⟩ := exists_carries_turned σ hσ hP hQ v
  obtain ⟨u, hu, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram y
  exact ⟨u, (mem_pairTuples_turned_iff (n := withClass n (isAdmissibleFor_hat
    (isAdmissible_turned σ).2 t)) σ hσ hP hQ hy hu).1 hv, x, hx, q, hq, v, y, hu, hy, ⟨ψ⟩⟩

end RefinedNotions.SignedNaturality

end
