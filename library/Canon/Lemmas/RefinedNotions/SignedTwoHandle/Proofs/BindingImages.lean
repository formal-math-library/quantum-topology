/-
Images of elements of Floer homology over the integers under the surgery on a binding.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSides
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CarriedElements
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.IntegralClasses
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NullSides
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.FibredGenus

/-!
# Surgery on a binding in the theory of classes over the integers

In the theory of classes over the integers, elements that go to each other under the surgery on a
binding are an element and its image under the map of the two-handle turned around.  All sides below
the tube of the binding give the same.

## Main results

* `RefinedNotions.SignedNaturality.exists_isInSummand_of_bindingSurgery`: an element and its image.
* `RefinedNotions.SignedNaturality.goesTo_binding`: all sides below the tube of a binding.
-/

noncomputable section

open Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open StatementNotions StatementNotions.SignedFloerLimit
open FurtherProofs.ContactClass hiding integralGroup
open FarFloer.ContactIndependence GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold Topology Polynomial ENNReal

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ} {E : DualTube X S.result S.tube.1}
  (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
    S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1))
  {k : (reversed S.result).SpinClass} {s : (reversed X).SpinClass} {W W' : BasedSide X}

section Triple

variable {n₀ : FloerVertex (reversed S.result) .hat k} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path}
  {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations} (h₀ : IsAbsoluteFor k o₀)
  {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
    n.diagram.integralHomology o n.path .hat univ} (hm : IsIntegralTwoHandleMap σ o₀ o m)
include h₀ hm

/-- **The signs of the second diagram** of the surgery on a binding are absolute for all structures
in which triangles end. -/
theorem HasTriangle.isAbsoluteFor_of_bindingSurgery {t : (reversed X).SpinClass}
    (ht : HasTriangle σ k t) : IsAbsoluteFor t o := by
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction S.tube.1
  have hf : ∀ x, levelFn S.tube.1 x = 0 →
      (fun y => -q y) =ᶠ[𝓝 x] fun y => 1 - levelFn S.tube.1 y :=
    fun x hx => (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)
  let U : BasedSide X := ⟨n.side.carrier, n.side.exists_isSplittingSet, n.side.mem_frontier⟩
  have hU : n.side = turnedSide U := rfl
  have hB := isBelow_turned σ hU hq hq0 hqT
  obtain ⟨x, hx, -, -, -, y, hy, -⟩ := id ht
  let n' := withClass n (isAdmissibleFor_hat (isAdmissible_turned σ).2 t)
  obtain ⟨u⟩ := nonempty_vertexReading (pos_of_turnedTwoHandle σ) ⟨x, hx⟩
  obtain ⟨v⟩ := nonempty_vertexReading (n := n') (pos_of_turnedTwoHandle' σ) ⟨y, hy⟩
  have hn₀ : n₀.side.carrier = E.toBase ⁻¹' U.carrier := carrier_side_eq_preimage σ E hE
  obtain ⟨g, hg, h⟩ := exists_isUpperExchange E hf S.isTwoHandle.2.1 u v hB hn₀ hU
  exact ht.isAbsoluteFor hm h₀ (d₀ := u.chart.trans g.toDiffeomorph) (d := v.chart)
    (fun y => v.isSmoothEmbedding_incl.isEmbedding.injective (((v.incl_chart _).trans
      ((toBase_inclusion E hE σ y).symm.trans (congrArg E.toBase (u.incl_chart y).symm))).trans
        (hg _).symm)) (u.isDiagramPair.map g) v.isDiagramPair
    (isNullExchange_of_isUpperExchange S E hE hf S.isTwoHandle.2.1 hB (n := n') hn₀ hU hg h)

include hE in
/-- **Elements that go to each other** at the side of a triple for the surgery on a binding are an
element and its image. -/
theorem exists_isInSummand_of_bindingSurgery (hW : n.side = turnedSide W) (ho : IsAbsoluteFor s o)
    {x₀ : integralGroup n₀ o₀} {a} (ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a)
    {b : SignedFloerLimit (reversed X) s}
    (hb : integralClasses.GoesTo E W (SignedFloerLimit.of n₀ o₀ x₀) b) :
    ∃ x : integralGroup n o, IsOpenBookClass.IsInSummand n o x (m a) ∧
      SignedFloerLimit.of n o x = b := by
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction S.tube.1
  exact exists_isInSummand_of_goesTo (hof := surjective_of_isAbsoluteFor hasAbsoluteClass)
    (hR := fun h => h.chern.isPureExchange.lower_eq) hE
    (fun ho ho' _ _ _ h h' hst _ _ => eq_zero_of_point_eq signedNecks
      hasApartParts_signedSurfaces _ _ ho ho' h h' hst)
    (fun hi hg => ⟨.inl (isNullExchange_of_isCarriedSide S E hE (fun x hx => (hq0 x hx).mono
      fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)) S.isTwoHandle.2.1
        (isBelow_turned σ hW hq hq0 hqT) hi hg), rfl, rfl⟩)
    (isReadByExchanges signedNecks hm h₀ fun _ ht => ht.isAbsoluteFor_of_bindingSurgery h₀ hm)
      hW ho ha hb

end Triple

include hE in
/-- **The surgery on a binding** is the same at all sides below the tube. -/
theorem goesTo_binding (hW : IsTubeSide S.tube.1 W) (hW' : IsTubeSide S.tube.1 W')
    {a : SignedFloerLimit (reversed S.result) k} {c : SignedFloerLimit (reversed X) s}
    (h : integralClasses.GoesTo E W a c) : integralClasses.GoesTo E W' a c := by
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction S.tube.1
  have hf : ∀ x, levelFn S.tube.1 x = 0 →
      (fun y => -q y) =ᶠ[𝓝 x] fun y => 1 - levelFn S.tube.1 y :=
    fun x hx => (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)
  have hw := S.isTwoHandle.2.1
  exact goesTo_of_eqvGen (hof := surjective_of_isAbsoluteFor hasAbsoluteClass)
    (hR := fun h => h.chern.isPureExchange.lower_eq) hasStructures_integralClasses hf hw
    (.inl fun n => genus_pos_of_bindingSurgery S n.diagram)
    (fun hB hi hg => ⟨.inl (isNullExchange_of_isCarriedSide S E hE hf hw hB hi hg), rfl, rfl⟩)
    (hW.eqvGen_isTubeStep hw hq hq0 hqT hW') (hW.isBelow hw hq hq0 hqT)
      (hW'.isBelow hw hq hq0 hqT) h

end RefinedNotions.SignedNaturality

end

