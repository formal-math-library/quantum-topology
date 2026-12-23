/-
The product of two links drawn by disjoint curves.
-/
import Canon.Lemmas.MixedLemmas.Skein.DiagramEnds
import Canon.Lemmas.MixedLemmas.Skein.DrawnEnds
import Canon.Lemmas.MixedLemmas.Skein.DrawnUnique
import Canon.Lemmas.MixedLemmas.Skein.EndsBefore

/-!
# The product of two links drawn by disjoint curves

The product of two links of a marked surface has the second one on top of the first.  So if the ends
of the curves `C`, which draw the first link, come before those of the disjoint curves `C'`, which
draw the second one, the product is drawn by `C ∪ C'`: both links are drawn along one flow, at
heights less than a number `r` for `C` and greater than `r` for `C'`, and then their union is their
stack.

## Main results

* `Supplements.exists_isFlatlyDrawnBy_union`: the product is drawn by both sets of curves.
* `Supplements.mk_mul_mk_of_isDrawnBy`: the product of two skeins.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein MixedLemmas.Skein

noncomputable section

namespace Supplements

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {L L' : MarkedLink (𝓡∂ 2) B} {D D' : SurfaceDiagram B}

/-- **The product of two links drawn by disjoint curves.**  Let two links of a marked surface be
represented by disjoint diagrams without crossings such that in every interval of the boundary
without marked points the ends of the first diagram come before those of the second.  Then the
product of the links is drawn by the curves of both diagrams. -/
theorem exists_isFlatlyDrawnBy_union [T2Space F] [SecondCountableTopology F] (hB : B.Finite)
    (hL : IsDrawnBy o L D) (hL' : IsDrawnBy o L' D') (hD : D.crossings = ∅) (hD' : D'.crossings = ∅)
    (hd : Disjoint D.carrier D'.carrier) (h : EndsBefore o B D.carrier D'.carrier) :
    ∃ U : MarkedLink (𝓡∂ 2) B, IsFlatlyDrawnBy o U (D.carrier ∪ D'.carrier) ∧
      MarkedLinkClass.mk L * MarkedLinkClass.mk L' = MarkedLinkClass.mk U := by
  have hfin := FurtherNotions.MarkedLinks.finite_carrier_inter_boundary D
  have hfin' := FurtherNotions.MarkedLinks.finite_carrier_inter_boundary D'
  obtain ⟨φ, hφ, -, hE⟩ := hL.exists_push_ends
  obtain ⟨φ', hφ', -, hE'⟩ := hL'.exists_push_ends
  obtain ⟨χ, hχ, r, hr, he, he'⟩ := exists_isForwardFlow_apply_eq hB hφ hφ' hfin hfin'
    (fun e he => by
      obtain ⟨q, hq, rfl⟩ := hE.le he
      refine ⟨(q.1, Real.exp q.2), hq.2, Real.exp_pos _, rfl, fun s hs hs' => ?_⟩
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact disjoint_left.1 hd he.1 hs'.1
      · exact h.notMem hφ hq.2 hs.1 hlt he.1 hs'.1)
    fun e he => by
      obtain ⟨q, hq, rfl⟩ := hE'.le he
      exact ⟨(q.1, Real.exp q.2), hq.2, Real.exp_pos _, rfl⟩
  -- the heights
  have hh : ∀ e ∈ D.carrier ∩ (𝓡∂ 2).boundary F ∪ D'.carrier ∩ (𝓡∂ 2).boundary F, ∃ t : ℝ,
      (∃ b ∈ B, χ (Real.exp t) b = e) ∧
        (e ∈ D.carrier ∧ t < Real.log r ∨ e ∈ D'.carrier ∧ Real.log r < t) := by
    rintro e (hm | hm)
    · obtain ⟨b, hb, t, ht, hbe⟩ := he e hm
      exact ⟨Real.log t, ⟨b, hb, by rwa [Real.exp_log ht.1]⟩,
        Or.inl ⟨hm.1, Real.log_lt_log ht.1 ht.2⟩⟩
    · obtain ⟨b, hb, t, ht, hbe⟩ := he' e hm
      exact ⟨Real.log t, ⟨b, hb, by rwa [Real.exp_log (hr.trans ht)]⟩,
        Or.inr ⟨hm.1, Real.log_lt_log hr ht⟩⟩
  choose! t htB ht using hh
  obtain ⟨η, hη, hηe, hηC, hηC'⟩ := exists_heights D.isCompact_carrier.isClosed
    D'.isCompact_carrier.isClosed hd (hfin.union hfin') ht
  have hend : ∀ e ∈ D.carrier ∩ (𝓡∂ 2).boundary F ∪ D'.carrier ∩ (𝓡∂ 2).boundary F,
      (∃ b ∈ B, χ (Real.exp (η e)) b = e) ∧ ∀ᶠ x in 𝓝[(𝓡∂ 2).boundary F] e, η x = η e :=
    fun e he => by
      rw [(hηe e he).self_of_nhds]
      exact ⟨htB e he, (hηe e he).filter_mono nhdsWithin_le_nhds⟩
  obtain ⟨K, hK, hKL⟩ := hL.exists_isFlatlyDrawnBy hD
  obtain ⟨K', hK', hKL'⟩ := hL'.exists_isFlatlyDrawnBy hD'
  obtain ⟨M, hM, hMC, hMr⟩ := exists_isDrawnAlong hB hK hχ hη (fun e he => hend e (Or.inl he))
    fun x hx => hη.continuous.continuousAt.eventually_lt_const (hηC x hx)
  obtain ⟨M', hM', hMC', hMr'⟩ := exists_isDrawnAlong hB hK' hχ hη (fun e he => hend e (Or.inr he))
    fun x hx => hη.continuous.continuousAt.eventually_const_lt (hηC' x hx)
  have hlow : ∀ p ∈ M.1, p.2 < Real.log r := fun p hp => by
    obtain ⟨n, m, c, a, -, -, -, hg, -⟩ := hMC
    exact (hg p hp).trans_lt (hMr p hp)
  have hhigh : ∀ p ∈ M'.1, Real.log r < p.2 := fun p hp => by
    obtain ⟨n, m, c, a, -, -, -, hg, -⟩ := hMC'
    exact (hMr' p hp).trans_eq (hg p hp).symm
  have hdis : Disjoint M'.1 M.1 := disjoint_left.2 fun p hp hp' => (hlow p hp').not_gt (hhigh p hp)
  let U : MarkedLink (𝓡∂ 2) B := ⟨M'.1 ∪ M.1, M'.2.union M.2 hdis⟩
  refine ⟨U, ⟨χ, η, ?_⟩, ?_⟩
  · obtain ⟨n, m, c, a, h1, h2, h3, h4, h5⟩ := hMC'.union hMC hdis (U := U) rfl
    exact ⟨n, m, c, a, hχ, hη, h1, h2, h3, h4, by rw [union_comm, h5]⟩
  · have h1 := mk_mul_mk_eq_mk_union (U := U)
      (fun p hp q hq _ => (hlow p hp).trans (hhigh q hq)) rfl
    rwa [hM, hM', hKL, hKL'] at h1

/-- **The product of two skeins drawn by disjoint curves.**  Under the same hypotheses, the product
of the two skeins is that of every link which is represented by the union of the diagrams. -/
theorem mk_mul_mk_of_isDrawnBy [T2Space F] [SecondCountableTopology F] (hB : B.Finite)
    (hL : IsDrawnBy o L D) (hL' : IsDrawnBy o L' D') (hD : D.crossings = ∅) (hD' : D'.crossings = ∅)
    (hd : Disjoint D.carrier D'.carrier) (h : EndsBefore o B D.carrier D'.carrier)
    {U : MarkedLink (𝓡∂ 2) B} {E : SurfaceDiagram B} (hU : IsDrawnBy o U E) (hE : E.crossings = ∅)
    (hc : E.carrier = D.carrier ∪ D'.carrier) (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule.mk o R A L * MarkedSkeinModule.mk o R A L' =
      MarkedSkeinModule.mk o R A U := by
  obtain ⟨U', hU', e⟩ := exists_isFlatlyDrawnBy_union hB hL hL' hD hD' hd h
  obtain ⟨K, hK, hKU⟩ := hU.exists_isFlatlyDrawnBy hE
  rw [MarkedSkeinModule.mk_mul_mk]
  exact congrArg (fun q : MarkedLinkClass (𝓡∂ 2) B => Submodule.Quotient.mk (Finsupp.single q 1))
    (e.trans ((hU'.mk_eq_mk hB (hc ▸ hK)).trans hKU))

end Supplements
