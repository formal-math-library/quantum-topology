/-
A chart of space along a band that is attached to coupons.
-/
import Canon.Lemmas.RibbonGraph.Bands.Basic

/-!
# Charts along attached bands

A band that is attached to coupons continues into them as a surface of class `C¹`.  In a chart of
space along the band this surface is a plane.

* `RibbonGraphB.Diagram.IsBands.exists_chart`.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {β : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A chart along an attached band.**  It carries the rectangle to the band, and near the band
the coupons are the rest of the plane of the rectangle beyond its two ends. -/
theorem IsBands.exists_chart (h : D.IsBands β) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) :
    ∃ c : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ),
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ c.source ∧
      (∀ q ∈ bandSquare, c (q.1, q.2, 0) = β r q) ∧
      ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}),
        c p ∈ D.couponSet ↔ p.2.2 = 0 ∧ p.1 ∉ Ioo (0 : ℝ) 1 := by
  choose k top hk using D.exists_mem_legs hr
  choose x w hx hw hxw using fun e => h.attached r e (k e) (top e) (hk e)
  have hβ := h.contDiff r
  -- the coupons beyond the ends, as strips
  let A (e : Bool) (q : ℝ × ℝ) := D.plaque (k e) (baseStrip (x e) (w e) e (top e) q)
  have hA (e) : ContDiff ℝ ∞ (A e) :=
    (D.plaque_contDiff _).comp (contDiff_baseStrip (hx e) (hw e) _ _)
  obtain ⟨β', hβ', heq, hjet⟩ := exists_contDiff_jets hβ hA (S := Icc (-1) 1) fun e s hs => by
    obtain ⟨-, h2, -, h4⟩ := hxw e s hs
    exact ⟨(congrArg _ (baseStrip_level _ _ _ _ _)).trans h2.symm,
      fderiv_comp_baseStrip_fst (D.plaque_contDiff _) (hx e) (hw e) h4⟩
  have hder (t s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : fderiv ℝ β' (t, s) = fderiv ℝ (β r) (t, s) := by
    have h1 : IsClosed {q | fderiv ℝ β' q = fderiv ℝ (β r) q} :=
      isClosed_eq (hβ'.continuous_fderiv (by simp)) (hβ.continuous_fderiv (by simp))
    have h2 : univ ×ˢ Ioo (-1 : ℝ) 1 ⊆ {q : ℝ × ℝ | fderiv ℝ β' q = fderiv ℝ (β r) q} :=
      fun q hq => EventuallyEq.fderiv_eq <| eventually_of_mem
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq) fun p hp =>
          heq p.1 p.2 (Ioo_subset_Icc_self hp.2)
    refine closure_minimal h2 h1 ?_
    rw [closure_prod_eq, closure_Ioo (by norm_num)]
    exact ⟨subset_closure (mem_univ t), hs⟩
  -- the surface which consists of the band and of the strips beyond its ends
  let σ (q : ℝ × ℝ) := if q.1 < 0 then A false q else if q.1 < 1 then β' q else A true q
  have hσβ (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
      σ (t, s) = β r (t, s) := by
    rw [← heq t s hs]
    rcases ht.2.lt_or_eq with h1 | rfl
    · exact (if_neg ht.1.not_gt).trans (if_pos h1)
    · exact ((if_neg ht.1.not_gt).trans (if_neg (lt_irrefl _))).trans (hjet true s).1.symm
  have hσA (e) (q : ℝ × ℝ) (hq : 0 ≤ outward e * (q.1 - level e)) : σ q = A e q := by
    cases e
    · have h1 : q.1 ≤ 0 := by simpa [outward, level] using hq
      rcases h1.lt_or_eq with h2 | h2
      · exact if_pos h2
      · refine ((if_neg h2.not_lt).trans (if_pos (h2.trans_lt one_pos))).trans ?_
        have := (hjet false q.2).1
        rwa [show level false = q.1 from h2.symm] at this
    · have h1 : 1 ≤ q.1 := by simpa [outward, level] using hq
      exact (if_neg (one_pos.trans_le h1).not_gt).trans (if_neg h1.not_gt)
  have hA₁ (e s) : HasStrictFDerivAt (A e) (fderiv ℝ β' (level e, s)) (level e, s) :=
    (hjet e s).2 ▸ ((hA e).contDiffAt (x := (level e, s))).hasStrictFDerivAt (by simp)
  have hσ' (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasStrictFDerivAt σ (fderiv ℝ β' (t, s)) (t, s) := by
    have h1 := hβ'.contDiffAt (x := (t, s)) |>.hasStrictFDerivAt (by simp)
    have hfst : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 (t, s)) (𝓝 t) := continuous_fst.tendsto _
    rcases ht.1.eq_or_lt with rfl | h0
    · refine ((hA₁ false s).ite_fst_lt h1 fun z => (hjet false z).1.symm).congr_of_eventuallyEq ?_
      filter_upwards [hfst.eventually (gt_mem_nhds one_pos)] with q hq
      exact if_congr Iff.rfl rfl (if_pos hq).symm
    rcases ht.2.eq_or_lt with rfl | h3
    · refine (h1.ite_fst_lt (hA₁ true s) fun z => (hjet true z).1).congr_of_eventuallyEq ?_
      filter_upwards [hfst.eventually (lt_mem_nhds one_pos)] with q hq
      exact (if_neg hq.not_gt).symm
    · refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hfst.eventually (Ioo_mem_nhds h0 h3)] with q hq
      exact ((if_neg hq.1.not_gt).trans (if_pos hq.2)).symm
  have hf (q : ℝ × ℝ) : thicken σ (chartNormal (β r)) (q.1, q.2, 0) = σ q := by
    simp [thicken]
  obtain ⟨c, hc, hcf⟩ := exists_openPartialHomeomorph_of_injOn (f := thicken σ (chartNormal (β r)))
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0})
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)) (fun p hp p' hp' hpp => by
      obtain ⟨t, s, u⟩ := p
      obtain ⟨t', s', u'⟩ := p'
      obtain ⟨ht, hs, rfl : u = 0⟩ := hp
      obtain ⟨ht', hs', rfl : u' = 0⟩ := hp'
      rw [hf (t, s), hf (t', s'), hσβ t s ht hs, hσβ t' s' ht' hs'] at hpp
      rcases (h.injective r r _ _ ⟨ht, hs⟩ ⟨ht', hs'⟩ hpp).2 with h1 | ⟨h1, -⟩
      · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
      · simp [hr] at h1) fun ⟨t, s, u⟩ ⟨ht, hs, hu⟩ => by
      obtain rfl : u = 0 := hu
      obtain ⟨c, hc, hcf⟩ := exists_chart_thicken (hσ' t s ht)
        (hder t s hs ▸ h.immersion r _ ⟨ht, hs⟩) (contDiff_chartNormal hβ)
        (by rw [hder t s hs, chartNormal])
      exact ⟨c, hc, fun p _ => by rw [hcf]⟩
  have hcσ (q : ℝ × ℝ) : c (q.1, q.2, 0) = σ q := by rw [hcf, hf]
  refine ⟨c, hc, fun q hq => (hcσ q).trans (hσβ q.1 q.2 hq.1 hq.2), ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  rintro ⟨t, s, u⟩ hp
  have hps := hc hp
  obtain ⟨ht, hs, rfl : u = 0⟩ := hp
  have hcβ : c (t, s, 0) = β r (t, s) := (hcσ (t, s)).trans (hσβ t s ht hs)
  have hfst : Tendsto (fun p : ℝ × ℝ × ℝ => p.1) (𝓝 (t, s, 0)) (𝓝 t) := continuous_fst.tendsto _
  by_cases hend : ∃ e, t = level e
  · obtain ⟨e, rfl⟩ := hend
    obtain ⟨hx0, hb, hw0, -⟩ := hxw e s hs
    have hκ := D.plaque_contDiff (k e)
    have hx' := deriv_ne_zero_of_fderiv_eq hκ (hx e) (hw e) (h.immersion r (level e, s) ⟨ht, hs⟩)
      ((hder _ s hs).symm.trans (hjet e s).2)
    have h1 := eventually_mem_plaque_iff hκ.continuous
      (fun q hq q' hq' hqq => (D.plaque_injective _ _ q q' hq hq' hqq).2) (hx e) (hw e) hx0 hx' hw0
      c hps fun q hq => (hcσ q).trans (hσA e q hq)
    have h2 := (c.continuousAt hps).eventually ((hcβ.trans hb).symm ▸
      D.eventually_mem_couponSet_iff (k e) (q := (x e s, level (top e)))
        ⟨Ioo_subset_Icc_self hx0, by cases top e <;> simp [level]⟩)
    have h3 : ∀ᶠ p in 𝓝 (level e, s, (0 : ℝ)),
        p.1 ∉ Ioo (0 : ℝ) 1 ↔ 0 ≤ outward e * (p.1 - level e) := by
      cases e
      · filter_upwards [hfst.eventually (gt_mem_nhds one_pos)] with p hp
        simp [outward, level, hp]
      · filter_upwards [hfst.eventually (lt_mem_nhds one_pos)] with p hp
        simp [outward, level, hp]
    filter_upwards [h1, h2, h3] with p h1 h2 h3
    rw [h3, ← h1, h2]
  · have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun h0 => hend ⟨false, h0.symm⟩, ht.2.lt_of_ne fun h0 => hend ⟨true, h0⟩⟩
    have h1 : c (t, s, 0) ∉ D.couponSet := by
      rw [hcβ]
      intro h1
      obtain ⟨k', q', hq', hqq⟩ := mem_iUnion.1 h1
      obtain ⟨e, -, -, h2, -⟩ := h.meets r k' _ q' ⟨ht, hs⟩ hq' hqq.symm
      exact hend ⟨e, h2⟩
    filter_upwards [(c.continuousAt hps).eventually
        (D.isCompact_couponSet.isClosed.isOpen_compl.mem_nhds h1),
      hfst.eventually (isOpen_Ioo.mem_nhds ht')] with p hp hp'
    exact iff_of_false hp fun h2 => h2.2 hp'

end RibbonGraphB.Diagram
