/-
The sides of a strip between two cusps and the circular order of the cusps.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Sides
import Canon.Lemmas.Topology.TriangleDiscSign

/-!
# The sides of a strip and the circular order

An arc with a strip around it runs in the universal cover of a surface from a cusp `a` to another
cusp `b`. If the strip preserves orientation in a drawing of the cover in the disc, then the cusps
from `b` to `a` are on its left side.

## Main results

* `StatementNotions.OpenModuli.exists_sides_of_strip`: the two sides of a strip across the disc.
* `StatementNotions.OpenModuli.mem_cusp_iff_of_localSign`: the cusps on a side of a strip.
-/

open Filter Topology Set FareySet Complex

noncomputable section

namespace StatementNotions.OpenModuli

/-- The third of three points of the circle in cyclic order is on the left of the chord between the
first two. -/
theorem im_pos_of_sbtw {α β γ : Real.Angle} (h : sbtw α β γ) :
    0 < (((γ.toCircle : ℂ) - α.toCircle) / ((β.toCircle : ℂ) - α.toCircle)).im := by
  have hne : (β.toCircle : ℂ) - α.toCircle ≠ 0 := sub_ne_zero.2 fun e =>
    sbtw_irrefl_left (toCircle_coe_injective e ▸ h)
  refine (div_pos (cross_pos_of_sbtw h) (normSq_pos.2 hne)).trans_eq ?_
  rw [div_im, mul_im, conj_re, conj_im]
  ring

/-- A point of the circle between the first and the second of two points is on the right of their
chord. -/
theorem im_neg_of_sbtw {α β γ : Real.Angle} (h : sbtw β α γ) :
    (((γ.toCircle : ℂ) - α.toCircle) / ((β.toCircle : ℂ) - α.toCircle)).im < 0 := by
  have h1 := im_pos_of_sbtw h
  have hne : (α.toCircle : ℂ) - β.toCircle ≠ 0 := sub_ne_zero.2 fun e =>
    sbtw_irrefl_left (toCircle_coe_injective e ▸ h)
  have hne' : (β.toCircle : ℂ) - α.toCircle ≠ 0 := fun e => hne (by linear_combination -e)
  have h2 : ((γ.toCircle : ℂ) - α.toCircle) / ((β.toCircle : ℂ) - α.toCircle) =
      1 - ((γ.toCircle : ℂ) - β.toCircle) / ((α.toCircle : ℂ) - β.toCircle) := by
    field_simp
    ring
  rw [h2, sub_im, one_im]
  linarith

/-- **The two sides of a strip across the disc**, as preimages of the half-planes. The left side is
the upper half-plane if the strip preserves orientation. -/
theorem exists_sides_of_strip {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f stripSquare)
    (hinj : InjOn f stripSquare) (hb : ∀ q ∈ stripSquare, ‖f q‖ < 1) {α β : Real.Angle}
    (hαβ : α ≠ β) (h0 : Tendsto (fun t => f (0, t)) (𝓝[>] 0) (𝓝 (α.toCircle : ℂ)))
    (h1 : Tendsto (fun t => f (0, t)) (𝓝[<] 1) (𝓝 (β.toCircle : ℂ))) :
    ∃ k : ℂ → ℂ, Continuous k ∧
      (∀ z, ‖z‖ < 1 → ((k z).im = 0 ↔ ∃ t ∈ Ioo (0 : ℝ) 1, f (0, t) = z)) ∧
      (∀ γ, sbtw α β γ → 0 < (k γ.toCircle).im) ∧ (∀ γ, sbtw β α γ → (k γ.toCircle).im < 0) ∧
      ∀ q ∈ stripSquare, q.1 ≠ 0 → (0 < (k (f q)).im ↔
        (q.1 < 0 ↔ localSign (fun w => f (-w.im, w.re)) (1 / 2) = 1)) := by
  classical
  -- the strip, and far away a copy of the rest of the disc
  set R : ℂ → ℝ × ℝ := fun w => (-w.im, w.re) with hR
  have hRc : Continuous R := by fun_prop
  have hRi : Function.Injective R := fun w w' h => by
    rw [hR, Prod.mk.injEq, neg_inj] at h
    exact Complex.ext h.2 h.1
  have hRs : ∀ q : ℝ × ℝ, R ⟨q.2, -q.1⟩ = q := fun q => by simp [hR]
  set U : Set ℂ := R ⁻¹' stripSquare with hU
  have hUo : IsOpen U := isOpen_stripSquare.preimage hRc
  have hU1 : ∀ w ∈ U, w.re < 5 := fun w hw => lt_trans hw.2.2 (by norm_num)
  set V : Set ℂ := {w | ‖w - 10‖ < 1 ∧ w - 10 ∉ f '' stripSquare} with hV
  have hV1 : ∀ w ∈ V, 5 < w.re := fun w hw => by
    have h1 := (abs_re_le_norm (w - 10)).trans_lt hw.1
    rw [abs_lt, sub_re] at h1
    have : (10 : ℂ).re = 10 := rfl
    linarith [h1.1]
  let a : ℂ → ℂ := fun w => if w.re < 5 then f (R w) else w - 10
  have haU : ∀ w : ℂ, w.re < 5 → a w = f (R w) := fun w hw => if_pos hw
  have haV : ∀ w : ℂ, 5 < w.re → a w = w - 10 := fun w hw => if_neg hw.not_gt
  have hfR : ContinuousOn (fun w => f (R w)) U := hf.comp hRc.continuousOn fun w hw => hw
  have hac : ContinuousOn a (U ∪ V) := by
    rintro w (hw | hw)
    · exact ((hfR.continuousAt (hUo.mem_nhds hw)).congr (eventually_of_mem
        ((isOpen_lt continuous_re continuous_const).mem_nhds (hU1 w hw)) fun z hz =>
          (haU z hz).symm)).continuousWithinAt
    · exact ((continuous_id.sub continuous_const).continuousAt.congr (eventually_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (hV1 w hw)) fun z hz =>
          (haV z hz).symm)).continuousWithinAt
  have hai : InjOn a (U ∪ V) := by
    rintro w (hw | hw) w' (hw' | hw') h
    · rw [haU w (hU1 w hw), haU w' (hU1 w' hw')] at h
      exact hRi (hinj hw hw' h)
    · rw [haU w (hU1 w hw), haV w' (hV1 w' hw')] at h
      exact (hw'.2 ⟨R w, hw, h⟩).elim
    · rw [haV w (hV1 w hw), haU w' (hU1 w' hw')] at h
      exact (hw.2 ⟨R w', hw', h.symm⟩).elim
    · rw [haV w (hV1 w hw), haV w' (hV1 w' hw')] at h
      exact sub_left_injective h
  have ha1 : ∀ w ∈ U ∪ V, ‖a w‖ < 1 := by
    rintro w (hw | hw)
    · rw [haU w (hU1 w hw)]
      exact hb _ hw
    · rw [haV w (hV1 w hw)]
      exact hw.1
  have hline : ∀ t : ℝ, t < 5 → a t = f (0, t) := fun t ht => by
    rw [haU t (by rwa [ofReal_re]), hR]
    simp
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → (t : ℂ) ∈ U := fun t h0 h1 => by
    refine ⟨?_, ?_⟩ <;> simp [hR, h0, h1]
  have hcirc : ∀ θ : Real.Angle, ‖(θ.toCircle : ℂ)‖ = 1 := fun θ => Circle.norm_coe _
  have h0' : Tendsto (fun t : ℝ => a t) (𝓝[>] 0) (𝓝 (α.toCircle : ℂ)) :=
    h0.congr' (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 5)) fun t ht =>
      (hline t ht.2).symm)
  have h1' : Tendsto (fun t : ℝ => a t) (𝓝[<] 1) (𝓝 (β.toCircle : ℂ)) :=
    h1.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht =>
      (hline t (lt_trans ht (by norm_num))).symm)
  obtain ⟨k, hkc, hki, hks, hkout, hkax, hkmono⟩ := exists_straighten_of_crosscut
    (fun t h0 h1 => Or.inl (hmem t h0 h1)) hac hai ha1 (hcirc α) (hcirc β)
    (fun e => hαβ (toCircle_coe_injective e)) h0' h1'
  refine ⟨k, hkc, fun z hz => ?_, fun γ h => ?_, fun γ h => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ : ∃ w ∈ U ∪ V, a w = z := by
      by_cases h : z ∈ f '' stripSquare
      · obtain ⟨q, hq, rfl⟩ := h
        have h2 : (⟨q.2, -q.1⟩ : ℂ) ∈ U := by rwa [hU, mem_preimage, hRs]
        exact ⟨_, Or.inl h2, by rw [haU _ (hU1 _ h2), hRs]⟩
      · have h2 : z + 10 ∈ V := by
          rw [hV, mem_ofPred_eq, add_sub_cancel_right]
          exact ⟨hz, h⟩
        exact ⟨z + 10, Or.inr h2, by rw [haV _ (hV1 _ h2), add_sub_cancel_right]⟩
    rw [hkax w hw]
    constructor
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨t, ⟨ht0, ht1⟩, (hline t (by linarith)).symm⟩
    · rintro ⟨t, ht, e⟩
      rw [← hline t (by linarith [ht.2])] at e
      exact ⟨t, ht.1, ht.2, hai hw (Or.inl (hmem t ht.1 ht.2)) e.symm⟩
  · rw [hkout _ (hcirc γ).ge]
    exact im_pos_of_sbtw h
  · rw [hkout _ (hcirc γ).ge]
    exact im_neg_of_sbtw h
  -- the straightened strip meets the axis in its middle line
  have hgax : ∀ z ∈ U, (k (f (R z))).im = 0 ↔ z.im = 0 := fun z hz => by
    rw [← haU z (hU1 z hz), hkax z (Or.inl hz)]
    refine ⟨fun ⟨t, _, _, e⟩ => e ▸ ofReal_im t, fun h => ⟨z.re, hz.2.1, hz.2.2, ?_⟩⟩
    exact Complex.ext (ofReal_re _).symm (by rw [ofReal_im, h])
  have hax : ∀ q ∈ stripSquare, (k (f q)).im = 0 ↔ q.1 = 0 := fun q hq => by
    have h := hgax ⟨q.2, -q.1⟩ (by rwa [hU, mem_preimage, hRs])
    rwa [hRs, neg_eq_zero] at h
  have hkf : ContinuousOn (fun q => k (f q)) stripSquare := hkc.comp_continuousOn hf
  have hhalf : ∀ H ⊆ stripSquare, IsPreconnected H → (∀ q ∈ H, q.1 ≠ 0) →
      (∀ q ∈ H, 0 < (k (f q)).im) ∨ ∀ q ∈ H, (k (f q)).im < 0 := by
    intro H hH hHc hH0
    refine or_iff_not_imp_left.2 fun h q hq => ?_
    push Not at h
    obtain ⟨r, hr, hr0⟩ := h
    by_contra hq0
    obtain ⟨c, hc, hc0⟩ := hHc.intermediate_value hr hq
      (continuous_im.comp_continuousOn (hkf.mono hH)) ⟨hr0, not_lt.1 hq0⟩
    exact hH0 c hc ((hax c (hH hc)).1 hc0)
  have hm : ((0, 1 / 2) : ℝ × ℝ) ∈ stripSquare := ⟨by norm_num, by norm_num⟩
  have hopen : IsOpen ((fun q => k (f q)) '' stripSquare) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by rw [Module.finrank_prod, Complex.finrank_real_complex]; simp) isOpen_stripSquare hkf
      fun q hq q' hq' h => hinj hq hq' (hki h)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem _ hm)
  have hboth : ∀ s : ℝ, |s| < ε → ∃ q ∈ stripSquare, (k (f q)).im = s := fun s hs => by
    obtain ⟨q, hq, e⟩ := hεU (show k (f (0, 1 / 2)) + s * I ∈ _ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real]
      exact hs)
    refine ⟨q, hq, (congrArg im e).trans ?_⟩
    rw [add_im, (hax _ hm).2 rfl, zero_add, mul_I_im, ofReal_re]
  obtain ⟨q₁, hq₁, e₁⟩ := hboth (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨q₂, hq₂, e₂⟩ := hboth (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hl := hhalf _ (fun q h => h.1) isPreconnected_stripSquare_left fun q h => h.2.ne
  have hr := hhalf _ (fun q h => h.1) isPreconnected_stripSquare_right fun q h => h.2.ne'
  -- the local sign of the strip
  have hx : (1 / 2 : ℂ) ∈ U := by
    have := hmem (1 / 2) (by norm_num) (by norm_num)
    simpa using this
  have hre : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext (ofReal_re _) (by rw [ofReal_im, hz])
  have hgi : InjOn (fun w => f (R w)) U := fun w hw w' hw' h => hRi (hinj hw hw' h)
  have hsign : localSign (fun w => k (f (R w))) (1 / 2) =
      localSign (fun w => f (R w)) (1 / 2) := by
    have h2 := localSign_comp (k := k) hUo hfR hgi isOpen_univ hkc.continuousOn hki.injOn hx
      (mem_univ _)
    rwa [hks, one_mul] at h2
  have key := MarkedSurface.localSign_eq_one_iff_of_axis (g := fun w => k (f (R w))) hUo
    (hkc.comp_continuousOn hfR) (fun w hw w' hw' h => hgi hw hw' (hki h)) hx (by simp) hgax
    fun z hz w hw hz0 hw0 hzw => by
      have h2 := hkmono z.re w.re hz.2.1 hzw hw.2.2
      rwa [hre z hz0, hre w hw0, haU z (hU1 z hz), haU w (hU1 w hw)] at h2
  rw [hsign] at key
  have hne : ∀ {q : ℝ × ℝ}, q ∈ stripSquare → (k (f q)).im ≠ 0 → q.1 < 0 ∨ 0 < q.1 :=
    fun hq h => lt_or_gt_of_ne fun h0 => h ((hax _ hq).2 h0)
  rcases hl with hl | hl
  · have hs : localSign (fun w => f (R w)) (1 / 2) = 1 :=
      key.2 ⟨1, one_pos, fun z _ hz hz0 => hl _ ⟨hz, neg_lt_zero.2 hz0⟩⟩
    have hr' : ∀ q ∈ {q ∈ stripSquare | 0 < q.1}, (k (f q)).im < 0 := hr.resolve_left fun h => by
      rcases hne hq₂ (by rw [e₂]; linarith) with h2 | h2
      · linarith [hl q₂ ⟨hq₂, h2⟩]
      · linarith [h q₂ ⟨hq₂, h2⟩]
    intro q hq hq0
    rw [hs, eq_self_iff_true, iff_true]
    rcases lt_or_gt_of_ne hq0 with h | h
    · exact iff_of_true (hl q ⟨hq, h⟩) h
    · exact iff_of_false (hr' q ⟨hq, h⟩).not_gt h.not_gt
  · have hs : localSign (fun w => f (R w)) (1 / 2) ≠ 1 := fun h => by
      obtain ⟨r, hr, h⟩ := key.1 h
      obtain ⟨s, hs0, hs⟩ : ∃ s, 0 < s ∧ s < min r 1 := exists_between (lt_min hr one_pos)
      have hs1 : (-s, 1 / 2) ∈ stripSquare :=
        ⟨⟨by linarith [min_le_right r 1], by linarith⟩, by norm_num, by norm_num⟩
      have h3 := h (⟨1 / 2, s⟩ : ℂ) ?_ hs1 hs0
      · exact (hl (-s, 1 / 2) ⟨hs1, neg_lt_zero.2 hs0⟩).not_gt h3
      · have h4 : (⟨1 / 2, s⟩ : ℂ) - 1 / 2 = (s : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [Metric.mem_ball, dist_eq_norm, h4, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg hs0.le]
        exact hs.trans_le (min_le_left _ _)
    have hr' : ∀ q ∈ {q ∈ stripSquare | 0 < q.1}, 0 < (k (f q)).im := hr.resolve_right fun h => by
      rcases hne hq₁ (by rw [e₁]; linarith) with h2 | h2
      · linarith [hl q₁ ⟨hq₁, h2⟩]
      · linarith [h q₁ ⟨hq₁, h2⟩]
    intro q hq hq0
    rw [iff_false_right hs]
    rcases lt_or_gt_of_ne hq0 with h | h
    · exact iff_of_false (hl q ⟨hq, h⟩).not_gt (not_not.2 h)
    · exact iff_of_true (hr' q ⟨hq, h⟩) h.not_gt

variable {E C : Type*} [TopologicalSpace E]

/-- A side of a set `m` is determined by its part near `m`. -/
theorem subset_of_isOpen_sides [PreconnectedSpace E] {m N s s' u u' : Set E} (hm : m.Nonempty)
    (hmN : m ⊆ N) (hN : IsOpen N) (hs : IsOpen s) (hs' : IsOpen s') (hss : Disjoint s s')
    (hsm : s ∪ s' = mᶜ) (hu : IsOpen u) (hu' : IsOpen u') (huu : Disjoint u u')
    (hum : u ∪ u' = mᶜ) (h : ∀ x ∈ N, x ∈ s → x ∈ u) : s ⊆ u := by
  have hsm' : ∀ {x}, x ∈ s → x ∉ m := fun hx => hsm.subset (Or.inl hx)
  have h1 : (s ∩ u')ᶜ = N ∪ s' ∪ u := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases hxm : x ∈ m
      · exact Or.inl (Or.inl (hmN hxm))
      · rcases hsm.ge hxm with h1 | h1
        · exact Or.inr ((hum.ge hxm).resolve_right fun h2 => hx ⟨h1, h2⟩)
        · exact Or.inl (Or.inr h1)
    · rintro ((hx | hx) | hx) ⟨h1, h2⟩
      exacts [huu.le_bot ⟨h x hx h1, h2⟩, hss.le_bot ⟨h1, hx⟩, huu.le_bot ⟨hx, h2⟩]
  have h2 : IsClopen (s ∩ u') := ⟨⟨h1 ▸ (hN.union hs').union hu⟩, hs.inter hu'⟩
  have h3 : s ∩ u' = ∅ := (isClopen_iff.1 h2).resolve_right fun h3 => by
    obtain ⟨x, hx⟩ := hm
    exact hsm' (h3.ge (mem_univ x)).1 hx
  exact fun x hx => (hum.ge (hsm' hx)).resolve_right fun h4 => (h3 ▸ notMem_empty x) ⟨hx, h4⟩

/-- **The cusps on the left side of a strip**: those between its ends, in the direction given by its
local sign in a drawing of the universal cover in the disc. -/
theorem mem_cusp_iff_of_localSign [PreconnectedSpace E] [CircularOrder C] {cusp : C → Filter E}
    {d : E → ℂ} {θ : C → Real.Angle} (hd : Continuous d) (hdi : Function.Injective d)
    (hlt : ∀ e, ‖d e‖ < 1) (hlim : ∀ c, Tendsto d (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) (hbot : ∀ c, (cusp c).NeBot)
    {ψ : ℝ × ℝ → E} (hψ : ContinuousOn ψ stripSquare) (hinj : InjOn ψ stripSquare) {a b x : C}
    (hab : θ a ≠ θ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (ha : Tendsto (fun t => ψ (0, t)) (𝓝[>] 0) (cusp a))
    (hb : Tendsto (fun t => ψ (0, t)) (𝓝[<] 1) (cusp b)) {s s' : Set E} (hs : IsOpen s)
    (hs' : IsOpen s') (hss : Disjoint s s') (hun : s ∪ s' = (midLine ψ)ᶜ)
    (hl : ∀ q ∈ stripSquare, q.1 < 0 → ψ q ∈ s) (hr : ∀ q ∈ stripSquare, 0 < q.1 → ψ q ∈ s') :
    s ∈ cusp x ↔ (sbtw a x b ↔ localSign (fun w => d (ψ (-w.im, w.re))) (1 / 2) ≠ 1) := by
  have hdψ : ContinuousOn (fun q => d (ψ q)) stripSquare := hd.comp_continuousOn hψ
  have hdψi : InjOn (fun q => d (ψ q)) stripSquare := fun q hq r hr h => hinj hq hr (hdi h)
  obtain ⟨k, hkc, hk0, hkp, hkn, hkq⟩ := exists_sides_of_strip hdψ hdψi (fun q _ => hlt _) hab
    ((hlim a).comp ha) ((hlim b).comp hb)
  have hG : Continuous fun e => (k (d e)).im := continuous_im.comp (hkc.comp hd)
  have hup : IsOpen {e | 0 < (k (d e)).im} := isOpen_lt continuous_const hG
  have hlo : IsOpen {e | (k (d e)).im < 0} := isOpen_lt hG continuous_const
  have hdisj : Disjoint {e | 0 < (k (d e)).im} {e | (k (d e)).im < 0} :=
    disjoint_left.2 fun e (h1 : 0 < (k (d e)).im) (h2 : (k (d e)).im < 0) => lt_asymm h1 h2
  have hmid : ∀ e, (k (d e)).im = 0 ↔ e ∈ midLine ψ := fun e => by
    rw [hk0 _ (hlt e)]
    refine ⟨fun ⟨t, ht, h⟩ => ⟨(0, t), ⟨⟨by norm_num, ht⟩, rfl⟩, hdi h⟩, ?_⟩
    rintro ⟨⟨s, t⟩, ⟨hst, rfl⟩, rfl⟩
    exact ⟨t, hst.2, rfl⟩
  have hcover : {e | 0 < (k (d e)).im} ∪ {e | (k (d e)).im < 0} = (midLine ψ)ᶜ := by
    ext e
    rw [mem_compl_iff, ← hmid]
    exact ⟨fun h => h.elim (fun h => ne_of_gt h) fun h => ne_of_lt h,
      fun h => (lt_or_gt_of_ne h).symm⟩
  -- the strip is open
  have hN : IsOpen (ψ '' stripSquare) := by
    have h1 : IsOpen ((fun q => d (ψ q)) '' stripSquare) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq
        (by rw [Module.finrank_prod, Complex.finrank_real_complex]; simp) isOpen_stripSquare hdψ
        hdψi
    rw [← image_image] at h1
    simpa only [preimage_image_eq _ hdi] using h1.preimage hd
  have hmN : midLine ψ ⊆ ψ '' stripSquare := image_mono fun q hq => hq.1
  have hm : (midLine ψ).Nonempty := ⟨_, (0, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
  -- the side is one of the half-planes
  have key : ∀ A B : Set E, IsOpen A → IsOpen B → Disjoint A B → A ∪ B = (midLine ψ)ᶜ →
      (∀ q ∈ stripSquare, q.1 < 0 → ψ q ∈ A) → (∀ q ∈ stripSquare, 0 < q.1 → ψ q ∈ B) →
      s = A := by
    intro A B hA hB hAB hun' hA' hB'
    have h1 : ∀ {s s' A : Set E} {P Q : ℝ × ℝ → Prop}, Disjoint s s' → s ∪ s' = (midLine ψ)ᶜ →
        (∀ q, P q ∨ Q q ∨ q.1 = 0) → (∀ q ∈ stripSquare, Q q → ψ q ∈ s') →
        (∀ q ∈ stripSquare, P q → ψ q ∈ A) → ∀ e ∈ ψ '' stripSquare, e ∈ s → e ∈ A := by
      rintro s s' A P Q hss hun hPQ hQ hP _ ⟨q, hq, rfl⟩ hqs
      rcases hPQ q with h | h | h
      · exact hP q hq h
      · exact (hss.le_bot ⟨hqs, hQ q hq h⟩).elim
      · exact (hun.subset (Or.inl hqs) ⟨q, ⟨hq, h⟩, rfl⟩).elim
    have h2 : ∀ q : ℝ × ℝ, q.1 < 0 ∨ 0 < q.1 ∨ q.1 = 0 := fun q => by
      rcases lt_trichotomy q.1 0 with h | h | h <;> simp [h]
    exact (subset_of_isOpen_sides hm hmN hN hs hs' hss hun hA hB hAB hun'
      (h1 hss hun h2 hr hA')).antisymm (subset_of_isOpen_sides hm hmN hN hA hB hAB hun' hs hs' hss
        hun (h1 hAB hun' h2 hB' hl))
  have hlim' : Tendsto (fun e => (k (d e)).im) (cusp x) (𝓝 (k (θ x).toCircle).im) :=
    (continuous_im.tendsto _).comp ((hkc.tendsto _).comp (hlim x))
  have hnot : ∀ {A B : Set E}, Disjoint A B → A ∈ cusp x → B ∉ cusp x := fun hAB hA hB =>
    ((hbot x).nonempty_of_mem (inter_mem hA hB)).ne_empty hAB.inter_eq
  have hab' : a ≠ b := fun e => hab (congrArg θ e)
  have hx : (sbtw a x b ∧ {e | (k (d e)).im < 0} ∈ cusp x) ∨
      (¬ sbtw a x b ∧ {e | 0 < (k (d e)).im} ∈ cusp x) := by
    rcases sbtw_or_sbtw (Ne.symm hxa) (fun e => hab (congrArg θ e)) hxb with h | h
    · exact Or.inl ⟨h, hlim'.eventually_lt_const (hkn _ ((hθ _ _ _).1 h.cyclic_right))⟩
    · exact Or.inr ⟨fun h' => h.not_sbtw h'.cyclic_left,
        hlim'.eventually_const_lt (hkp _ ((hθ _ _ _).1 h))⟩
  have hneg : ∀ q ∈ stripSquare, q.1 ≠ 0 → ¬ 0 < (k (d (ψ q))).im → (k (d (ψ q))).im < 0 :=
    fun q hq h0 h => lt_of_le_of_ne (not_lt.1 h) fun h1 => by
      obtain ⟨r, ⟨hr, hr0⟩, e⟩ := (hmid _).1 h1
      exact h0 (hinj hr hq e ▸ hr0)
  by_cases hsign : localSign (fun w => d (ψ (-w.im, w.re))) (1 / 2) = 1
  · rw [key _ _ hup hlo hdisj hcover (fun q hq h0 => (hkq q hq h0.ne).2 (iff_of_true h0 hsign))
      fun q hq h0 => hneg q hq h0.ne' fun h => h0.not_gt (((hkq q hq h0.ne').1 h).2 hsign)]
    rw [iff_false_right (not_not.2 hsign)]
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact iff_of_false (hnot hdisj.symm h') (not_not.2 h)
    · exact iff_of_true h' h
  · rw [key _ _ hlo hup hdisj.symm (by rwa [union_comm]) (fun q hq h0 => hneg q hq h0.ne fun h =>
      hsign (((hkq q hq h0.ne).1 h).1 h0))
      fun q hq h0 => (hkq q hq h0.ne').2 (iff_of_false h0.not_gt hsign)]
    rw [iff_true_right hsign]
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact iff_of_true h' h
    · exact iff_of_false (hnot hdisj h') h

end StatementNotions.OpenModuli
