/-
Returning arcs and their stretches of the edge across a band of heights with one critical point.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Transport

/-!
# Returning arcs across a band of heights

In a band of heights with one critical orbit whose
edges are regular, the ends of a returning arc move along monotone stretches of its edge as the
level moves, so that the segment stays below the level and, the edge heights having a period at
most one half, shorter than that period.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSimpleBand`
* `Manifold3.SeifertIsotopy.Thin.IsBypassed`
* `Manifold3.SeifertIsotopy.Thin.IsRaisedArc`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSimpleBand.exists_rise`
* `Manifold3.SeifertIsotopy.Thin.IsSimpleBand.exists_raised`
* `Manifold3.SeifertIsotopy.Thin.IsSimpleBand.exists_side_top`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A band of heights between two regular levels, regular on the edges, whose critical points in
the strip are the integral translates of one non-degenerate one at most, and whose edge heights
have a period at most one half. -/
structure IsSimpleBand (g : ℝ × ℝ → ℝ) (t₀ t₁ p : ℝ) (z₀ : ℝ × ℝ) : Prop where
  low : IsRegularLevel g t₀
  high : IsRegularLevel g t₁
  lt : t₀ < t₁
  edge : ∀ z : ℝ × ℝ, |z.1| = 1 → g z ∈ Icc t₀ t₁ → fderiv ℝ g z (0, 1) ≠ 0
  period_pos : 0 < p
  period_le : p ≤ 1 / 2
  edge_period : ∀ e θ : ℝ, |e| = 1 → g (e, θ + p) = g (e, θ)
  critical : ∀ z : ℝ × ℝ, |z.1| < 1 → g z ∈ Icc t₀ t₁ → fderiv ℝ g z = 0 →
    ∃ k : ℤ, z = z₀ + (0, (k : ℝ))
  nondegenerate : |z₀.1| < 1 → fderiv ℝ g z₀ = 0 →
    ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) z₀ u v ≠ 0

/-- A low segment `(a, b)` of the edge `e` followed by a high one `(c, d)` along one rising
stretch, an arc at one height which bypasses both from a point `α` to a point `β` of the falling
stretches outside, at most a period `p` apart, and curves through the strip near these points
which bypass both downhill. -/
structure IsBypassed (g : ℝ × ℝ → ℝ) (p e a b c d : ℝ) : Prop where
  gap : b < c
  mono : StrictMonoOn (fun θ => g (e, θ)) (Icc b c)
  bypass : ∃ α β, α < a ∧ d < β ∧ β ≤ α + p ∧
    StrictAntiOn (fun θ => g (e, θ)) (Icc α a) ∧ StrictAntiOn (fun θ => g (e, θ)) (Icc d β) ∧
    g (e, α) = g (e, β) ∧ (∃ Λ, IsBandArc g (g (e, α)) Λ ∧ Λ (-1) = (e, α) ∧ Λ 1 = (e, β)) ∧
    ∀ ρ > 0, ∃ (γ : ℝ → ℝ × ℝ) (u₁ u₂ η : ℝ), |u₁ - α| < ρ ∧ |u₂ - β| < ρ ∧
      u₁ < a ∧ d < u₂ ∧ u₂ < u₁ + 1 ∧ 0 < η ∧ ContDiff ℝ ∞ γ ∧
      (∀ u ∈ Ioo (u₁ - η) (u₂ + η), u ∉ Ioo u₁ u₂ → γ u = (e, u)) ∧
      (∀ u ∈ Ioo u₁ u₂, |(γ u).1| < 1) ∧ (∀ u ∈ Ioo (u₁ - η) (u₂ + η), deriv γ u ≠ 0) ∧
      (∀ u ∈ Ioo u₁ u₂, ∀ r ∈ Ioo u₁ u₂, ∀ k : ℤ, γ u = γ r + (0, (k : ℝ)) → u = r) ∧
      (∀ u ∈ Icc u₁ u₂, |g (γ u) - g (e, α)| < ρ) ∧
      ∀ u ∈ Icc u₁ u₂, deriv (fun r => g (γ r)) u < 0

/-- An arc of the zero level of `G` to which a low arc with segment `(a, b)` has risen: its ends
are where falling and rising stretches of the edge heights reach the height `v`. -/
structure IsRaisedArc (g G : ℝ × ℝ → ℝ) (v p e a b α β : ℝ) : Prop where
  left_lt : α < a
  lt_right : b < β
  anti : StrictAntiOn (fun θ => g (e, θ)) (Icc α a)
  mono : StrictMonoOn (fun θ => g (e, θ)) (Icc b β)
  left : g (e, α) = v
  right : g (e, β) = v
  below : ∀ θ ∈ Ioo α β, g (e, θ) < v
  short : β < α + p
  deriv_left : deriv (fun θ => g (e, θ)) α < 0
  deriv_right : 0 < deriv (fun θ => g (e, θ)) β
  arc : ∃ w, IsBandArc G 0 w ∧ w (-1) = (e, α) ∧ w 1 = (e, β)

variable {g : ℝ × ℝ → ℝ} {t t₀ t₁ p e a b : ℝ} {z₀ : ℝ × ℝ}

/-- The derivative along an edge is the differential on the vertical vector. -/
theorem hasDerivAt_edge (hg : ContDiff ℝ ∞ g) (e θ : ℝ) :
    HasDerivAt (fun r => g (e, r)) (fderiv ℝ g (e, θ) (0, 1)) θ :=
  (hg.differentiable (by simp) (e, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ e).prodMk (hasDerivAt_id θ))

/-- Along a continuous motion on an edge whose heights stay in the band the edge height is
strictly monotone, in the sense it has at the start. -/
theorem IsSimpleBand.strictAntiOn_path (h : IsSimpleBand g t₀ t₁ p z₀) (he : |e| = 1) {α : ℝ → ℝ}
    (hα : Continuous α) (hband : ∀ s ∈ Icc (0 : ℝ) 1, g (e, α s) ∈ Icc t₀ t₁)
    (hd : deriv (fun θ => g (e, θ)) (α 0) < 0) :
    StrictAntiOn (fun θ => g (e, θ)) (uIcc (α 0) (α 1)) ∧
      ∀ θ ∈ uIcc (α 0) (α 1), deriv (fun θ => g (e, θ)) θ < 0 := by
  set f := fun θ => g (e, θ)
  have hne : ∀ θ ∈ uIcc (α 0) (α 1), fderiv ℝ g (e, θ) (0, 1) ≠ 0 := fun θ hθ => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hα.continuousOn hθ
    rw [uIcc_of_le zero_le_one] at hs
    exact h.edge _ he (hband s hs)
  have hneg : ∀ θ ∈ uIcc (α 0) (α 1), fderiv ℝ g (e, θ) (0, 1) < 0 := by
    intro θ hθ
    by_contra hge
    rw [(hasDerivAt_edge h.low.smooth e (α 0)).deriv] at hd
    have hc : Continuous fun θ => fderiv ℝ g (e, θ) (0, 1) :=
      ((h.low.smooth.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (a := α 0) (b := θ) hc.continuousOn
      (mem_uIcc.2 (Or.inl ⟨hd.le, not_lt.1 hge⟩) : (0 : ℝ) ∈ uIcc _ _)
    exact hne r (uIcc_subset_uIcc_left hθ hr) hr0
  refine ⟨strictAntiOn_of_deriv_neg (convex_uIcc _ _) (fun θ _ =>
    (hasDerivAt_edge h.low.smooth e θ).continuousAt.continuousWithinAt) fun θ hθ => ?_,
    fun θ hθ => by rw [(hasDerivAt_edge h.low.smooth e θ).deriv]; exact hneg θ hθ⟩
  rw [(hasDerivAt_edge h.low.smooth e θ).deriv]
  exact hneg θ (interior_subset hθ)

/-- The band of the opposite height. -/
theorem IsSimpleBand.neg (h : IsSimpleBand g t₀ t₁ p z₀) :
    IsSimpleBand (fun z => -g z) (-t₁) (-t₀) p z₀ where
  low := h.high.neg
  high := h.low.neg
  lt := neg_lt_neg h.lt
  edge z hz hgz := by
    rw [fderiv_fun_neg]
    simpa using h.edge z hz ⟨neg_le_neg_iff.1 hgz.2, neg_le_neg_iff.1 hgz.1⟩
  period_pos := h.period_pos
  period_le := h.period_le
  edge_period e θ he := by rw [h.edge_period e θ he]
  critical z hz hgz hd := h.critical z hz ⟨neg_le_neg_iff.1 hgz.2, neg_le_neg_iff.1 hgz.1⟩
    (by rwa [fderiv_fun_neg, neg_eq_zero] at hd)
  nondegenerate hz hd u hu := by
    obtain ⟨v, hv⟩ := h.nondegenerate hz (by rwa [fderiv_fun_neg, neg_eq_zero] at hd) u hu
    refine ⟨v, ?_⟩
    rw [show fderiv ℝ (fun z => -g z) = fun z => -fderiv ℝ g z from funext fun z => fderiv_fun_neg,
      fderiv_fun_neg]
    simpa using hv

/-- The segment of a side arc is on an edge. -/
theorem IsSideArc.abs_edge {w : ℝ → ℝ × ℝ} (h : IsSideArc g t e a b w) : |e| = 1 :=
  (abs_eq zero_le_one).2 h.edge_eq

/-- The ends of a low arc are a fall and a rise of the edge height. -/
theorem IsSideArc.deriv_ends (hg : IsRegularLevel g t) {w : ℝ → ℝ × ℝ} (h : IsSideArc g t e a b w) :
    g (e, a) = t ∧ g (e, b) = t ∧
      deriv (fun θ => g (e, θ)) a < 0 ∧ 0 < deriv (fun θ => g (e, θ)) b := by
  obtain ⟨ha, hb⟩ := h.apply_ends
  have he : |e| = 1 := h.abs_edge
  have hda := hasDerivAt_edge hg.smooth e a
  have hdb := hasDerivAt_edge hg.smooth e b
  rw [hda.deriv, hdb.deriv]
  refine ⟨ha, hb, (hg.edge _ he ha).lt_or_gt.resolve_right fun hpos => ?_,
    (hg.edge _ he hb).lt_or_gt.resolve_left fun hneg => ?_⟩
  · obtain ⟨r, hr, hr1, hr2⟩ := ((hda.tendsto_slope.mono_left (nhdsWithin_mono a
      (fun x (hx : x ∈ Ioi a) => ne_of_gt hx))).eventually (lt_mem_nhds hpos) |>.and
        (Ioo_mem_nhdsGT h.lt)).exists
    rw [slope_def_field, ha, lt_div_iff₀ (sub_pos.2 hr1), zero_mul] at hr
    linarith [h.below r ⟨hr1, hr2⟩]
  · obtain ⟨r, hr, hr1, hr2⟩ := ((hdb.tendsto_slope.mono_left (nhdsWithin_mono b
      (fun x (hx : x ∈ Iio b) => ne_of_lt hx))).eventually (gt_mem_nhds hneg) |>.and
        (Ioo_mem_nhdsLT h.lt)).exists
    rw [slope_def_field, hb, div_lt_iff_of_neg (sub_neg.2 hr2), zero_mul] at hr
    linarith [h.below r ⟨hr1, hr2⟩]

/-- **The ends of a segment below a level rise along the edge** in a family of regular zero levels
whose edge heights are those of the band lowered by a height rising from the level to `v`. -/
theorem IsSimpleBand.exists_rise (h : IsSimpleBand g t₀ t₁ p z₀) {t v : ℝ} (ht : t₀ ≤ t)
    (hv : v ∈ Ioc t t₁) (he : |e| = 1) (hbelowL : ∀ θ ∈ Ioo a b, g (e, θ) < t)
    (hda : deriv (fun θ => g (e, θ)) a < 0) (hdb : 0 < deriv (fun θ => g (e, θ)) b)
    {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel (fun z => F (s, z)) 0)
    (hper : ∀ s z, F (s, z + (0, 1)) = F (s, z))
    (hedge : ∀ s (z : ℝ × ℝ), |z.1| = 1 → F (s, z) = g z - (t + s * (v - t))) {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc (fun z => F (0, z)) 0 w) (hwa : w (-1) = (e, a)) (hwb : w 1 = (e, b)) :
    ∃ α β, IsRaisedArc g (fun z => F (1, z)) v p e a b α β := by
  obtain ⟨α, β, hαc, hβc, hα0, hβ0, harc⟩ := exists_transport hF hper hreg hw
  simp only [hwa, hwb] at hα0 hβ0 harc
  have hga : g (e, a) = t := by
    have := hw.level (-1) (by simp)
    simp only [hwa, hedge 0 (e, a) he] at this
    linarith
  have hgb : g (e, b) = t := by
    have := hw.level 1 (by simp)
    simp only [hwb, hedge 0 (e, b) he] at this
    linarith
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, g (e, α s) = t + s * (v - t) ∧
      g (e, β s) = t + s * (v - t) := by
    intro s hs
    obtain ⟨w', hw', h1, h2⟩ := harc s hs
    constructor
    · have := hw'.level (-1) (by simp)
      simp only [h1, hedge s (e, α s) he] at this
      linarith
    · have := hw'.level 1 (by simp)
      simp only [h2, hedge s (e, β s) he] at this
      linarith
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, t + s * (v - t) ∈ Icc t₀ t₁ := fun s hs =>
    ⟨ht.trans (le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hv.1.le))), by
      nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hv.1.le) hs.2, hv.2]⟩
  obtain ⟨hanti, hdL⟩ := h.strictAntiOn_path he hαc
    (fun s hs => (hval s hs).1 ▸ hin s hs) (by rwa [hα0])
  -- the other end is read backwards
  have hdn : ∀ θ, deriv (fun r => g (e, r)) θ = fderiv ℝ g (e, θ) (0, 1) := fun θ =>
    (hasDerivAt_edge h.low.smooth e θ).deriv
  obtain ⟨hmono, hdR⟩ := h.neg.strictAntiOn_path he hβc
    (fun s hs => by
      rw [(hval s hs).2]
      exact ⟨neg_le_neg (hin s hs).2, neg_le_neg (hin s hs).1⟩) (by
        rw [hβ0, deriv.fun_neg]
        linarith)
  set f := fun θ => g (e, θ)
  have h1 := hval 1 (by simp)
  simp only [one_mul, add_sub_cancel] at h1
  rw [hα0] at hanti hdL
  rw [hβ0] at hmono hdR
  have hmono' : StrictMonoOn f (uIcc b (β 1)) := fun x hx y hy hxy =>
    neg_lt_neg_iff.1 (hmono hx hy hxy)
  have hαa : α 1 < a := by
    rcases lt_trichotomy (α 1) a with hlt | heq | hgt
    · exact hlt
    · exact absurd (heq ▸ h1.1) (by rw [hga]; exact hv.1.ne)
    · have := hanti left_mem_uIcc right_mem_uIcc hgt
      simp only [f, h1.1, hga] at this
      linarith [hv.1]
  have hbβ : b < β 1 := by
    rcases lt_trichotomy b (β 1) with hlt | heq | hgt
    · exact hlt
    · exact absurd (heq ▸ hgb) (by rw [h1.2]; exact hv.1.ne')
    · have := hmono' right_mem_uIcc left_mem_uIcc hgt
      simp only [f, h1.2, hgb] at this
      linarith [hv.1]
  rw [uIcc_of_ge hαa.le] at hanti hdL
  rw [uIcc_of_le hbβ.le] at hmono' hdR
  have hbelow : ∀ θ ∈ Ioo (α 1) (β 1), f θ < v := by
    intro θ hθ
    rcases le_or_gt θ a with h2 | h2
    · exact (hanti (left_mem_Icc.2 hαa.le) ⟨hθ.1.le, h2⟩ hθ.1).trans_eq h1.1
    rcases lt_or_ge θ b with h3 | h3
    · exact (hbelowL θ ⟨h2, h3⟩).trans hv.1
    · exact (hmono' ⟨h3, hθ.2.le⟩ (right_mem_Icc.2 hbβ.le) hθ.2).trans_eq h1.2
  have hdα : deriv f (α 1) < 0 := hdL _ (left_mem_Icc.2 hαa.le)
  have hdβ : 0 < deriv f (β 1) := by
    have := hdR _ (right_mem_Icc.2 hbβ.le)
    rw [deriv.fun_neg] at this
    linarith
  have hper : f (α 1 + p) = v := (h.edge_period e (α 1) he).trans h1.1
  have hshort : β 1 < α 1 + p := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun heq => ?_
    · exact (hbelow _ ⟨lt_add_of_pos_right _ h.period_pos, hlt⟩).ne hper
    · have : deriv f (α 1 + p) = deriv f (α 1) := by
        rw [← deriv_comp_add_const, show (fun r => f (r + p)) = f from
          funext fun r => h.edge_period e r he]
      rw [← heq] at this
      linarith
  obtain ⟨w', hw', hw1, hw2⟩ := harc 1 (by simp)
  exact ⟨α 1, β 1, ⟨hαa, hbβ, hanti, hmono', h1.1, h1.2, hbelow, hshort, hdα, hdβ, w', hw', hw1,
    hw2⟩⟩

/-- **The ends of a low arc rise along the edge** in a family of regular zero levels which starts
at the bottom of the band. -/
theorem IsSimpleBand.exists_raised (h : IsSimpleBand g t₀ t₁ p z₀) {w : ℝ → ℝ × ℝ}
    (hL : IsSideArc g t₀ e a b w)
    {v : ℝ} (hv : v ∈ Ioc t₀ t₁) {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel (fun z => F (s, z)) 0)
    (hper : ∀ s z, F (s, z + (0, 1)) = F (s, z))
    (hbot : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → F (0, z) = g z - t₀)
    (hedge : ∀ s (z : ℝ × ℝ), |z.1| = 1 → F (s, z) = g z - (t₀ + s * (v - t₀))) :
    ∃ α β, IsRaisedArc g (fun z => F (1, z)) v p e a b α β := by
  obtain ⟨hw, hwa, hwb⟩ : IsBandArc g t₀ w ∧ w (-1) = (e, a) ∧ w 1 = (e, b) :=
    ⟨hL.arc, hL.left, hL.right⟩
  obtain ⟨-, -, hda, hdb⟩ := hL.deriv_ends h.low
  exact h.exists_rise le_rfl hv hL.abs_edge hL.below hda hdb hF hreg hper hedge
    (hw.congr (g' := fun z => F (0, z)) (t' := 0) fun y hy => by
      simp [hbot _ (hw.abs_fst_le hy), hw.level y hy]) hwa hwb

/-- A raised arc whose level is one of the height is a side arc, shorter than the period. -/
theorem IsRaisedArc.isSideArc {G : ℝ × ℝ → ℝ} {v α β : ℝ} (hG : IsRaisedArc g G v p e a b α β)
    (hab : a < b) {w : ℝ → ℝ × ℝ} (hw : IsBandArc g v w) (hwa : w (-1) = (e, α))
    (hwb : w 1 = (e, β)) : IsSideArc g v e α β w ∧ β < α + p :=
  ⟨⟨hw, hwa, hwb, hG.left_lt.trans (hab.trans hG.lt_right), hG.below⟩, hG.short⟩

/-- Without a critical point in the band a low arc rises to the top. -/
theorem IsSimpleBand.exists_side_top (h : IsSimpleBand g t₀ t₁ p z₀) {w : ℝ → ℝ × ℝ}
    (hL : IsSideArc g t₀ e a b w)
    (hfree : ∀ z : ℝ × ℝ, |z.1| < 1 → g z ∈ Icc t₀ t₁ → fderiv ℝ g z ≠ 0) :
    ∃ A B u, IsSideArc g t₁ e A B u ∧ B < A + p ∧ A < a ∧ b < B := by
  set F : ℝ × (ℝ × ℝ) → ℝ := fun q => g q.2 - (t₀ + q.1 * (t₁ - t₀))
  have hg := h.low.smooth
  have hd : ∀ s z, fderiv ℝ (fun z => F (s, z)) z = fderiv ℝ g z := fun s z => by
    simp only [F]
    exact fderiv_sub_const _
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, F (s, z) = 0 → g z ∈ Icc t₀ t₁ := fun s hs z hz => by
    simp only [F, sub_eq_zero] at hz
    rw [hz]
    constructor <;> nlinarith [hs.1, hs.2, h.lt]
  obtain ⟨α, β, hr⟩ := h.exists_raised hL ⟨h.lt, le_rfl⟩ (F := F)
    ((hg.comp contDiff_snd).sub (contDiff_const.add (contDiff_fst.mul contDiff_const)))
    (fun s hs => {
      smooth := hg.sub (contDiff_const (c := t₀ + s * (t₁ - t₀)))
      period := fun z => by simp only [F, h.low.period]
      regular := fun z hz hz' => by
        rw [hd]
        rcases hz.eq_or_lt with he | he
        · intro h0
          exact h.edge z he (hmem s hs z hz') (by simp [h0])
        · exact hfree z he (hmem s hs z hz')
      edge := fun z hz hz' => by
        rw [hd]
        exact h.edge z hz (hmem s hs z hz') })
    (fun s z => by simp only [F, h.low.period]) (fun z _ => by simp [F]) fun s z _ => rfl
  obtain ⟨w, hw, hwa, hwb⟩ := hr.arc
  obtain ⟨hside, hshort⟩ := hr.isSideArc hL.lt
    (hw.congr (g' := g) (t' := t₁) fun y hy => by
      have := hw.level y hy
      simp only [F] at this
      linarith) hwa hwb
  exact ⟨α, β, _, hside, hshort, hr.left_lt, hr.lt_right⟩

end Manifold3.SeifertIsotopy.Thin
