/-
Positions and heights along the chain of a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideData

/-!
# The profile of a slide

The stretch slid along a chain has a height which falls to one minimum in the cap and rises, and a
position which is in the middle there. While it is still on the edge beside the cap it runs along
one increasing parameter of the knot, which is that of the height at both corners.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSlideProfile`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_increasing_join`
* `Manifold3.SeifertIsotopy.Thin.exists_slideProfile`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- **Two increasing functions are joined increasingly.** -/
theorem exists_increasing_join {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hf' : ∀ u ∈ Icc a b, 0 < deriv f u) (hg' : ∀ u ∈ Icc c d, 0 < deriv g u) (hlt : f b < g c) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ u ≤ a, v u = f u) ∧ (∀ u, d ≤ u → v u = g u) ∧
      ∀ u ∈ Icc a d, 0 < deriv v u := by
  set e := (g c - f b) / 3
  have he : 0 < e := by simp only [e]; linarith
  set K := (g c - f b - 2 * e) / (d - a)
  have hK : 0 < K := div_pos (by simp only [e]; linarith) (by linarith)
  set P : ℝ → ℝ := fun u => f b + e + K * (u - a)
  have hKd : K * (d - a) = g c - f b - 2 * e := div_mul_cancel₀ _ (by linarith)
  set χ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((b - u) / (b - a))
  set χ₂ : ℝ → ℝ := fun u => Real.smoothTransition ((u - c) / (d - c))
  have hs₁ : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hs₂ : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hPs : ContDiff ℝ ∞ P :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hz₁ : ∀ u, b ≤ u → χ₁ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hz₂ : ∀ u, u ≤ c → χ₂ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have ho₁ : ∀ u, u ≤ a → χ₁ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have ho₂ : ∀ u, d ≤ u → χ₂ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  set v : ℝ → ℝ := fun u => P u + (χ₁ u * (f u - P u) + χ₂ u * (g u - P u))
  refine ⟨v, hPs.add ((hs₁.mul (hf.sub hPs)).add (hs₂.mul (hg.sub hPs))), fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · simp [v, ho₁ u hu, hz₂ u (by linarith)]
  · simp [v, ho₂ u hu, hz₁ u (by linarith)]
  have hdP : HasDerivAt P K u :=
    ((((hasDerivAt_id' u).sub_const a).const_mul K).const_add (f b + e)).congr_deriv (mul_one K)
  have hd₁ := (hs₁.differentiable (by simp) u).hasDerivAt
  have hd₂ := (hs₂.differentiable (by simp) u).hasDerivAt
  have hdf := (hf.differentiable (by simp) u).hasDerivAt
  have hdg := (hg.differentiable (by simp) u).hasDerivAt
  have hd : deriv v u = (1 - χ₁ u - χ₂ u) * K + χ₁ u * deriv f u + χ₂ u * deriv g u +
      deriv χ₁ u * (f u - P u) + deriv χ₂ u * (g u - P u) := by
    rw [show deriv v u = _ from (hdP.add ((hd₁.mul (hdf.sub hdP)).add (hd₂.mul (hdg.sub hdP)))).deriv]
    simp only [Pi.sub_apply]
    ring
  have hmono₁ : deriv χ₁ u ≤ 0 := Antitone.deriv_nonpos fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hmono₂ : 0 ≤ deriv χ₂ u := Monotone.deriv_nonneg fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hχ₁ : χ₁ u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₂ : χ₂ u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [hd]
  have h₁ : 0 ≤ χ₁ u * deriv f u ∧ 0 ≤ deriv χ₁ u * (f u - P u) ∧
      (0 < χ₁ u → 0 < χ₁ u * deriv f u) := by
    rcases le_or_gt b u with h | h
    · rw [hz₁ u h]
      have h0 : deriv χ₁ u = 0 := IsLocalMin.deriv_eq_zero
        (Eventually.of_forall fun r => by rw [hz₁ u h]; exact Real.smoothTransition.nonneg _)
      simp [h0]
    · have hfu := hf' u ⟨hu.1, h.le⟩
      refine ⟨mul_nonneg hχ₁.1 hfu.le, mul_nonneg_of_nonpos_of_nonpos hmono₁ (sub_nonpos.2 ?_),
        fun h' => mul_pos h' hfu⟩
      have := (strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuous.continuousOn
        fun r hr => hf' r (interior_subset hr)).monotoneOn ⟨hu.1, h.le⟩ (right_mem_Icc.2 hab.le) h.le
      simp only [P]
      linarith [mul_nonneg hK.le (sub_nonneg.2 hu.1)]
  have h₂ : 0 ≤ χ₂ u * deriv g u ∧ 0 ≤ deriv χ₂ u * (g u - P u) ∧
      (0 < χ₂ u → 0 < χ₂ u * deriv g u) := by
    rcases le_or_gt u c with h | h
    · rw [hz₂ u h]
      have h0 : deriv χ₂ u = 0 := IsLocalMin.deriv_eq_zero
        (Eventually.of_forall fun r => by rw [hz₂ u h]; exact Real.smoothTransition.nonneg _)
      simp [h0]
    · have hgu := hg' u ⟨h.le, hu.2⟩
      refine ⟨mul_nonneg hχ₂.1 hgu.le, mul_nonneg hmono₂ (sub_nonneg.2 ?_),
        fun h' => mul_pos h' hgu⟩
      have := (strictMonoOn_of_deriv_pos (convex_Icc c d) hg.continuous.continuousOn
        fun r hr => hg' r (interior_subset hr)).monotoneOn (left_mem_Icc.2 hcd.le) ⟨h.le, hu.2⟩ h.le
      simp only [P]
      linarith [mul_le_mul_of_nonneg_left (show u - a ≤ d - a by linarith [hu.2]) hK.le]
  have hsum : χ₁ u + χ₂ u ≤ 1 := by
    rcases le_or_gt b u with h | h
    · linarith [hz₁ u h, hχ₂.2]
    · linarith [hz₂ u (h.le.trans hbc), hχ₁.2]
  rcases hsum.eq_or_lt with hs | hs
  · rcases hχ₁.1.eq_or_lt with h0 | h0
    · nlinarith [h₁.1, h₁.2.1, h₂.2.1, h₂.2.2 (by linarith)]
    · nlinarith [h₁.2.2 h0, h₁.2.1, h₂.1, h₂.2.1]
  · nlinarith [mul_pos (show 0 < 1 - χ₁ u - χ₂ u by linarith) hK, h₁.1, h₁.2.1, h₂.1, h₂.2.1]

/-- Round the segment `[A, B]` a slide has the height `τ` over the level, equal to `f` outside
`(p, q)`, with a minimum at `m`, a position `y` with `y m = 0` and thresholds `u₁ < u₂ < m < u₃ <
u₄` at the rests of the chain, and a parameter `v` of the knot which rises and is that of the height
at the two rests. -/
structure IsSlideProfile (f κA κB : ℝ → ℝ) (A B ρ ε : ℝ) (y τ v : ℝ → ℝ)
    (p q η m u₁ u₂ u₃ u₄ : ℝ) : Prop where
  y_smooth : ContDiff ℝ ∞ y
  τ_smooth : ContDiff ℝ ∞ τ
  v_smooth : ContDiff ℝ ∞ v
  start_mem : p ∈ Ioo (A - ρ) A
  finish_mem : q ∈ Ioo B (B + ρ)
  pos : 0 < η
  η_le : η ≤ ρ
  order : p < u₁ ∧ u₁ < u₂ ∧ u₂ < m ∧ m < u₃ ∧ u₃ < u₄ ∧ u₄ < q
  y_left : ∀ u ≤ p, y u = -1
  y_right : ∀ u, q ≤ u → y u = 1
  y_mono : StrictMonoOn y (Icc p q)
  y_deriv : ∀ u ∈ Ioo p q, 0 < deriv y u
  y_values : y u₁ = -1 / 2 ∧ y u₂ = -1 / 4 ∧ y m = 0 ∧ y u₃ = 1 / 4 ∧ y u₄ = 1 / 2
  bound : ∀ u ∈ Icc p q, τ u ≤ ρ
  small : ∀ u ∈ Ioo (p - η) (q + η), τ u ∈ Ioo 0 ε
  outer : ∀ u, u ∉ Ioo p q → τ u = f u
  falls : ∀ u ∈ Ico p m, deriv τ u < 0
  rises : ∀ u ∈ Ioc m q, 0 < deriv τ u
  v_left : ∀ u ∈ Icc u₁ u₂, v u = κA (τ u)
  v_right : ∀ u ∈ Icc u₃ u₄, v u = κB (τ u)
  v_deriv : ∀ u ∈ Icc u₁ u₄, 0 < deriv v u

/-- The position which is zero at `m`. -/
theorem exists_centredStep {p q m : ℝ} (hm : m ∈ Ioo p q) :
    ∃ y : ℝ → ℝ, ContDiff ℝ ∞ y ∧ (∀ u ≤ p, y u = -1) ∧ (∀ u, q ≤ u → y u = 1) ∧
      StrictMonoOn y (Icc p q) ∧ (∀ u ∈ Ioo p q, 0 < deriv y u) ∧ y m = 0 := by
  have hpq : p < q := hm.1.trans hm.2
  set r₁ := edgeStep p q m
  have hr₁ : r₁ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨edgeStep_of_le hpq le_rfl ▸
      strictMonoOn_edgeStep p q (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self hm) hm.1,
      (edgeStep_of_ge hpq le_rfl : edgeStep p q q = 1) ▸
      strictMonoOn_edgeStep p q (Ioo_subset_Icc_self hm) (right_mem_Icc.2 hpq.le) hm.2⟩
  have hden : ∀ u, 0 < 1 - r₁ * edgeStep p q u := fun u => by
    obtain ⟨h1, h2⟩ := edgeStep_mem p q u
    nlinarith [mul_nonneg (sub_nonneg.2 hr₁.1.le) (sub_nonneg.2 h2), hr₁.1, hr₁.2]
  set y : ℝ → ℝ := fun u => (edgeStep p q u - r₁) / (1 - r₁ * edgeStep p q u)
  have hys : ContDiff ℝ ∞ y := ((contDiff_edgeStep p q).sub contDiff_const).div
    (contDiff_const.sub (contDiff_const.mul (contDiff_edgeStep p q))) fun u => (hden u).ne'
  have hd : ∀ u ∈ Ioo p q, 0 < deriv y u := fun u hu => by
    have he := ((contDiff_edgeStep p q).differentiable (by simp) u).hasDerivAt
    rw [show deriv y u = _ from ((he.sub_const r₁).div ((he.const_mul r₁).const_sub 1)
      (hden u).ne').deriv]
    refine div_pos ?_ (pow_pos (hden u) 2)
    nlinarith [deriv_edgeStep_pos hu, mul_pos (sub_pos.2 hr₁.1) (sub_pos.2 hr₁.2)]
  refine ⟨y, hys, fun u hu => ?_, fun u hu => ?_, strictMonoOn_of_deriv_pos (convex_Icc p q)
    hys.continuous.continuousOn fun u hu => hd u (by rwa [interior_Icc] at hu), hd, by simp [y, r₁]⟩
  · have := hden u
    simp only [y, edgeStep_of_le hpq hu] at this ⊢
    rw [div_eq_iff this.ne']
    ring
  · have := hden u
    simp only [y, edgeStep_of_ge hpq hu] at this ⊢
    rw [div_eq_iff this.ne']
    ring

/-- **Slide profiles exist.** Past both ends of the segment, as near as wanted, `f` is positive,
small and monotone. -/
theorem exists_slideProfile {f κA κB : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hκA : ContDiff ℝ ∞ κA)
    (hκB : ContDiff ℝ ∞ κB) {A B ρ₀ ε : ℝ} (hρ₀ : 0 < ρ₀) (hAB : A < B) (hfA : f A = 0)
    (hfB : f B = 0) (hdown : ∀ u ∈ Icc (A - ρ₀) A, deriv f u < 0)
    (hup : ∀ u ∈ Icc B (B + ρ₀), 0 < deriv f u)
    (hsmall : ∀ u ∈ Icc (A - ρ₀) A ∪ Icc B (B + ρ₀), f u < ε)
    (hA' : ∀ s ∈ Ioo 0 ε, deriv κA s < 0) (hB' : ∀ s ∈ Ioo 0 ε, 0 < deriv κB s)
    (hlt : ∀ s ∈ Ioo 0 ε, ∀ r ∈ Ioo 0 ε, κA s < κB r) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ ρ₀) :
    ∃ (y τ v : ℝ → ℝ) (p q η m u₁ u₂ u₃ u₄ : ℝ),
      IsSlideProfile f κA κB A B ρ ε y τ v p q η m u₁ u₂ u₃ u₄ := by
  have hl : StrictAntiOn f (Icc (A - ρ₀) A) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hf.continuous.continuousOn fun u hu => hdown u (interior_subset hu)
  have hr : StrictMonoOn f (Icc B (B + ρ₀)) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hf.continuous.continuousOn fun u hu => hup u (interior_subset hu)
  have hfl : ∀ u ∈ Ico (A - ρ₀) A, 0 < f u := fun u hu =>
    hfA ▸ hl (Ico_subset_Icc_self hu) (right_mem_Icc.2 (by linarith)) hu.2
  have hfr : ∀ u ∈ Ioc B (B + ρ₀), 0 < f u := fun u hu =>
    hfB ▸ hr (left_mem_Icc.2 (by linarith)) (Ioc_subset_Icc_self hu) hu.1
  -- departures as near as the height allows
  have hnear : ∀ᶠ d in 𝓝 (0 : ℝ), f (A - d) < ρ ∧ f (B + d) < ρ := by
    have c1 : Continuous fun d => f (A - d) := hf.continuous.comp (continuous_const.sub continuous_id)
    have c2 : Continuous fun d => f (B + d) := hf.continuous.comp (continuous_const.add continuous_id)
    exact (c1.continuousAt.eventually (gt_mem_nhds (by simpa [hfA] using hρ))).and
      (c2.continuousAt.eventually (gt_mem_nhds (by simpa [hfB] using hρ)))
  obtain ⟨d, ⟨hdA, hdB⟩, hd, hdρ⟩ :=
    ((hnear.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioo_mem_nhdsGT hρ)).exists
  set p := A - d
  set q := B + d
  obtain ⟨τ, m, hτ, hm, hout, hneg, hpos, hτb⟩ := exists_valley hf (u₁ := p) (p := A - d / 2)
    (q := B + d / 2) (u₂ := q) (by simp only [p]; linarith) (by linarith)
    (by simp only [q]; linarith)
    (fun u hu => hdown u ⟨by simp only [p] at hu; linarith [hu.1], by linarith [hu.2]⟩)
    (fun u hu => hup u ⟨by linarith [hu.1], by simp only [q] at hu; linarith [hu.2]⟩)
    (hfl _ ⟨by linarith, by linarith⟩) (hfr _ ⟨by linarith, by linarith⟩)
  obtain ⟨y, hy, hyl, hyr, hym, hyd, hy0⟩ := exists_centredStep hm
  have hyp : y p = -1 := hyl p le_rfl
  have hyq : y q = 1 := hyr q le_rfl
  have hm' : m ∈ Icc p q := Ioo_subset_Icc_self hm
  obtain ⟨u₁, hu₁, hy₁⟩ := intermediate_value_Ioo hm.1.le hy.continuous.continuousOn
    (show (-1 / 2 : ℝ) ∈ Ioo (y p) (y m) by rw [hyp, hy0]; norm_num)
  obtain ⟨u₂, hu₂, hy₂⟩ := intermediate_value_Ioo hu₁.2.le hy.continuous.continuousOn
    (show (-1 / 4 : ℝ) ∈ Ioo (y u₁) (y m) by rw [hy₁, hy0]; norm_num)
  obtain ⟨u₄, hu₄, hy₄⟩ := intermediate_value_Ioo hm.2.le hy.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Ioo (y m) (y q) by rw [hyq, hy0]; norm_num)
  obtain ⟨u₃, hu₃, hy₃⟩ := intermediate_value_Ioo hu₄.1.le hy.continuous.continuousOn
    (show (1 / 4 : ℝ) ∈ Ioo (y m) (y u₄) by rw [hy₄, hy0]; norm_num)
  have hpq : ∀ u ∈ Icc p q, τ u ∈ Ioo 0 ε := fun u hu => by
    refine ⟨(hτb u hu).1, (hτb u hu).2.trans_lt (max_lt ?_ ?_)⟩
    · exact hsmall _ (Or.inl ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩)
    · exact hsmall _ (Or.inr ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩)
  set η := min ρ (ρ₀ - d)
  have hη : 0 < η := lt_min hρ (by linarith)
  have hsm : ∀ u ∈ Ioo (p - η) (q + η), τ u ∈ Ioo 0 ε := fun u hu => by
    rcases lt_or_ge u p with h1 | h1
    · have hu' : u ∈ Ico (A - ρ₀) A := ⟨by
        simp only [p] at hu; linarith [hu.1, min_le_right ρ (ρ₀ - d)], by simp only [p] at h1; linarith⟩
      rw [hout u (Or.inl h1.le)]
      exact ⟨hfl u hu', hsmall u (Or.inl (Ico_subset_Icc_self hu'))⟩
    rcases lt_or_ge q u with h2 | h2
    · have hu' : u ∈ Ioc B (B + ρ₀) := ⟨by simp only [q] at h2; linarith, by
        simp only [q] at hu; linarith [hu.2, min_le_right ρ (ρ₀ - d)]⟩
      rw [hout u (Or.inr h2.le)]
      exact ⟨hfr u hu', hsmall u (Or.inr (Ioc_subset_Icc_self hu'))⟩
    · exact hpq u ⟨h1, h2⟩
  -- the parameter of the knot
  set a₁ := u₂ + (m - u₂) / 3
  set b₁ := u₂ + (m - u₂) / 2
  set c₁ := m + (u₃ - m) / 2
  set d₁ := m + 2 * (u₃ - m) / 3
  have hdl : ∀ u ∈ Ico p m, 0 < deriv (κA ∘ τ) u := fun u hu => by
    rw [deriv_comp u (hκA.differentiable (by simp) _) (hτ.differentiable (by simp) u)]
    exact mul_pos_of_neg_of_neg (hA' _ (hpq u ⟨hu.1, hu.2.le.trans hm.2.le⟩)) (hneg u hu)
  have hdr : ∀ u ∈ Ioc m q, 0 < deriv (κB ∘ τ) u := fun u hu => by
    rw [deriv_comp u (hκB.differentiable (by simp) _) (hτ.differentiable (by simp) u)]
    exact mul_pos (hB' _ (hpq u ⟨hm.1.le.trans hu.1.le, hu.2⟩)) (hpos u hu)
  have ha₁ : u₂ < a₁ ∧ a₁ < b₁ ∧ b₁ < m := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a₁, b₁] <;> linarith [hu₂.2]
  have hd₁ : m < c₁ ∧ c₁ < d₁ ∧ d₁ < u₃ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [c₁, d₁] <;> linarith [hu₃.1]
  obtain ⟨v, hv, hvl, hvr, hvd⟩ := exists_increasing_join (hκA.comp hτ) (hκB.comp hτ)
    (a := a₁) (b := b₁) (c := c₁) (d := d₁) ha₁.2.1 (by linarith) hd₁.2.1
    (fun u hu => hdl u ⟨by linarith [hu.1, hu₁.1, hu₂.1], by linarith [hu.2]⟩)
    (fun u hu => hdr u ⟨by linarith [hu.1], by linarith [hu.2, hu₃.2, hu₄.2]⟩)
    (hlt _ (hpq b₁ ⟨by linarith [hu₁.1, hu₂.1], by linarith [hm.2]⟩) _
      (hpq c₁ ⟨by linarith [hm.1], by linarith [hu₃.2, hu₄.2]⟩))
  refine ⟨y, τ, v, p, q, η, m, u₁, u₂, u₃, u₄, ⟨hy, hτ, hv, ⟨by simp only [p]; linarith,
    by simp only [p]; linarith⟩, ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩, hη,
    min_le_left _ _, ⟨hu₁.1, hu₂.1, hu₂.2, hu₃.1, hu₃.2, hu₄.2⟩, hyl, hyr, hym, hyd,
    ⟨hy₁, hy₂, hy0, hy₃, hy₄⟩, fun u hu => (hτb u hu).2.trans (max_le hdA.le hdB.le), hsm,
    fun u hu => hout u (by
      by_cases h1 : u ≤ p
      · exact Or.inl h1
      · exact Or.inr (not_lt.1 fun h2 => hu ⟨not_le.1 h1, h2⟩)), hneg, hpos,
    fun u hu => hvl u (by linarith [hu.2]), fun u hu => hvr u (by linarith [hu.1]),
    fun u hu => ?_⟩⟩
  rcases lt_or_ge u a₁ with h1 | h1
  · have hev : v =ᶠ[𝓝 u] κA ∘ τ := eventually_of_mem (gt_mem_nhds h1) fun r hr =>
      hvl r (le_of_lt hr)
    rw [hev.deriv_eq]
    exact hdl u ⟨hu₁.1.le.trans hu.1, h1.trans (by linarith)⟩
  rcases lt_or_ge d₁ u with h2 | h2
  · have hev : v =ᶠ[𝓝 u] κB ∘ τ := eventually_of_mem (lt_mem_nhds h2) fun r hr =>
      hvr r (le_of_lt hr)
    rw [hev.deriv_eq]
    exact hdr u ⟨by linarith, hu.2.trans hu₄.2.le⟩
  · exact hvd u ⟨h1, h2⟩

end Manifold3.SeifertIsotopy.Thin
