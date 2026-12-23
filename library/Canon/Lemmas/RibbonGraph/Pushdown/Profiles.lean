/-
Real functions used when a coupon is pushed down: jogs and their inverses.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Profiles

* `RibbonGraphB.Pushdown.exists_jog`: a short jog of a leg towards the middle column of a band,
  followed by the squeeze of the band, has a height that decreases where it is in a given
  window.
* `RibbonGraphB.Pushdown.exists_window_inverse`: a function that decreases where it is in a
  window takes each value of the window once, at a point that depends smoothly on the value.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.Pushdown

/-- The plateau grows strictly on its rising end. -/
theorem deriv_plateau_pos {r a b t : ℝ} (hr : 0 < r) (hab : a ≤ b) (h1 : a - r < t) (h2 : t < a) :
    0 < deriv (plateau r a b) t := by
  have he : plateau r a b =ᶠ[𝓝 t] fun u => Real.smoothTransition ((u - (a - r)) / r) := by
    filter_upwards [Iio_mem_nhds h2] with u hu
    rw [plateau, Real.smoothTransition.one_of_one_le (x := (b + r - u) / r), mul_one]
    rw [le_div_iff₀ hr]
    linarith [mem_Iio.1 hu]
  have hd : HasDerivAt (fun u => Real.smoothTransition ((u - (a - r)) / r))
      (deriv Real.smoothTransition ((t - (a - r)) / r) * (1 / r)) t :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const _).div_const r)
  rw [(hd.congr_of_eventuallyEq he).deriv]
  refine mul_pos (deriv_smoothTransition_pos ⟨div_pos (by linarith) hr, ?_⟩) (by positivity)
  rw [div_lt_one hr]
  linarith

/-- The second coordinate of the jog at the parameter `u`. -/
def jogY (p x s u : ℝ) : ℝ :=
  p + (1 - s * Real.smoothTransition u) * (x - p)

/-- The height of the jog, squeezed with the weight `s'` times the plateau towards `low`; the jog
runs through the heights from `z₀ - ε` to `z₀`. -/
def jogHeight (p w r x s s' low z₀ ε u : ℝ) : ℝ :=
  low + (1 - s' * plateau r (p - w) (p + w) (jogY p x s u)) * (z₀ - ε + ε * u - low)

/-- The height of the jog is smooth in the two parameters. -/
theorem contDiff_jogHeight (p w r x s s' low z₀ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => jogHeight p w r x s s' low z₀ q.1 q.2 := by
  have hY : ContDiff ℝ ∞ fun q : ℝ × ℝ => jogY p x s q.2 :=
    contDiff_const.add ((contDiff_const.sub (contDiff_const.mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_snd))).mul contDiff_const)
  exact contDiff_const.add ((contDiff_const.sub (contDiff_const.mul
    ((contDiff_plateau r _ _).comp hY))).mul
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_snd)).sub contDiff_const))

/-- The derivative of the height of the jog. -/
theorem hasDerivAt_jogHeight (p w r x s s' low z₀ ε u : ℝ) :
    HasDerivAt (jogHeight p w r x s s' low z₀ ε)
      ((1 - s' * plateau r (p - w) (p + w) (jogY p x s u)) * ε -
        s' * (deriv (plateau r (p - w) (p + w)) (jogY p x s u) *
          (s * deriv Real.smoothTransition u * (p - x))) * (z₀ - ε + ε * u - low)) u := by
  have hY : HasDerivAt (jogY p x s) (-(s * deriv Real.smoothTransition u) * (x - p)) u :=
    (((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) u).hasDerivAt.const_mul
      s).const_sub 1).mul_const (x - p)).const_add p
  have hφ : HasDerivAt (fun v => 1 - s' * plateau r (p - w) (p + w) (jogY p x s v))
      (-(s' * (deriv (plateau r (p - w) (p + w)) (jogY p x s u) *
        (-(s * deriv Real.smoothTransition u) * (x - p))))) u :=
    ((((contDiff_plateau r (p - w) (p + w)).differentiable (by simp) _).hasDerivAt.comp u
      hY).const_mul s').const_sub 1
  have hz : HasDerivAt (fun v => z₀ - ε + ε * v - low) ε u := by
    simpa using (((hasDerivAt_id u).const_mul ε).const_add (z₀ - ε)).sub_const low
  refine ((hφ.mul hz).const_add low).congr_deriv ?_
  ring

/-- **Jogs descend.** A leg at `x`, left of the band of half width `w` around the column `p`,
jogs by the fraction `s` towards the column within the heights `[z₀ - ε, z₀]`, into the band;
then the band is squeezed towards `low` by the fraction `s'`. For small `ε` the height falls
wherever it is between `l₁` and `l₂`, starts above and ends below them. -/
theorem exists_jog {p w r x s s' low z₀ l₁ l₂ : ℝ} (hr : 0 < r) (hw : 0 ≤ w)
    (hx : x ≤ p - w - r) (hs : s ∈ Ioc (0 : ℝ) 1) (hin : (1 - s) * (p - x) ≤ w)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (hlow : low < z₀) (hl₁ : low + (1 - s') * (z₀ - low) < l₁)
    (hl₂ : l₂ < z₀) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      l₂ < jogHeight p w r x s s' low z₀ ε 0 ∧ jogHeight p w r x s s' low z₀ ε 1 < l₁ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, jogHeight p w r x s s' low z₀ ε u ∈ Icc l₁ l₂ →
        deriv (jogHeight p w r x s s' low z₀ ε) u < 0 := by
  set φ := plateau r (p - w) (p + w) with hφ
  set F : ℝ × ℝ → ℝ := fun q => (1 - s' * φ (jogY p x s q.2)) * q.1 -
    s' * (deriv φ (jogY p x s q.2) * (s * deriv Real.smoothTransition q.2 * (p - x))) *
      (z₀ - q.1 + q.1 * q.2 - low) with hF
  have hY : Continuous fun q : ℝ × ℝ => jogY p x s q.2 := by
    have := Real.smoothTransition.continuous
    unfold jogY
    fun_prop
  have hFc : Continuous F := by
    have h1 : Continuous (deriv φ) := (contDiff_plateau r _ _).continuous_deriv (by simp)
    have h2 : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
    have h3 : Continuous φ := (contDiff_plateau r _ _).continuous
    rw [hF]
    exact ((continuous_const.sub (continuous_const.mul (h3.comp hY))).mul continuous_fst).sub
      ((continuous_const.mul ((h1.comp hY).mul
        ((continuous_const.mul (h2.comp continuous_snd)).mul continuous_const))).mul
          (((continuous_const.sub continuous_fst).add
            (continuous_fst.mul continuous_snd)).sub continuous_const))
  -- without a room the height falls inside the window
  have hzero : ∀ u ∈ Icc (0 : ℝ) 1, jogHeight p w r x s s' low z₀ 0 u ∈ Icc l₁ l₂ →
      F (0, u) < 0 := by
    intro u hu hm
    simp only [jogHeight, sub_zero, zero_mul, add_zero, mem_Icc] at hm
    set Y := jogY p x s u with hYu
    have hφ1 : φ Y ≠ 1 := fun h => by
      rw [← hφ, h, mul_one] at hm
      linarith [hm.1]
    have hφ0 : φ Y ≠ 0 := fun h => by
      rw [← hφ, h, mul_zero, sub_zero, one_mul] at hm
      linarith [hm.2]
    have hYp : Y ≤ p := by
      have h1 : 0 ≤ 1 - s * Real.smoothTransition u := sub_nonneg.2
        (mul_le_one₀ hs.2 (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u))
      have h2 := mul_nonneg h1 (show 0 ≤ p - x by linarith)
      rw [hYu, jogY]
      linarith
    have hYa : Y < p - w := lt_of_not_ge fun h =>
      hφ1 (plateau_eq_one hr h (by linarith))
    have hYb : p - w - r < Y := lt_of_not_ge fun h => hφ0 (plateau_eq_zero hr (Or.inl h))
    have hu0 : u ≠ 0 := fun h => by
      rw [hYu, jogY, h, Real.smoothTransition.zero] at hYb
      linarith
    have hu1 : u ≠ 1 := fun h => by
      rw [hYu, jogY, h, Real.smoothTransition.one] at hYa
      linarith
    have h1 := deriv_plateau_pos hr (show p - w ≤ p + w by linarith) hYb hYa
    have h2 := deriv_smoothTransition_pos
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
    simp only [hF, mul_zero, zero_sub, sub_zero, zero_mul, add_zero, neg_lt_zero]
    exact mul_pos (mul_pos hs'.1 (mul_pos h1 (mul_pos (mul_pos hs.1 h2) (by linarith))))
      (sub_pos.2 hlow)
  -- compactness
  set bad : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    ((fun q : ℝ × ℝ => jogHeight p w r x s s' low z₀ q.1 q.2) ⁻¹' Icc l₁ l₂ ∩ F ⁻¹' Ici 0)
    with hbad
  have hbadc : IsCompact bad := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_Icc.preimage (contDiff_jogHeight ..).continuous).inter
      (isClosed_Ici.preimage hFc))
  obtain ⟨δ, hδ, hδbad⟩ : ∃ δ > (0 : ℝ), ∀ q ∈ bad, δ < q.1 := by
    rcases bad.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by rw [h] at hq; exact hq.elim⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hbadc.exists_isMinOn h continuous_fst.continuousOn
    have hpos : 0 < q₀.1 := by
      refine lt_of_le_of_ne hq₀.1.1.1 fun h0 => ?_
      have := hzero q₀.2 hq₀.1.2 (by simpa only [mem_preimage, ← h0] using hq₀.2.1)
      have h' : (0 : ℝ) ≤ F q₀ := hq₀.2.2
      rw [show q₀ = (0, q₀.2) from Prod.ext h0.symm rfl] at h'
      linarith
    exact ⟨q₀.1 / 2, half_pos hpos, fun q hq => by
      linarith [(isMinOn_iff.1 hmin) q hq]⟩
  refine ⟨min (min δ 1) ((z₀ - l₂) / 2), lt_min (lt_min hδ one_pos) (by linarith), fun ε hε => ?_⟩
  have hε1 : ε ≤ min δ 1 := hε.2.trans (min_le_left _ _)
  have hε2 : ε ≤ (z₀ - l₂) / 2 := hε.2.trans (min_le_right _ _)
  refine ⟨?_, ?_, fun u hu hm => ?_⟩
  · rw [jogHeight, jogY, Real.smoothTransition.zero, mul_zero, sub_zero, one_mul, add_sub_cancel,
      plateau_eq_zero hr (Or.inl hx)]
    linarith
  · rw [jogHeight, jogY, Real.smoothTransition.one, mul_one, mul_one, plateau_eq_one hr
      (by linarith) (by nlinarith [hs.2, show 0 ≤ p - x by linarith])]
    linarith
  · rw [(hasDerivAt_jogHeight ..).deriv]
    by_contra hno
    have hq : (ε, u) ∈ bad :=
      ⟨⟨⟨hε.1.le, hε1.trans (min_le_right _ _)⟩, hu⟩, hm, not_lt.1 hno⟩
    linarith [hδbad _ hq, hε1.trans (min_le_left δ 1)]

/-- **Each value of a window is taken once.** A smooth function that is above the window at `0`,
below it at `1` and has negative derivative wherever it is in the window takes each value of the
window at exactly one point of `[0, 1]`, which depends smoothly on the value. -/
theorem exists_window_inverse {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {l₁ l₂ : ℝ} (h0 : l₂ < h 0)
    (h1 : h 1 < l₁) (hd : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ Icc l₁ l₂ → deriv h u < 0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo l₁ l₂) ∧ ∀ l ∈ Icc l₁ l₂,
      g l ∈ Ioo (0 : ℝ) 1 ∧ h (g l) = l ∧ ∀ u ∈ Icc (0 : ℝ) 1, h u = l → u = g l := by
  have hder : ∀ u, HasDerivAt h (deriv h u) u := fun u => (hh.differentiable (by simp) u).hasDerivAt
  -- the sign near a crossing
  have hsign : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ Icc l₁ l₂ →
      ∀ᶠ v in 𝓝[≠] u, (h v - h u) / (v - u) < 0 := fun u hu hm => by
    have := (hder u).tendsto_slope.eventually (gt_mem_nhds (hd u hu hm))
    simpa only [slope_def_field] using this
  have huniq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, h u ∈ Icc l₁ l₂ → u < v → h u ≠ h v := by
    intro u hu v hv hm huv he
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hsign u hu hm)
    set a := u + min (δ / 2) ((v - u) / 2) with ha
    have hd2 : 0 < min (δ / 2) ((v - u) / 2) := lt_min (half_pos hδ) (by linarith)
    have hav : a < v := by
      have := min_le_right (δ / 2) ((v - u) / 2)
      linarith
    have hua : h a < h u := by
      have hm' : a ∈ Metric.ball u δ ∩ {u}ᶜ := by
        refine ⟨?_, fun hau => ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, ha, add_sub_cancel_left, abs_of_pos hd2]
          linarith [min_le_left (δ / 2) ((v - u) / 2)]
        · rw [mem_singleton_iff] at hau
          linarith
      have hlt : (h a - h u) / (a - u) < 0 := hball hm'
      rcases div_neg_iff.1 hlt with h' | h'
      · linarith [h'.2]
      · linarith [h'.1]
    obtain ⟨v', hv', hmin⟩ := (isCompact_Icc.inter_right
      (isClosed_eq hh.continuous continuous_const) :
        IsCompact (Icc a v ∩ {t | h t = h u})).exists_isMinOn
      ⟨v, ⟨hav.le, le_rfl⟩, he.symm⟩ continuous_id.continuousOn
    have hv'eq : h v' = h u := hv'.2
    have hau' : a < v' := lt_of_le_of_ne hv'.1.1 fun h' => by
      rw [h', hv'eq] at hua
      exact hua.false
    have hv'I : v' ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hu.1, hv'.1.1], hv'.1.2.trans hv.2⟩
    obtain ⟨δ', hδ', hball'⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hsign v' hv'I (hv'eq.symm ▸ hm))
    set b := max a (v' - δ' / 2) with hb
    have hbv : b < v' := max_lt hau' (by linarith)
    have hgt : h u < h b := by
      have hm' : b ∈ Metric.ball v' δ' ∩ {v'}ᶜ := by
        refine ⟨?_, fun h' => ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right a (v' - δ' / 2)]
        · rw [mem_singleton_iff] at h'
          linarith
      have hlt : (h b - h v') / (b - v') < 0 := hball' hm'
      rw [hv'eq] at hlt
      rcases div_neg_iff.1 hlt with h' | h'
      · linarith [h'.1]
      · linarith [h'.2]
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (le_max_left a (v' - δ' / 2))
      hh.continuous.continuousOn ⟨hua.le, hgt.le⟩
    have hle : v' ≤ t := (isMinOn_iff.1 hmin) t ⟨⟨ht.1, (ht.2.trans hbv.le).trans hv'.1.2⟩, hte⟩
    linarith [ht.2]
  have hex : ∀ l ∈ Icc l₁ l₂, ∃ u ∈ Ioo (0 : ℝ) 1, h u = l := fun l hl => by
    obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo' zero_le_one hh.continuous.continuousOn
      (show l ∈ Ioo (h 1) (h 0) from ⟨by linarith [hl.1], by linarith [hl.2]⟩)
    exact ⟨u, hu, hue⟩
  have hone : ∀ l ∈ Icc l₁ l₂, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, h u = l → h v = l →
      u = v := fun l hl u hu v hv e e' => by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact absurd (e.trans e'.symm) (huniq u hu v hv (e.symm ▸ hl) hlt)
    · exact heq
    · exact absurd (e'.trans e.symm) (huniq v hv u hu (e'.symm ▸ hl) hgt)
  choose! g hg hge using hex
  refine ⟨g, fun l hl => ?_, fun l hl => ⟨hg l hl, hge l hl, fun u hu e =>
    hone l hl u hu _ (Ioo_subset_Icc_self (hg l hl)) e (hge l hl)⟩⟩
  have hl' : l ∈ Icc l₁ l₂ := Ioo_subset_Icc_self hl
  have hu := hg l hl'
  have hne : deriv h (g l) ≠ 0 :=
    (hd _ (Ioo_subset_Icc_self hu) ((hge l hl').symm ▸ hl')).ne
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h (g l)) hne)
  have hf' : HasFDerivAt h (f' : ℝ →L[ℝ] ℝ) (g l) := (hder (g l)).hasFDerivAt_equiv hne
  have hca : ContDiffAt ℝ ∞ h (g l) := hh.contDiffAt
  have hinv := hca.to_localInverse hf' (by simp)
  have hat := hca.localInverse_apply_image hf' (by simp)
  have hright : ∀ᶠ y in 𝓝 (h (g l)), h (hca.localInverse hf' (by simp) y) = y :=
    (hca.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
  rw [hge l hl'] at hinv hat hright
  have hnear : ∀ᶠ y in 𝓝 l, hca.localInverse hf' (by simp) y ∈ Ioo (0 : ℝ) 1 :=
    hinv.continuousAt.preimage_mem_nhds (hat.symm ▸ Ioo_mem_nhds hu.1 hu.2)
  refine (hinv.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hright, hnear, Ioo_mem_nhds hl.1 hl.2] with y hy hy' hyl
  exact hone y (Ioo_subset_Icc_self hyl) _ (Ioo_subset_Icc_self (hg y (Ioo_subset_Icc_self hyl))) _
    (Ioo_subset_Icc_self hy') (hge y (Ioo_subset_Icc_self hyl)) hy

end RibbonGraphB.Pushdown

end
