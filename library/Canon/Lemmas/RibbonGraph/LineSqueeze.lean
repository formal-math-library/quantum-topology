/-
A squeeze of the column onto a small box, keeping the axis.
-/
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze

/-!
# A squeeze of the column that keeps the axis

A bijective map of space, supported in the open column `(0, 1)² × (-1, 2)`, which near a given
narrower box is the homothety of ratio `ε` that takes the centre of the cube to the point
`(1/2, 1/2, t₀)`, and which carries the axis `(1/2, 1/2) × ℝ` to itself increasingly.

## Main results

* `RibbonGraphB.exists_lineSqueeze`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The squeeze of the line is surjective. -/
theorem squeezeLine_surjective {r a b c w : ℝ} (hr : 0 < r) :
    Surjective (squeezeLine r a b c w) := fun y => by
  have hc : Continuous (squeezeLine r a b c w) :=
    ((contDiff_squeezeLine r a b c).comp (contDiff_const.prodMk contDiff_id)).continuous
  have h1 := squeezeLine_eq_self hr (b := b) (c := c) (w := w) (Or.inl (min_le_right y (a - r)))
  have h2 := squeezeLine_eq_self hr (a := a) (c := c) (w := w) (Or.inr (le_max_right y (b + r)))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show min y (a - r) ≤ max y (b + r) from (min_le_left _ _).trans (le_max_left _ _))
    hc.continuousOn
    (show y ∈ Icc (squeezeLine r a b c w (min y (a - r))) (squeezeLine r a b c w (max y (b + r)))
      by rw [h1, h2]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  exact ⟨t, ht⟩

/-- The squeeze of space is surjective. -/
theorem boxSqueeze_surjective {r : ℝ} (hr : 0 < r) {a b c : ℝ × ℝ × ℝ} {s : ℝ} :
    Surjective (boxSqueeze r a b c s) := by
  show Surjective (squeezeSecond r a b c s ∘ squeezeFirst r a b c s ∘ squeezeHeight r a b c s)
  refine Surjective.comp ?_ (Surjective.comp ?_ ?_)
  · intro y
    obtain ⟨t, ht⟩ := squeezeLine_surjective hr (a := a.2.1) (b := b.2.1) (c := c.2.1)
      (w := s * plateau r a.1 b.1 y.1 * plateau r a.2.2 b.2.2 y.2.2) y.2.1
    exact ⟨(y.1, t, y.2.2), by simp [squeezeSecond, ht]⟩
  · intro y
    obtain ⟨t, ht⟩ := squeezeLine_surjective hr (a := a.1) (b := b.1) (c := c.1)
      (w := s * plateau r a.2.1 b.2.1 y.2.1 * plateau r a.2.2 b.2.2 y.2.2) y.1
    exact ⟨(t, y.2.1, y.2.2), by simp [squeezeFirst, ht]⟩
  · intro y
    obtain ⟨t, ht⟩ := squeezeLine_surjective hr (a := a.2.2) (b := b.2.2) (c := c.2.2)
      (w := s * plateau r a.1 b.1 y.1 * plateau r a.2.1 b.2.1 y.2.1) y.2.2
    exact ⟨(y.1, y.2.1, t), by simp [squeezeHeight, ht]⟩

/-- The squeeze over the square of the box: the homothety on the first two coordinates by a
ratio that depends on the new height. -/
theorem boxSqueeze_eq_of_mem_square {r : ℝ} (hr : 0 < r) {a b c x : ℝ × ℝ × ℝ} {s : ℝ}
    (hc1 : c.1 ∈ Icc a.1 b.1) (hs : s ∈ Ico (0 : ℝ) 1)
    (h1 : x.1 ∈ Icc a.1 b.1) (h2 : x.2.1 ∈ Icc a.2.1 b.2.1) :
    boxSqueeze r a b c s x =
      (c.1 + (1 - s * plateau r a.2.2 b.2.2 (squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2)) *
          (x.1 - c.1),
        c.2.1 + (1 - s * plateau r a.2.2 b.2.2 (squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2)) *
          (x.2.1 - c.2.1),
        squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2) := by
  set z := squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2 with hz
  set k := s * plateau r a.2.2 b.2.2 z with hk
  have hk0 : 0 ≤ k := mul_nonneg hs.1 (plateau_nonneg _ _ _ _)
  have hk1 : k ≤ 1 := (mul_le_of_le_one_right hs.1 (plateau_le_one _ _ _ _)).trans hs.2.le
  have hm : c.1 + (1 - k) * (x.1 - c.1) ∈ Icc a.1 b.1 := by
    constructor <;> nlinarith [h1.1, h1.2, hc1.1, hc1.2]
  rw [boxSqueeze, squeezeHeight, plateau_eq_one hr h1.1 h1.2, plateau_eq_one hr h2.1 h2.2,
    mul_one, mul_one, ← hz, squeezeFirst, plateau_eq_one hr h2.1 h2.2, mul_one, ← hk,
    squeezeLine_eq hr h1.1 h1.2, squeezeSecond, plateau_eq_one hr hm.1 hm.2, mul_one, ← hk,
    squeezeLine_eq hr h2.1 h2.2]

/-- **A squeeze of the column that keeps the axis.** -/
theorem exists_lineSqueeze {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {ε t₀ : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (l : ℝ → ℝ) (Cpt : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ S ∧ Bijective S ∧
      (∀ x, 0 < det3 (fderiv ℝ S x (1, 0, 0)) (fderiv ℝ S x (0, 1, 0))
        (fderiv ℝ S x (0, 0, 1))) ∧
      IsCompact Cpt ∧ Cpt ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 ∧
      (∀ x ∉ Cpt, S x = x) ∧
      (∀ x : ℝ × ℝ × ℝ, x.1 ∈ Icc δ (1 - δ) → x.2.1 ∈ Icc δ (1 - δ) →
        x.2.2 ∈ Icc (0 : ℝ) 1 →
        S =ᶠ[𝓝 x] fun y => (1 / 2, 1 / 2, t₀) + ε • (y - (1 / 2, 1 / 2, 1 / 2))) ∧
      StrictMono l ∧ Surjective l ∧ l (-1) = -1 ∧ l 2 = 2 ∧ l 0 = t₀ - ε / 2 ∧
      l 1 = t₀ + ε / 2 ∧ (∀ t, S (1 / 2, 1 / 2, t) = (1 / 2, 1 / 2, l t)) ∧
      ∀ t, ∃ k > (0 : ℝ), ∃ d > (0 : ℝ), ∀ y w : ℝ,
        fderiv ℝ S (1 / 2, 1 / 2, t) (y, 0, w) = (k * y, 0, d * w) := by
  set r : ℝ := δ / 4 with hr_def
  have hr : 0 < r := by positivity
  set a : ℝ × ℝ × ℝ := (δ / 2, δ / 2, -1 / 4) with ha
  set b : ℝ × ℝ × ℝ := (1 - δ / 2, 1 - δ / 2, 5 / 4) with hb
  set e : ℝ := (t₀ - ε / 2) / (1 - ε) with he
  have h1ε : (0 : ℝ) < 1 - ε := by linarith [hε.2]
  have he0 : 0 ≤ e := div_nonneg (by linarith [hε.2, ht₀.1]) h1ε.le
  have he1 : e ≤ 1 := (div_le_one h1ε).2 (by linarith [hε.2, ht₀.2])
  have he' : e * (1 - ε) = t₀ - ε / 2 := div_mul_cancel₀ _ h1ε.ne'
  set c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, e) with hc
  have hac : a.1 ≤ c.1 ∧ a.2.1 ≤ c.2.1 ∧ a.2.2 ≤ c.2.2 := by
    simp only [ha, hc]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hcb : c.1 ≤ b.1 ∧ c.2.1 ≤ b.2.1 ∧ c.2.2 ≤ b.2.2 := by
    simp only [hb, hc]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  set s : ℝ := 1 - ε with hs_def
  have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hε.1]⟩
  set S := boxSqueeze r a b c s with hS
  set l : ℝ → ℝ := squeezeLine r a.2.2 b.2.2 c.2.2 s with hl
  have hmid : (1 / 2 : ℝ) ∈ Icc a.1 b.1 := ⟨hac.1, hcb.1⟩
  have hline : ∀ t, S (1 / 2, 1 / 2, t) = (1 / 2, 1 / 2, l t) := fun t => by
    rw [hS, boxSqueeze_eq_of_mem_square hr ⟨hac.1, hcb.1⟩ hs (x := (1 / 2, 1 / 2, t))
      ⟨hac.1, hcb.1⟩ ⟨hac.2.1, hcb.2.1⟩]
    simp [hc, hl]
  have hinside : ∀ z, z ∈ Icc a.2.2 b.2.2 → l z = t₀ + ε * (z - 1 / 2) := fun z hz => by
    rw [hl, squeezeLine_eq hr hz.1 hz.2, hs_def]
    simp only [hc]
    linear_combination he'
  refine ⟨S, l, Icc (a.1 - r) (b.1 + r) ×ˢ Icc (a.2.1 - r) (b.2.1 + r) ×ˢ
    Icc (a.2.2 - r) (b.2.2 + r), contDiff_boxSqueeze_right r a b c s,
    ⟨boxSqueeze_injective hr hac hcb hs, boxSqueeze_surjective hr⟩,
    fun x => det3_fderiv_boxSqueeze_pos hr hac hcb hs x,
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_, fun x hx => ?_, fun x h1 h2 h3 => ?_,
    strictMono_squeezeLine hr hac.2.2 hcb.2.2 hs.1 hs.2, squeezeLine_surjective hr,
    squeezeLine_eq_self hr (Or.inl ?_), squeezeLine_eq_self hr (Or.inr ?_), ?_, ?_, hline,
    fun t => ?_⟩
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp only [ha, hb, hr_def, mem_Icc] at hx hy hz
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hz.1], by linarith [hz.2]⟩
  · refine boxSqueeze_eq_self hr fun h => hx ?_
    exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩
  · have hmem : Ioo a.1 b.1 ×ˢ Ioo a.2.1 b.2.1 ×ˢ Ioo a.2.2 b.2.2 ∈ 𝓝 x := by
      refine ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))).mem_nhds ?_
      simp only [ha, hb, mem_prod, mem_Ioo]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    filter_upwards [hmem] with y hy
    rw [hS, boxSqueeze_eq hr hac hcb hs (Ioo_subset_Icc_self hy.1)
      (Ioo_subset_Icc_self hy.2.1) (Ioo_subset_Icc_self hy.2.2), hs_def, sub_sub_cancel]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [hc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
    linear_combination he'
  · simp only [ha, hr_def]; linarith
  · simp only [hb, hr_def]; linarith
  · rw [hinside 0 ⟨by simp only [ha]; norm_num, by simp only [hb]; norm_num⟩]; ring
  · rw [hinside 1 ⟨by simp only [ha]; norm_num, by simp only [hb]; norm_num⟩]; ring
  · set k : ℝ := 1 - s * plateau r a.2.2 b.2.2 (l t) with hk
    have hk0 : 0 < k := by
      have := mul_le_of_le_one_right hs.1 (plateau_le_one r a.2.2 b.2.2 (l t))
      linarith [hs.2]
    have hlD : DifferentiableAt ℝ l t :=
      ((contDiff_squeezeLine r a.2.2 b.2.2 c.2.2).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
    refine ⟨k, hk0, deriv l t, deriv_squeezeLine_pos hr hac.2.2 hcb.2.2 hs.1 hs.2, fun y w => ?_⟩
    have hd : Differentiable ℝ S := (contDiff_boxSqueeze_right r a b c s).differentiable (by simp)
    have hA : HasDerivAt (fun u : ℝ => S (1 / 2 + u, 1 / 2, t))
        (fderiv ℝ S (1 / 2, 1 / 2, t) (1, 0, 0)) 0 := by
      have hγ : HasDerivAt (fun u : ℝ => ((1 / 2 + u, 1 / 2, t) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add _).prodMk
          ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
      exact (hd (1 / 2, 1 / 2, t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hA' : HasDerivAt (fun u : ℝ => S (1 / 2 + u, 1 / 2, t)) ((k, 0, 0) : ℝ × ℝ × ℝ) 0 := by
      have h0 : HasDerivAt (fun u : ℝ => ((1 / 2 + k * u, 1 / 2, l t) : ℝ × ℝ × ℝ)) (k, 0, 0) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul k).const_add (1 / 2 : ℝ)).prodMk
          ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (l t)))
        simpa using this
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_const.add continuous_id).tendsto (0 : ℝ) |>.eventually
        (Icc_mem_nhds (show a.1 < (1 / 2 : ℝ) + id (0 : ℝ) by simp [ha]; linarith)
          (show (1 / 2 : ℝ) + id (0 : ℝ) < b.1 by simp [hb]; linarith))] with u hu
      rw [hS, boxSqueeze_eq_of_mem_square hr ⟨hac.1, hcb.1⟩ hs (x := (1 / 2 + u, 1 / 2, t))
        hu ⟨hac.2.1, hcb.2.1⟩]
      simp [hc, hk, hl]
    have hB : HasDerivAt (fun u : ℝ => S (1 / 2, 1 / 2, u))
        (fderiv ℝ S (1 / 2, 1 / 2, t) (0, 0, 1)) t :=
      (hd _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id t)))
    have hB' : HasDerivAt (fun u : ℝ => S (1 / 2, 1 / 2, u))
        ((0, 0, deriv l t) : ℝ × ℝ × ℝ) t := by
      simp only [hline]
      exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hlD.hasDerivAt)
    rw [show ((y, 0, w) : ℝ × ℝ × ℝ) = y • (1, 0, 0) + w • (0, 0, 1) by simp,
      map_add, map_smul, map_smul, hA.unique hA', hB.unique hB']
    simp [mul_comm]

end RibbonGraphB

end
