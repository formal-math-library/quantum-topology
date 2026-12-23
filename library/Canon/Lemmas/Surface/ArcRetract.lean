/-
Arcs of surfaces are pulled back along themselves.
-/
import Canon.Lemmas.Surface.ArcPlane

/-!
# Arcs of surfaces retract

An arc of a surface that meets a closed set at most in its first point is pulled back along itself
to a short piece at that point, by a homeomorphism of the surface that fixes the closed set.

## Main results

* `Surface.exists_homeomorph_retract_arc`: **arcs retract.**
-/

open Set Metric Topology

namespace Surface

/-- A homeomorphism of the plane moves the segment from `a` to `1` into the one from `a` to `b` and
fixes all points away from the segment and to its left. -/
private theorem exists_squeeze {a b ε : ℝ} (hab : a < b) (hb : b < 1) (hε : 0 < ε) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z : ℂ, ¬(z.re ∈ Icc a (1 + ε) ∧ |z.im| ≤ ε) → Φ z = z) ∧
      ∀ x ∈ Icc a 1, ∃ y ∈ Icc a b, Φ (x : ℂ) = (y : ℂ) := by
  set l := (1 - b) / (1 - a) with hl
  have ha1 : 0 < 1 - a := by linarith
  have hl0 : 0 < l := div_pos (by linarith) ha1
  have hl1 : l < 1 := (div_lt_one ha1).2 (by linarith)
  have hla : l * (1 - a) = 1 - b := div_mul_cancel₀ _ ha1.ne'
  set d : ℝ → ℝ := fun x => max 0 (min (l * (x - a)) ((1 - b) / ε * (1 + ε - x))) with hd
  set w : ℝ → ℝ := fun y => max (1 - |y| / ε) 0 with hw
  have hw0 : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le (by linarith [div_nonneg (abs_nonneg y) hε.le]) zero_le_one⟩
  have hd0 : ∀ x, 0 ≤ d x := fun x => le_max_left _ _
  have hb0 : 0 < (1 - b) / ε := div_pos (by linarith) hε
  have hdd : ∀ x y, x < y → d y - d x ≤ l * (y - x) := by
    intro x y hxy
    have h1 : min (l * (y - a)) ((1 - b) / ε * (1 + ε - y)) ≤
        min (l * (x - a)) ((1 - b) / ε * (1 + ε - x)) + l * (y - x) := by
      rw [← min_add_add_right]
      refine min_le_min (by linarith) ?_
      nlinarith [mul_pos hl0 (sub_pos.2 hxy), mul_pos hb0 (sub_pos.2 hxy)]
    have h2 : d y ≤ d x + l * (y - x) := max_le
      (add_nonneg (hd0 x) (mul_pos hl0 (sub_pos.2 hxy)).le) (h1.trans (by
        linarith [le_max_right (0 : ℝ) (min (l * (x - a)) ((1 - b) / ε * (1 + ε - x)))]))
    linarith
  have hmono : ∀ c, 0 ≤ c ∧ c ≤ 1 → StrictMono fun x => x - c * d x := by
    intro c hc x y hxy
    have h1 := mul_le_mul_of_nonneg_left (hdd x y hxy) hc.1
    have h2 : c * (l * (y - x)) ≤ l * (y - x) :=
      mul_le_of_le_one_left (mul_pos hl0 (sub_pos.2 hxy)).le hc.2
    have h3 : l * (y - x) < y - x := mul_lt_of_lt_one_left (sub_pos.2 hxy) hl1
    simp only
    linarith
  have hd1 : ∀ x, d x ≤ 1 - b := by
    intro x
    refine max_le (by linarith) ?_
    rcases le_total x 1 with h | h
    · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (by linarith) hl0.le).trans hla.le)
    · refine (min_le_right _ _).trans ?_
      calc (1 - b) / ε * (1 + ε - x) ≤ (1 - b) / ε * ε :=
            mul_le_mul_of_nonneg_left (by linarith) hb0.le
        _ = 1 - b := div_mul_cancel₀ _ hε.ne'
  have hdc : Continuous d := by
    simp only [hd]
    fun_prop
  let P : ℂ → ℂ := fun z => ⟨z.re - w z.im * d z.re, z.im⟩
  have hPc : Continuous P := by
    have : P = fun z : ℂ => ((z.re - w z.im * d z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
      funext z
      exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]
    simp only [hd, hw]
    fun_prop
  have hPb : Function.Bijective P := by
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · have h2 : (P z).im = (P z').im := congrArg Complex.im h
      refine Complex.ext ((hmono _ (hw0 z.im)).injective ?_) h2
      have h1 : (P z).re = (P z').re := congrArg Complex.re h
      exact h1.trans (congrArg (fun y => z'.re - w y * d z'.re) h2.symm)
    · obtain ⟨x, -, hx⟩ := intermediate_value_Icc (f := fun x => x - w z.im * d x)
        (show z.re ≤ z.re + 1 * (1 - b) by linarith) (by fun_prop)
        (show z.re ∈ Icc _ _ from ⟨by linarith [mul_nonneg (hw0 z.im).1 (hd0 z.re)], by
          linarith [mul_le_mul (hw0 z.im).2 (hd1 (z.re + 1 * (1 - b))) (hd0 _) zero_le_one]⟩)
      exact ⟨⟨x, z.im⟩, Complex.ext hx rfl⟩
  obtain ⟨Φ, hΦ⟩ := Jordan.exists_homeomorph_of_bijective hPc hPb
  refine ⟨Φ, fun z hz => ?_, fun x hx => ⟨x - l * (x - a), ⟨?_, ?_⟩, ?_⟩⟩
  · have h0 : w z.im * d z.re = 0 := by
      rcases not_and_or.1 hz with h | h
      · have hdz : d z.re = 0 := by
          refine max_eq_left ?_
          simp only [mem_Icc, not_and_or, not_le] at h
          rcases h with h | h
          · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hl0.le (by linarith))
          · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hb0.le (by linarith))
        rw [hdz, mul_zero]
      · have hwz : w z.im = 0 := max_eq_right (by
          have := (one_lt_div hε).2 (not_le.1 h)
          linarith)
        rw [hwz, zero_mul]
    rw [hΦ]
    exact Complex.ext (by simp only [P, h0, sub_zero]) rfl
  · nlinarith [hx.1]
  · nlinarith [hx.1, hx.2]
  · have hdx : d x = l * (x - a) := by
      have h1 : l * (x - a) ≤ (1 - b) / ε * (1 + ε - x) :=
        calc l * (x - a) ≤ l * (1 - a) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hl0.le
          _ = (1 - b) / ε * ε := by rw [hla, div_mul_cancel₀ _ hε.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hb0.le
      simp only [hd]
      rw [min_eq_left h1, max_eq_right (mul_nonneg hl0.le (by linarith [hx.1]))]
    rw [hΦ]
    refine Complex.ext ?_ rfl
    simp [P, hw, hdx]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Arcs retract**: an arc of a surface that meets the closed set `C` at most in its first point
is moved into a given piece at that point by a homeomorphism that fixes `C`. -/
theorem exists_homeomorph_retract_arc (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source)
    {γ : ℝ → X} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {C : Set X}
    (hC : IsClosed C) (hγC : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ ψ : X ≃ₜ X, (∀ x ∈ C, ψ x = x) ∧ ψ '' (γ '' Icc 0 1) ⊆ γ '' Icc 0 s := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, s / 2 + (1 - s / 2) * t ∈ Icc (s / 2) 1 := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hs2 : Icc (s / 2) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  obtain ⟨f, hf, hfC, h0, -, hseg⟩ := exists_segmentChart hX
    (γ := fun t => γ (s / 2 + (1 - s / 2) * t))
    (hc.comp (by fun_prop) fun t ht => hs2 (hm t ht))
    (fun t ht t' ht' h => mul_left_cancel₀ (show 1 - s / 2 ≠ 0 by linarith)
      (add_left_cancel (hi (hs2 (hm t ht)) (hs2 (hm t' ht')) h)))
    hC.isOpen_compl fun t ht => hγC _ ⟨by linarith [(hm t ht).1], (hm t ht).2⟩
  have hfγ : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (s / 2) 1, γ t = f x := fun x hx => by
    obtain ⟨t, ht, h⟩ := hseg.subset (mem_image_of_mem f (mem_image_of_mem _ hx))
    exact ⟨_, hm t ht, h⟩
  have hγf : ∀ t ∈ Icc (s / 2) 1, ∃ x ∈ Icc (0 : ℝ) 1, f x = γ t := fun t ht => by
    have h1 : 0 < 1 - s / 2 := by linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hseg.symm.subset (mem_image_of_mem
      (fun t => γ (s / 2 + (1 - s / 2) * t)) (show (t - s / 2) / (1 - s / 2) ∈ Icc (0 : ℝ) 1 from
        ⟨div_nonneg (by linarith [ht.1]) h1.le, (div_le_one h1).2 (by linarith [ht.2])⟩))
    refine ⟨x, hx, h.trans (congrArg γ ?_)⟩
    rw [mul_div_cancel₀ _ h1.ne']
    ring
  rw [mul_zero, add_zero] at h0
  -- the first part of the segment is in the given piece
  obtain ⟨b, hb, hb1, hbs⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ x ∈ Icc 0 b, f (x : ℂ) ∈ γ '' Icc 0 s := by
    have hK : IsClosed (γ '' Icc s 1) := (isCompact_Icc.image_of_continuousOn
      (hc.mono (Icc_subset_Icc_left hs.le))).isClosed
    have h0K : (0 : ℝ) ∈ (fun x : ℝ => f x) ⁻¹' (γ '' Icc s 1)ᶜ := by
      rintro ⟨t, ht, h⟩
      have h' : γ t = γ (s / 2) := h.trans ((congrArg f Complex.ofReal_zero).trans h0)
      have := hi ⟨hs.le.trans ht.1, ht.2⟩ ⟨by linarith, by linarith⟩ h'
      linarith [ht.1]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (hK.isOpen_compl.preimage (hf.continuous.comp Complex.continuous_ofReal)) 0 h0K
    refine ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
    have hxδ : x ≤ δ / 2 := hx.2.trans (min_le_left _ _)
    obtain ⟨t, ht, h⟩ := hfγ x ⟨hx.1, (hx.2.trans (min_le_right _ _)).trans (by norm_num)⟩
    refine ⟨t, ⟨by linarith [ht.1], le_of_not_gt fun hst => ?_⟩, h⟩
    refine hball (show x ∈ ball (0 : ℝ) δ from ?_) ⟨t, ⟨hst.le, ht.2⟩, h⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith
  -- a neighbourhood of the rest that misses the first half of the piece
  have hA : IsClosed (γ '' Icc 0 (s / 2)) := (isCompact_Icc.image_of_continuousOn
    (hc.mono (Icc_subset_Icc_right (by linarith)))).isClosed
  obtain ⟨δ, hδ, hδA⟩ := ((isCompact_Icc (a := b / 2) (b := 1)).image
    Complex.continuous_ofReal).exists_thickening_subset_open
    (hA.isOpen_compl.preimage hf.continuous) (by
      rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, h⟩
      obtain ⟨t', ht', h'⟩ := hfγ x ⟨by linarith [hx.1], hx.2⟩
      have htt := hi ⟨ht.1, by linarith [ht.2]⟩ (hs2 ht') (h.trans h'.symm)
      have hts : t = s / 2 := le_antisymm ht.2 (htt ▸ ht'.1)
      have hx0 := hf.injective ((h.symm.trans (congrArg γ hts)).trans h0.symm)
      have : x = 0 := by exact_mod_cast hx0
      linarith [hx.1])
  obtain ⟨Φ, hΦ, hΦb⟩ := exists_squeeze (half_lt_self hb) hb1 (show 0 < δ / 3 by linarith)
  let B : Set ℂ := {z | z.re ∈ Icc (b / 2) (1 + δ / 3) ∧ |z.im| ≤ δ / 3}
  have hB : IsCompact B := by
    have : B = Icc (b / 2) (1 + δ / 3) ×ℂ Icc (-(δ / 3)) (δ / 3) := by
      ext z
      simp only [B, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc (a := -(δ / 3)), abs_le]
    rw [this]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hBA : ∀ z ∈ B, f z ∉ γ '' Icc 0 (s / 2) := fun z hz => hδA (mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ (show min z.re 1 ∈ Icc (b / 2) 1 from
      ⟨le_min hz.1.1 (by linarith), min_le_right _ _⟩), by
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have h1 : |z.re - min z.re 1| ≤ δ / 3 := by
        rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        rcases le_total z.re 1 with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith [hz.1.2]
      linarith [hz.2]⟩)
  obtain ⟨ψ, hψ, hψB⟩ := exists_homeomorph_extend_plane hf Φ hB hΦ
  refine ⟨ψ, fun x hx => hψB x ?_, ?_⟩
  · rintro ⟨z, -, rfl⟩
    exact hfC (mem_range_self z) hx
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases le_total t (s / 2) with h | h
    · rw [hψB]
      · exact ⟨t, ⟨ht.1, by linarith⟩, rfl⟩
      · rintro ⟨z, hz, hzt⟩
        exact hBA z hz ⟨t, ⟨ht.1, h⟩, hzt.symm⟩
    · obtain ⟨x, hx, hxt⟩ := hγf t ⟨h, ht.2⟩
      rw [← hxt, hψ]
      rcases lt_or_ge x (b / 2) with hxb | hxb
      · rw [hΦ _ fun hz => hxb.not_ge (by simpa using hz.1.1)]
        exact hbs x ⟨hx.1, by linarith⟩
      · obtain ⟨y, hy, hxy⟩ := hΦb x ⟨hxb, hx.2⟩
        rw [hxy]
        exact hbs y ⟨by linarith [hy.1], hy.2⟩

end Surface
