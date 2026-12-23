/-
Two bands of a family which cross a chart in a pair of strips.
-/
import Canon.Lemmas.Skein.BandTaper
import Canon.Lemmas.Skein.StripMoveChart
import Canon.Lemmas.Skein.TorusChart

/-!
# A pair of strips of a family of bands in a chart

Let `c` be a chart of a manifold on an open set of `ℝ³` which contains the solid cylinder of
half-length `δ` and radius `ρ` about the first axis.  A family of bands *crosses the chart in a
pair of strips* (`Skein.StripTube.IsPairPicture`) if it meets the image of the cylinder in the
image of two disjoint strips, in the cylinder coordinates of `Canon.Lemmas.Skein.StripTube`,
each of which is a lengthwise window of a band: the band parameter along the window is an
affine function of the height, and the parameter across the band is the parameter across the
strip, up to sign.

This file provides the two operations on such pictures which change the strips and keep the
bands with their parameters:

* the strips are made thinner over part of the heights, by running the bands through with a
  width profile (`Skein.StripTube.IsPairPicture.exists_taper`);
* the strips are moved by `Skein.StripTube.stripMap`, read in the chart
  (`Skein.StripTube.IsPairPicture.chartMap_stripMap`), and a smooth family of such moves is an
  isotopy of bands (`Skein.StripTube.IsPairPicture.bandIsotopic_stripMap`).
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {δ ρ : ℝ} {b : Fin n → ℝ × ℝ → M}
  {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ} {q d : Fin 2 → ℝ → ℂ}

/-- The family of bands `b` crosses the chart `c` in a pair of strips: it meets the image of
the solid cylinder of half-length `δ` and radius `ρ` in the image of the two strips with centre
lines `q k` and half-width vectors `d k`, `k = 0, 1`, which lie in the cylinder and have
different centre lines, and the `k`-th strip is a lengthwise window of the band `b (ι k)`: the
point of the strip at the height `y` with the parameter `s` across is the point of the band with
the parameters `τ k + κ k * y` along and `e k * s` across, where `κ k ≠ 0` and `e k = ±1`. -/
structure IsPairPicture (c : EuclideanSpace ℝ (Fin 3) → M) (δ ρ : ℝ) (b : Fin n → ℝ × ℝ → M)
    (ι : Fin 2 → Fin n) (τ κ e : Fin 2 → ℝ) (q d : Fin 2 → ℝ → ℂ) : Prop where
  /-- The windows are run through with non-zero speed. -/
  speed : ∀ k, κ k ≠ 0
  /-- The parameter across a strip is that of the band up to sign. -/
  side : ∀ k, |e k| = 1
  /-- The strips lie in the cylinder. -/
  inside : ∀ k, ∀ y ∈ Icc (-δ) δ, ‖q k y‖ + ‖d k y‖ ≤ ρ
  /-- The centre lines of the two strips are different. -/
  apart : ∀ y ∈ Icc (-δ) δ, q 0 y ≠ q 1 y
  /-- The strips are lengthwise windows of bands. -/
  window : ∀ k, ∀ y ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
    b (ι k) (τ k + κ k * y, e k * s) = c (pt y (q k y + s * d k y))
  /-- The bands meet the image of the cylinder in the image of the strips. -/
  inter : bandSet b ∩ c '' cyl (Icc (-δ) δ) ρ =
    c '' ((⋃ k, strip (q k) (d k)) ∩ slab (Icc (-δ) δ))

namespace IsPairPicture

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The points of the strips lie in the cylinder. -/
theorem pt_mem_cyl (h : IsPairPicture c δ ρ b ι τ κ e q d) (k : Fin 2) {y : ℝ}
    (hy : y ∈ Icc (-δ) δ) {s : ℝ} (hs : |s| ≤ 1) :
    pt y (q k y + s * d k y) ∈ cyl (Icc (-δ) δ) ρ := by
  refine ⟨hy, ?_⟩
  have h1 : ‖(s : ℂ) * d k y‖ ≤ ‖d k y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hs
  have h2 := norm_add_le (q k y) ((s : ℂ) * d k y)
  rw [cx_pt]
  linarith [h.inside k y hy]

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The strips over the heights of the cylinder lie in the cylinder. -/
theorem strips_subset_cyl (h : IsPairPicture c δ ρ b ι τ κ e q d) :
    (⋃ k, strip (q k) (d k)) ∩ slab (Icc (-δ) δ) ⊆ cyl (Icc (-δ) δ) ρ := by
  rintro p ⟨hp, hJ⟩
  obtain ⟨k, s, hs, hsp⟩ := mem_iUnion.1 hp
  have := h.pt_mem_cyl k hJ hs
  rwa [← hsp, pt_cx] at this

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The core of a window: the centre line of the strip. -/
theorem window_core (h : IsPairPicture c δ ρ b ι τ κ e q d) (k : Fin 2) {y : ℝ}
    (hy : y ∈ Icc (-δ) δ) : b (ι k) (τ k + κ k * y, 0) = c (pt y (q k y)) := by
  have := h.window k y hy 0 ⟨by norm_num, by norm_num⟩
  simpa using this

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The window in the parameter of the band across: the point of the band with the parameter
`t` across is the point of the strip with the parameter `e k * t`. -/
theorem window' (h : IsPairPicture c δ ρ b ι τ κ e q d) (k : Fin 2) {y : ℝ}
    (hy : y ∈ Icc (-δ) δ) {t : ℝ} (ht : |t| ≤ 1) :
    b (ι k) (τ k + κ k * y, t) = c (pt y (q k y + (e k * t : ℝ) * d k y)) := by
  have he : e k * e k = 1 := by
    have := h.side k
    rw [← abs_mul_abs_self, this, one_mul]
  have h1 : |e k * t| ≤ 1 := by rw [abs_mul, h.side k, one_mul]; exact ht
  have := h.window k y hy (e k * t) (abs_le.1 h1)
  rwa [← mul_assoc, he, one_mul] at this

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The points of the centre lines lie in the cylinder. -/
theorem centre_mem_cyl (h : IsPairPicture c δ ρ b ι τ κ e q d) (k : Fin 2) {y : ℝ}
    (hy : y ∈ Icc (-δ) δ) : pt y (q k y) ∈ cyl (Icc (-δ) δ) ρ := by
  have := h.pt_mem_cyl k hy (s := 0) (by simp)
  simpa using this

/-- A window is shorter than a full turn of its band. -/
theorem two_mul_mul_abs_lt_one (h : IsPairPicture c δ ρ b ι τ κ e q d) (hb : IsBandFamily IM b)
    (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z) (hδ : 0 < δ) (k : Fin 2) :
    2 * δ * |κ k| < 1 := by
  by_contra hcon
  have hcon' : 1 ≤ 2 * δ * |κ k| := not_lt.1 hcon
  have hκ : 0 < |κ k| := abs_pos.2 (h.speed k)
  have hy : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hy' : -δ + 1 / |κ k| ∈ Icc (-δ) δ := by
    have h1 : 1 / |κ k| ≤ 2 * δ := by
      rw [div_le_iff₀ hκ]
      exact hcon'
    have h2 : 0 < 1 / |κ k| := one_div_pos.2 hκ
    exact ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, κ k * (1 / |κ k|) = m := by
    rcases abs_cases (κ k) with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine ⟨1, ?_⟩
      rw [h1, mul_one_div, div_self (h.speed k)]
      norm_num
    · refine ⟨-1, ?_⟩
      rw [h1, mul_one_div, div_neg, div_self (h.speed k)]
      norm_num
  have e1 := h.window_core k hy
  have e2 := h.window_core k hy'
  have e3 : b (ι k) (τ k + κ k * (-δ + 1 / |κ k|), 0) = b (ι k) (τ k + κ k * -δ, 0) := by
    have e4 : τ k + κ k * (-δ + 1 / |κ k|) = τ k + κ k * -δ + m := by
      rw [mul_add, hm]
      ring
    rw [e4]
    exact apply_add_int_of_periodic (hb.2.1 (ι k)) m _ _
  rw [e1, e2] at e3
  have e5 := hc.injOn (hZ (h.centre_mem_cyl k hy')) (hZ (h.centre_mem_cyl k hy)) e3
  have e6 : -δ + 1 / |κ k| = -δ := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e5
    simpa using this
  have : 0 < 1 / |κ k| := one_div_pos.2 hκ
  linarith

/-- If the two strips are windows of one band, no point of the first window is a point of the
second one. -/
theorem add_mul_ne (h : IsPairPicture c δ ρ b ι τ κ e q d) (hb : IsBandFamily IM b)
    (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z) (hι : ι 0 = ι 1) {y y' : ℝ}
    (hy : y ∈ Icc (-δ) δ) (hy' : y' ∈ Icc (-δ) δ) (m : ℤ) :
    τ 0 + κ 0 * y ≠ τ 1 + κ 1 * y' + m := by
  intro heq
  have e1 := h.window_core 0 hy
  have e2 := h.window_core 1 hy'
  have e3 : b (ι 0) (τ 0 + κ 0 * y, 0) = b (ι 1) (τ 1 + κ 1 * y', 0) := by
    rw [heq, hι]
    exact apply_add_int_of_periodic (hb.2.1 (ι 1)) m _ _
  rw [e1, e2] at e3
  have e4 := hc.injOn (hZ (h.centre_mem_cyl 0 hy)) (hZ (h.centre_mem_cyl 1 hy')) e3
  have h0 : y = y' := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e4
    simpa using this
  have h1 : q 0 y = q 1 y' := by
    have := congrArg cx e4
    simpa using this
  subst h0
  exact h.apart y hy h1

end IsPairPicture

/-! ### The width profile of a window -/

/-- The periodic function which is `1 - r y` at the point `τ + κ * y` of the window, for the
heights `y` with `|κ * y| < 1/2`. -/
def bumpProfile (r : ℝ → ℝ) (τ κ x : ℝ) : ℝ :=
  1 - r ((x - τ - round (x - τ)) / κ)

/-- The width profile of a window has period `1`. -/
theorem bumpProfile_add_one (r : ℝ → ℝ) (τ κ x : ℝ) :
    bumpProfile r τ κ (x + 1) = bumpProfile r τ κ x := by
  unfold bumpProfile
  have h1 : x + 1 - τ = x - τ + 1 := by ring
  rw [h1, round_add_one]
  push_cast
  congr 3
  ring

/-- The width profile of a window is smooth when `r` is smooth and equal to `1` outside a window of
half-length `δ'` shorter than half a period. -/
theorem contDiff_bumpProfile {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (τ : ℝ) {κ δ' : ℝ} (hκ : κ ≠ 0)
    (hrδ : ∀ y, δ' ≤ |y| → r y = 1) (ha : δ' * |κ| < 1 / 2) :
    ContDiff ℝ ∞ (bumpProfile r τ κ) := by
  have hκ' : 0 < |κ| := abs_pos.2 hκ
  have hg : ContDiff ℝ ∞ fun x : ℝ => 1 - r (x / κ) :=
    contDiff_const.sub (hr.comp (contDiff_id.div_const κ))
  have hzero : ∀ x : ℝ, δ' * |κ| ≤ |x| → 1 - r (x / κ) = 0 := fun x hx => by
    rw [hrδ (x / κ) (by rw [abs_div, le_div_iff₀ hκ']; exact hx), sub_self]
  have hper : ∀ x : ℝ, δ' * |κ| ≤ x → x ≤ 1 - δ' * |κ| →
      1 - r ((x - 1) / κ) = 1 - r (x / κ) := fun x h1 h2 => by
    have h3 : δ' * |κ| ≤ |x - 1| := by
      rw [abs_sub_comm]
      have h4 : δ' * |κ| ≤ 1 - x := by linarith
      exact h4.trans (le_abs_self _)
    rw [hzero x (h1.trans (le_abs_self x)), hzero (x - 1) h3]
  have h := Real.contDiff_comp_sub_round hg ha hper
  exact h.comp (contDiff_id.sub contDiff_const)

/-- The value of the width profile at the point `τ + κ * y` of the window is `1 - r y`. -/
theorem bumpProfile_window (r : ℝ → ℝ) (τ : ℝ) {κ y : ℝ} (hκ : κ ≠ 0) (hy : |κ * y| < 1 / 2) :
    bumpProfile r τ κ (τ + κ * y) = 1 - r y := by
  have h0 : round (κ * y) = 0 := by
    rw [round_eq_zero_iff]
    exact ⟨by linarith [(abs_lt.1 hy).1], (abs_lt.1 hy).2⟩
  unfold bumpProfile
  rw [add_sub_cancel_left, h0, Int.cast_zero, sub_zero, mul_div_cancel_left₀ y hκ]

/-- The width profile vanishes off the translates of the window: where it is not zero the point is
`τ + κ * y + m` with `|y| < δ'` and `m` an integer. -/
theorem exists_of_bumpProfile_ne_zero {r : ℝ → ℝ} {τ κ δ' x : ℝ} (hκ : κ ≠ 0)
    (hrδ : ∀ y, δ' ≤ |y| → r y = 1) (hx : bumpProfile r τ κ x ≠ 0) :
    ∃ y : ℝ, |y| < δ' ∧ ∃ m : ℤ, x = τ + κ * y + m := by
  refine ⟨(x - τ - round (x - τ)) / κ, not_le.1 fun hle => hx ?_, round (x - τ), ?_⟩
  · unfold bumpProfile
    rw [hrδ _ hle, sub_self]
  · rw [mul_div_cancel₀ _ hκ]
    ring

/-- The width profile is non-negative when `r ≤ 1`. -/
theorem bumpProfile_nonneg {r : ℝ → ℝ} (hr1 : ∀ y, r y ≤ 1) (τ κ x : ℝ) :
    0 ≤ bumpProfile r τ κ x :=
  sub_nonneg.2 (hr1 _)

/-- The width profile is less than `1` when `r` is positive. -/
theorem bumpProfile_lt_one {r : ℝ → ℝ} (hr0 : ∀ y, 0 < r y) (τ κ x : ℝ) :
    bumpProfile r τ κ x < 1 :=
  sub_lt_self _ (hr0 _)

/-- **Thinning the strips of a pair.**  Let the family of bands `b` cross the chart in a pair of
strips and let `r` be a smooth function with values in `(0, 1]` which is `1` for `δ' ≤ |y|`,
where `δ' < δ`.  Then there are smooth widths `π i` of period `1` with values in `(0, 1]` such
that the bands run through with these widths (`Skein.taperBand`) cross the chart in the pair of
strips with the same centre lines and the half-width vectors multiplied by `r`, with the same
windows; and `π i s = 1` at every point `b i (s, t)` of the bands outside the image of the
cylinder of half-length `δ'`. -/
theorem IsPairPicture.exists_taper (h : IsPairPicture c δ ρ b ι τ κ e q d)
    (hb : IsBandFamily IM b) (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z)
    (hδ : 0 < δ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ y, 0 < r y) (hr1 : ∀ y, r y ≤ 1)
    {δ' : ℝ} (hδ' : δ' < δ) (hrδ : ∀ y, δ' ≤ |y| → r y = 1) :
    ∃ π : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (π i)) ∧ (∀ i x, π i (x + 1) = π i x) ∧
      (∀ i x, 0 < π i x) ∧ (∀ i x, π i x ≤ 1) ∧
      IsPairPicture c δ ρ (taperBand π b) ι τ κ e q (fun k y => (r y : ℂ) * d k y) ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ c '' cyl (Icc (-δ') δ') ρ → π i s = 1 := by
  classical
  have hκpos : ∀ k, 0 < |κ k| := fun k => abs_pos.2 (h.speed k)
  have hshort : ∀ k, δ' * |κ k| < 1 / 2 := fun k => by
    have h1 := h.two_mul_mul_abs_lt_one hb hc hZ hδ k
    nlinarith [hκpos k]
  have hwin : ∀ k, ∀ y ∈ Icc (-δ) δ, |κ k * y| < 1 / 2 := fun k y hy => by
    have h1 := h.two_mul_mul_abs_lt_one hb hc hZ hδ k
    have h2 : |y| ≤ δ := abs_le.2 hy
    rw [abs_mul]
    nlinarith [hκpos k]
  have hBs : ∀ k, ContDiff ℝ ∞ (bumpProfile r (τ k) (κ k)) := fun k =>
    contDiff_bumpProfile hr (τ k) (h.speed k) hrδ (hshort k)
  have hB0 : ∀ k x, 0 ≤ bumpProfile r (τ k) (κ k) x := fun k x => bumpProfile_nonneg hr1 _ _ _
  have hB1 : ∀ k x, bumpProfile r (τ k) (κ k) x < 1 := fun k x => bumpProfile_lt_one hr0 _ _ _
  have hBw : ∀ k, ∀ y ∈ Icc (-δ) δ, bumpProfile r (τ k) (κ k) (τ k + κ k * y) = 1 - r y :=
    fun k y hy => bumpProfile_window r (τ k) (h.speed k) (hwin k y hy)
  have hBne : ∀ k x, bumpProfile r (τ k) (κ k) x ≠ 0 →
      ∃ y : ℝ, |y| < δ' ∧ ∃ m : ℤ, x = τ k + κ k * y + m := fun k x hx =>
    exists_of_bumpProfile_ne_zero (h.speed k) hrδ hx
  have hmem : ∀ y : ℝ, |y| < δ' → y ∈ Icc (-δ) δ := fun y hy =>
    ⟨by linarith [(abs_lt.1 hy).1], by linarith [(abs_lt.1 hy).2]⟩
  have hcross01 : ι 0 = ι 1 → ∀ y ∈ Icc (-δ) δ,
      bumpProfile r (τ 1) (κ 1) (τ 0 + κ 0 * y) = 0 := by
    intro hι y hy
    by_contra hne
    obtain ⟨y', hy', m, hm⟩ := hBne 1 _ hne
    exact h.add_mul_ne hb hc hZ hι hy (hmem y' hy') m hm
  have hcross10 : ι 0 = ι 1 → ∀ y ∈ Icc (-δ) δ,
      bumpProfile r (τ 0) (κ 0) (τ 1 + κ 1 * y) = 0 := by
    intro hι y hy
    by_contra hne
    obtain ⟨y', hy', m, hm⟩ := hBne 0 _ hne
    refine h.add_mul_ne hb hc hZ hι (hmem y' hy') hy (-m) ?_
    push_cast
    linarith
  have hboth : ι 0 = ι 1 → ∀ x, bumpProfile r (τ 0) (κ 0) x ≠ 0 →
      bumpProfile r (τ 1) (κ 1) x = 0 := by
    intro hι x h0
    obtain ⟨y, hy, m, hm⟩ := hBne 0 x h0
    by_contra h1
    obtain ⟨y', hy', m', hm'⟩ := hBne 1 x h1
    refine h.add_mul_ne hb hc hZ hι (hmem y hy) (hmem y' hy') (m' - m) ?_
    push_cast
    linarith
  set π : Fin n → ℝ → ℝ := fun i x =>
    1 - (if i = ι 0 then bumpProfile r (τ 0) (κ 0) x else 0) -
      (if i = ι 1 then bumpProfile r (τ 1) (κ 1) x else 0) with hπ
  have hπper : ∀ i x, π i (x + 1) = π i x := fun i x => by
    simp only [hπ, bumpProfile_add_one]
  have hπpos : ∀ i x, 0 < π i x := fun i x => by
    simp only [hπ]
    by_cases h0 : i = ι 0 <;> by_cases h1 : i = ι 1
    · rw [if_pos h0, if_pos h1]
      by_cases hz : bumpProfile r (τ 0) (κ 0) x = 0
      · rw [hz]
        linarith [hB1 1 x]
      · rw [hboth (h0.symm.trans h1) x hz]
        linarith [hB1 0 x]
    · rw [if_pos h0, if_neg h1]
      linarith [hB1 0 x]
    · rw [if_neg h0, if_pos h1]
      linarith [hB1 1 x]
    · rw [if_neg h0, if_neg h1]
      norm_num
  have hπle : ∀ i x, π i x ≤ 1 := fun i x => by
    simp only [hπ]
    have h0 : 0 ≤ (if i = ι 0 then bumpProfile r (τ 0) (κ 0) x else 0) := by
      split_ifs
      · exact hB0 0 x
      · exact le_rfl
    have h1 : 0 ≤ (if i = ι 1 then bumpProfile r (τ 1) (κ 1) x else 0) := by
      split_ifs
      · exact hB0 1 x
      · exact le_rfl
    linarith
  have hπs : ∀ i, ContDiff ℝ ∞ (π i) := fun i => by
    have h0 : ContDiff ℝ ∞ fun x => if i = ι 0 then bumpProfile r (τ 0) (κ 0) x else 0 := by
      by_cases h0 : i = ι 0
      · simp only [if_pos h0]
        exact hBs 0
      · simp only [if_neg h0]
        exact contDiff_const
    have h1 : ContDiff ℝ ∞ fun x => if i = ι 1 then bumpProfile r (τ 1) (κ 1) x else 0 := by
      by_cases h1 : i = ι 1
      · simp only [if_pos h1]
        exact hBs 1
      · simp only [if_neg h1]
        exact contDiff_const
    exact (contDiff_const.sub h0).sub h1
  -- the widths on the windows
  have hπw : ∀ k, ∀ y ∈ Icc (-δ) δ, π (ι k) (τ k + κ k * y) = r y := by
    intro k y hy
    simp only [hπ]
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with hk | hk
    · rw [hk, if_pos rfl, hBw 0 y hy]
      by_cases h1 : ι 0 = ι 1
      · rw [if_pos h1, hcross01 h1 y hy]
        ring
      · rw [if_neg h1]
        ring
    · rw [hk, if_pos rfl, hBw 1 y hy]
      by_cases h1 : ι 1 = ι 0
      · rw [if_pos h1, hcross10 h1.symm y hy]
        ring
      · rw [if_neg h1]
        ring
  have hπint : ∀ i s (m : ℤ), π i (s + m) = π i s := fun i s m => by
    have hp := (show Function.Periodic (π i) 1 from hπper i).int_mul m s
    rwa [mul_one] at hp
  have he : ∀ k, e k * e k = 1 := fun k => by
    rw [← abs_mul_abs_self, h.side k, one_mul]
  have hrabs : ∀ y, |r y| ≤ 1 := fun y => by
    rw [abs_of_pos (hr0 y)]
    exact hr1 y
  -- the new windows
  have hwindow : ∀ k, ∀ y ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      taperBand π b (ι k) (τ k + κ k * y, e k * s) =
        c (pt y (q k y + s * ((r y : ℂ) * d k y))) := by
    intro k y hy s hs
    have hs' : r y * s ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.1
      rw [abs_mul]
      exact mul_le_one₀ (hrabs y) (abs_nonneg s) (abs_le.2 hs)
    rw [taperBand_apply, hπw k y hy, show r y * (e k * s) = e k * (r y * s) by ring,
      h.window k y hy _ hs']
    congr 2
    push_cast
    ring
  have hinside : ∀ k, ∀ y ∈ Icc (-δ) δ, ‖q k y‖ + ‖(r y : ℂ) * d k y‖ ≤ ρ := by
    intro k y hy
    have h1 : ‖(r y : ℂ) * d k y‖ ≤ ‖d k y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hrabs y)
    linarith [h.inside k y hy]
  refine ⟨π, hπs, hπper, hπpos, hπle, ⟨h.speed, h.side, hinside, h.apart, hwindow, ?_⟩, ?_⟩
  · -- the picture
    ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      have habs : |π i s * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos (hπpos i s)]
        exact (mul_le_of_le_one_right (hπpos i s).le ht).trans (hπle i s)
      have hx' : b i (s, π i s * t) ∈ bandSet b ∩ c '' cyl (Icc (-δ) δ) ρ :=
        ⟨⟨i, s, π i s * t, habs, rfl⟩, hx⟩
      rw [h.inter] at hx'
      obtain ⟨p, ⟨hp, hJ⟩, hpx⟩ := hx'
      obtain ⟨k, s', hs', hsp⟩ := mem_iUnion.1 hp
      have hpe : p = pt (p 0) (q k (p 0) + s' * d k (p 0)) := by
        rw [← hsp, pt_cx]
      have hw := h.window k (p 0) hJ s' (abs_le.1 hs')
      rw [← hpe, hpx] at hw
      have hes : |e k * s'| ≤ 1 := by rw [abs_mul, h.side k, one_mul]; exact hs'
      obtain ⟨hik, hts, m, hm⟩ := hb.2.2.2.1 i (ι k) s (π i s * t) _ (e k * s') habs hes hw.symm
      have hπs' : π i s = r (p 0) := by
        rw [hik, ← hπw k (p 0) hJ, hm, hπint]
      have hs'' : s' = e k * (r (p 0) * t) := by
        rw [← hπs', hts, ← mul_assoc, he k, one_mul]
      refine ⟨p, ⟨mem_iUnion.2 ⟨k, e k * t, by rw [abs_mul, h.side k, one_mul]; exact ht, ?_⟩,
        hJ⟩, hpx⟩
      rw [hsp, hs'']
      push_cast
      ring
    · rintro ⟨p, ⟨hp, hJ⟩, rfl⟩
      obtain ⟨k, s, hs, hsp⟩ := mem_iUnion.1 hp
      have hpe : p = pt (p 0) (q k (p 0) + s * ((r (p 0) : ℂ) * d k (p 0))) := by
        rw [← hsp, pt_cx]
      have hw := hwindow k (p 0) hJ s (abs_le.1 hs)
      rw [← hpe] at hw
      refine ⟨⟨ι k, τ k + κ k * p 0, e k * s, by rw [abs_mul, h.side k, one_mul]; exact hs, hw⟩,
        p, ⟨hJ, ?_⟩, rfl⟩
      have h1 : ‖(s : ℂ) * ((r (p 0) : ℂ) * d k (p 0))‖ ≤ ‖(r (p 0) : ℂ) * d k (p 0)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hs
      have h2 := norm_add_le (q k (p 0)) ((s : ℂ) * ((r (p 0) : ℂ) * d k (p 0)))
      rw [hsp]
      linarith [hinside k (p 0) hJ]
  · -- the widths are `1` off the thin part
    intro i s t ht hout
    by_contra hne
    have hex : ∃ k, i = ι k ∧ bumpProfile r (τ k) (κ k) s ≠ 0 := by
      by_contra hno
      apply hne
      have h0 : (if i = ι 0 then bumpProfile r (τ 0) (κ 0) s else 0) = 0 := by
        split_ifs with h0
        · exact not_not.1 fun hB => hno ⟨0, h0, hB⟩
        · rfl
      have h1 : (if i = ι 1 then bumpProfile r (τ 1) (κ 1) s else 0) = 0 := by
        split_ifs with h1
        · exact not_not.1 fun hB => hno ⟨1, h1, hB⟩
        · rfl
      simp only [hπ, h0, h1]
      ring
    obtain ⟨k, hik, hB⟩ := hex
    obtain ⟨y, hy, m, hm⟩ := hBne k s hB
    apply hout
    have hper : b i (s, t) = b (ι k) (τ k + κ k * y, t) := by
      rw [hik, hm]
      exact apply_add_int_of_periodic (hb.2.1 (ι k)) m _ _
    rw [hper, h.window' k (hmem y hy) ht]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show y ∈ Icc (-δ') δ'
      exact ⟨(abs_lt.1 hy).1.le, (abs_lt.1 hy).2.le⟩
    · exact (h.pt_mem_cyl k (hmem y hy) (s := e k * t)
        (by rw [abs_mul, h.side k, one_mul]; exact ht)).2

/-! ### Moving the strips of a pair -/

namespace IsPairPicture

variable {w₁ w₂ : ℝ} {q₀ d₀ : Fin 2 → ℝ → ℂ} {φ : Fin 2 → ℝ → ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The bands meet the image of the chart in the image of the strips and of the part outside
the cylinder. -/
theorem inter_image (h : IsPairPicture c δ ρ b ι τ κ e q₀ d₀) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z) :
    bandSet b ∩ c '' Z = c '' (({p | p ∈ Z ∧ c p ∈ bandSet b} \ cyl (Icc (-δ) δ) ρ) ∪
      (⋃ k, strip (q₀ k) (d₀ k)) ∩ slab (Icc (-δ) δ)) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    by_cases hcyl : p ∈ cyl (Icc (-δ) δ) ρ
    · have hx' : c p ∈ bandSet b ∩ c '' cyl (Icc (-δ) δ) ρ := ⟨hx, p, hcyl, rfl⟩
      rw [h.inter] at hx'
      obtain ⟨p', hp', hpp⟩ := hx'
      exact ⟨p', Or.inr hp', hpp⟩
    · exact ⟨p, Or.inl ⟨⟨hp, hx⟩, hcyl⟩, rfl⟩
  · rintro ⟨p, ⟨⟨hpZ, hpb⟩, -⟩ | hp, rfl⟩
    · exact ⟨hpb, p, hpZ, rfl⟩
    · have hx' : c p ∈ bandSet b ∩ c '' cyl (Icc (-δ) δ) ρ := by
        rw [h.inter]
        exact ⟨p, hp, rfl⟩
      exact ⟨hx'.1, p, hZ (h.strips_subset_cyl hp), rfl⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The part of the picture outside the cylinder is away from the tubes of a strip move. -/
theorem lt_norm_of_notMem_cyl {q : Fin 2 → ℝ → ℂ}
    (hm : IsStripMove (Icc (-δ) δ) ρ w₁ w₂ q₀ d₀ q φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ cyl (Icc (-δ) δ) ρ) (hJ : p 0 ∈ Icc (-δ) δ) (k : Fin 2) :
    w₂ < ‖cx p - q₀ k (p 0)‖ := by
  have h1 : ρ < ‖cx p‖ := not_le.1 fun hle => hp ⟨hJ, hle⟩
  have h2 := hm.inside₀ k _ hJ
  have h3 : ‖cx p‖ ≤ ‖cx p - q₀ k (p 0)‖ + ‖q₀ k (p 0)‖ := by
    have := norm_add_le (cx p - q₀ k (p 0)) (q₀ k (p 0))
    rwa [sub_add_cancel] at this
  linarith

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The moved strips of a strip move lie in the cylinder. -/
theorem moved_subset_cyl {q : Fin 2 → ℝ → ℂ}
    (hm : IsStripMove (Icc (-δ) δ) ρ w₁ w₂ q₀ d₀ q φ) {p : EuclideanSpace ℝ (Fin 3)}
    {k : Fin 2} (hp : p ∈ IsStripMove.moved d₀ q φ k) (hJ : p 0 ∈ Icc (-δ) δ) :
    p ∈ cyl (Icc (-δ) δ) ρ := by
  obtain ⟨t, ht, htp⟩ := hp
  refine ⟨hJ, ?_⟩
  have h1 : ‖(t : ℂ) * (exp (φ k (p 0) * I) * d₀ k (p 0))‖ ≤ ‖d₀ k (p 0)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have h2 := norm_add_le (q k (p 0)) ((t : ℂ) * (exp (φ k (p 0) * I) * d₀ k (p 0)))
  rw [htp]
  linarith [hm.inside k _ hJ, hm.width k _ hJ, hm.lt]

/-- Outside the image of the cylinder the chart map of a strip move is the identity. -/
theorem chartMap_stripMap_of_notMem {q : Fin 2 → ℝ → ℂ}
    (hm : IsStripMove (Icc (-δ) δ) ρ w₁ w₂ q₀ d₀ q φ) (hc : IsChartOn IM c c' Z) {x : M}
    (hx : x ∉ c '' cyl (Icc (-δ) δ) ρ) : chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) x = x :=
  hc.chartMap_eq_self (fun _ hp => hm.stripMap_of_notMem_cyl hp) hx

/-- A strip move to the old centre lines with trivial angles changes nothing. -/
theorem chartMap_stripMap_self (hc : IsChartOn IM c c' Z) {q : Fin 2 → ℝ → ℂ}
    (hq : ∀ k y, q k y = q₀ k y) (hφ : ∀ k y, exp (φ k y * I) = 1) (x : M) :
    chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) x = x := by
  by_cases hx : x ∈ c '' Z
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [hc.chartMap_apply _ hp, stripMap_eq_self fun k => Or.inr ⟨hq k _, hφ k _⟩]
  · exact IsChartOn.chartMap_of_notMem _ hx

/-- The chart map of a strip move does not change the bands outside the image of the
cylinder. -/
theorem bandSet_chartMap_stripMap_diff {q : Fin 2 → ℝ → ℂ}
    (hm : IsStripMove (Icc (-δ) δ) ρ w₁ w₂ q₀ d₀ q φ) (hc : IsChartOn IM c c' Z)
    (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z) (b : Fin n → ℝ × ℝ → M) :
    bandSet (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p)) \
        c '' cyl (Icc (-δ) δ) ρ = bandSet b \ c '' cyl (Icc (-δ) δ) ρ := by
  rw [bandSet_comp]
  ext x
  constructor
  · rintro ⟨⟨x₀, hx₀, rfl⟩, hx⟩
    have hx₀' : x₀ ∉ c '' cyl (Icc (-δ) δ) ρ := by
      rintro ⟨p, hp, rfl⟩
      rw [hc.chartMap_apply _ (hZ hp)] at hx
      exact hx ⟨_, hm.stripMap_mem_cyl hp, rfl⟩
    rw [chartMap_stripMap_of_notMem hm hc hx₀'] at hx ⊢
    exact ⟨hx₀, hx⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx, chartMap_stripMap_of_notMem hm hc hx'⟩, hx'⟩

/-- **Moving the strips of a pair.**  If the family of bands `b` crosses the chart in the pair
of strips with the data `q₀`, `d₀`, and `q`, `φ` are the data of a strip move, then the bands
composed with the chart map of `stripMap` form a family of bands, which crosses the chart in
the pair of moved strips, with the same windows. -/
theorem chartMap_stripMap [T2Space M] (h : IsPairPicture c δ ρ b ι τ κ e q₀ d₀)
    (hb : IsBandFamily IM b) (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z)
    {q : Fin 2 → ℝ → ℂ} (hm : IsStripMove (Icc (-δ) δ) ρ w₁ w₂ q₀ d₀ q φ)
    (hq₀ : ∀ k, ContDiff ℝ ∞ (q₀ k)) (hq : ∀ k, ContDiff ℝ ∞ (q k))
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) :
    IsBandFamily IM (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p)) ∧
      IsPairPicture c δ ρ (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p)) ι τ κ e q
        fun k y => exp (φ k y * I) * d₀ k y := by
  have key := hm.isBandFamily_chartMap hc hZ hq₀ hq hφ hb (h.inter_image hZ)
    (fun p hp => hp.1.1) (fun p hp hJ k => lt_norm_of_notMem_cyl hm hp.2 hJ k)
    (fun p hp hJ k hmv => hp.2 (moved_subset_cyl hm hmv hJ))
  have hinside : ∀ k, ∀ y ∈ Icc (-δ) δ, ‖q k y‖ + ‖exp (φ k y * I) * d₀ k y‖ ≤ ρ := by
    intro k y hy
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith [hm.inside k y hy, hm.width k y hy, hm.lt]
  refine ⟨key.1, ⟨h.speed, h.side, hinside, fun y hy heq => ?_, fun k y hy s hs => ?_, ?_⟩⟩
  · have h1 := hm.sep 0 1 (by decide) y hy
    rw [heq, sub_self, norm_zero] at h1
    linarith [norm_nonneg (d₀ 0 y), norm_nonneg (d₀ 1 y)]
  · rw [h.window k y hy s hs]
    exact hm.chartMap_strip hc hZ k hy (abs_le.2 hs)
  · rw [key.2]
    ext x
    constructor
    · rintro ⟨⟨hx, hxZ⟩ | ⟨p, hp | hp, rfl⟩, p₀, hp₀, hpe⟩
      · exact absurd ⟨p₀, hZ hp₀, hpe⟩ hxZ
      · have := hc.injOn (hZ hp₀) hp.1.1 hpe
        exact absurd (this ▸ hp₀) hp.2
      · exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Or.inr ⟨p, Or.inr hp, rfl⟩, p, ?_, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp.1
      exact moved_subset_cyl hm hk hp.2

/-- **An isotopy of bands from a family of strip moves of a pair.**  Let the family of bands
`b` cross the chart in the pair of strips with the data `q₀`, `d₀`, and let the data `q u`,
`φ u` depend smoothly on the parameter `u`, jointly with the height, and be the data of a strip
move for every `u` in `[0, 1]`.  Then the framed links swept out by the bands composed with the
chart maps at the times `0` and `1` are joined by an isotopy of bands. -/
theorem bandIsotopic_stripMap [IsManifold IM ∞ M] [T2Space M]
    (h : IsPairPicture c δ ρ b ι τ κ e q₀ d₀)
    (hb : IsBandFamily IM b) (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z)
    {q : ℝ → Fin 2 → ℝ → ℂ} {φ : ℝ → Fin 2 → ℝ → ℝ} (hq₀ : ∀ k, ContDiff ℝ ∞ (q₀ k))
    (hq : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 k p.2)
    (hφ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 k p.2)
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, IsStripMove (Icc (-δ) δ) ρ w₁ w₂ q₀ d₀ (q u) (φ u))
    {L₀ L₁ : FramedLink IM M}
    (h0 : (L₀ : Set M) =
      bandSet fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ (q 0) (φ 0)) (b i p))
    (h1 : (L₁ : Set M) =
      bandSet fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ (q 1) (φ 1)) (b i p)) :
    L₀.BandIsotopic L₁ := by
  have hqu : ∀ u k, ContDiff ℝ ∞ (q u k) := fun u k =>
    (hq k).comp (contDiff_const.prodMk contDiff_id)
  have hφu : ∀ u k, ContDiff ℝ ∞ (φ u k) := fun u k =>
    (hφ k).comp (contDiff_const.prodMk contDiff_id)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hY : ∀ p ∈ {p | p ∈ Z ∧ c p ∈ bandSet b} \ cyl (Icc (-δ) δ) ρ, p 0 ∈ Icc (-δ) δ →
      ∀ k, w₂ < ‖cx p - q₀ k (p 0)‖ := fun p hp hJ k =>
    lt_norm_of_notMem_cyl (hm 0 h01) hp.2 hJ k
  have hYq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ {p | p ∈ Z ∧ c p ∈ bandSet b} \ cyl (Icc (-δ) δ) ρ,
      p 0 ∈ Icc (-δ) δ → ∀ k, p ∉ IsStripMove.moved d₀ (q u) (φ u) k := fun u hu p hp hJ k hmv =>
    hp.2 (moved_subset_cyl (hm u hu) hmv hJ)
  have key : ∀ u ∈ Icc (0 : ℝ) 1,
      bandSet (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ (q u) (φ u)) (b i p)) =
        (bandSet b \ c '' Z) ∪ c '' (({p | p ∈ Z ∧ c p ∈ bandSet b} \ cyl (Icc (-δ) δ) ρ) ∪
          (⋃ k, IsStripMove.moved d₀ (q u) (φ u) k) ∩ slab (Icc (-δ) δ)) := fun u hu =>
    ((hm u hu).isBandFamily_chartMap hc hZ hq₀ (hqu u) (hφu u) hb (h.inter_image hZ)
      (fun p hp => hp.1.1) hY (hYq u hu)).2
  exact bandIsotopic_of_isStripMove hc hZ hq₀ hq hφ hm
    (L := ⟨bandSet b, n, b, hb, rfl⟩) (h.inter_image hZ) (fun p hp => hp.1.1) hY hYq
    (h0.trans (key 0 h01)) (h1.trans (key 1 h11))

end IsPairPicture

end Skein.StripTube
