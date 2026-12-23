import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapThin

/-!
# A thin gap near the sutures

Below the height and at small values of the suture function the zeros of the suture function of a
thin gap are a graph over a part of `sutures × [0, c)` that is star shaped about level zero. So
this part has the Euler characteristic of the sutures and each of its points is joined in it to
the edge.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGapThin.hasEulerChar_gap_sutures`
* `Canon.Sutured.CutCollar.Bounds.IsGapThin.exists_mem_edge`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The arithmetic of the change of the band parameter with the level. -/
private theorem band_shift_le {m w D K q Δu dt : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hu : 0 ≤ Δu)
    (hdt : 0 ≤ dt) (hq1 : 2 * (q * K) ≤ m * w ^ 2 / 8) (hq2 : q * (3 * K + 4 * D) ≤ D)
    (h : m * Δu * (w ^ 2 / 4) ≤
      D * dt + q * (K * (Δu + dt)) + q * (K * (Δu + dt) + 4 * (D * dt))) :
    m * w ^ 2 * Δu ≤ 16 * D * dt := by
  linarith [mul_le_mul_of_nonneg_right hq1 hu, mul_le_mul_of_nonneg_right hq2 hdt,
    mul_nonneg (mul_nonneg hq0 hK) hdt]

/-- The arithmetic of the change of the gauge times the height with the level. -/
private theorem gauge_shift_le {m w D K δ Δu dt h : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hw : 0 < w)
    (hw1 : w ≤ 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hu : 0 ≤ Δu) (hdt : 0 ≤ dt)
    (hgraph : 16 * K * δ * (16 * D + 1) ≤ m * w ^ 8 * D)
    (hlin : m * w ^ 2 * Δu ≤ 16 * D * dt) (hh : h ≤ 2 * δ / w ^ 2) :
    h * (K * (Δu + dt)) ≤ w ^ 2 / 2 * (D * dt) := by
  refine (mul_le_mul_of_nonneg_right hh (mul_nonneg hK (add_nonneg hu hdt))).trans ?_
  have hmw : m * w ^ 2 ≤ 1 := mul_le_one₀ hm1 (sq_nonneg _) (pow_le_one₀ hw.le hw1)
  have hw86 : w ^ 8 ≤ w ^ 6 := pow_le_pow_of_le_one hw.le hw1 (by norm_num)
  have hΔle : m * w ^ 2 * (Δu + dt) ≤ (16 * D + 1) * dt := by
    linarith [mul_le_mul_of_nonneg_right hmw hdt]
  have h0 : 0 ≤ K * δ * (16 * D + 1) := by positivity
  have h2 : 4 * K * δ * (16 * D + 1) ≤ m * w ^ 6 * D := by
    have := mul_le_mul_of_nonneg_left hw86 (mul_nonneg hm.le hD)
    linarith
  refine le_of_mul_le_mul_left ?_ (show 0 < m * w ^ 4 by positivity)
  calc m * w ^ 4 * (2 * δ / w ^ 2 * (K * (Δu + dt)))
      = 2 * δ * K * (m * w ^ 2 * (Δu + dt)) := by field_simp
    _ ≤ 2 * δ * K * ((16 * D + 1) * dt) := mul_le_mul_of_nonneg_left hΔle (by positivity)
    _ = (4 * K * δ * (16 * D + 1)) * dt / 2 := by ring
    _ ≤ (m * w ^ 6 * D) * dt / 2 := by linarith [mul_le_mul_of_nonneg_right h2 hdt]
    _ = _ := by ring

/-- A line of the band lies in the window or misses it. -/
theorem band_mem_range_window_iff {a : P.sutures} (s s' : Ioo (-1 : ℝ) 1) :
    C.band (a, s) ∈ range C.window ↔ C.band (a, s') ∈ range C.window := by
  suffices h : ∀ {s} (s'), C.band (a, s) ∈ range C.window → C.band (a, s') ∈ range C.window from
    ⟨h s', h s⟩
  intro s s' hs
  rw [mem_range_window_iff, C.apply_band_eq hs, ← mem_range_window_iff]
  exact hs

namespace Bounds.IsGapThin

variable {C} {B : C.Bounds} {L c δ : ℝ} (hB : B.IsGapThin L c δ)
include hB

omit hB in
/-- The gauge is at most four. -/
theorem cutGauge_le_four (hφ : P.IsSheet φ) {z : N} (hz : 0 ≤ P.height z) :
    cutGauge φ z ≤ 4 := by
  have h := normSq_sub_one_eq (hφ.norm_eq_one z hz)
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hφ.norm_eq_one z hz).le)).1
  rw [cutGauge, h]
  linarith

/-- A zero below the height with a small suture function lies over the band. -/
theorem exists_band_form {z : N} (hz : z ∈ P.gapSurface φ δ) (hh : P.height z ≤ c)
    (hs : |P.sign z| ≤ 3 * C.margin / 8) :
    ∃ a u, ∃ t : Ioo (-1 : ℝ) 1, C.collar (C.band (a, u), t) = z ∧ 0 ≤ t.1 ∧
      |u.1| ≤ 3 / 8 ∧ P.sign z = C.margin * u := by
  have hm := C.margin_pos
  obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hz.1
    (by linarith [hB.height_lt_depth, hB.height_pos])
  have hx : |P.sign x.1| < C.margin := by
    by_contra hge
    rcases le_abs'.1 (not_lt.1 hge) with h | h
    · have := C.sign_collar_le x t h
      linarith [(abs_le.1 hs).1]
    · have := C.margin_le_sign_collar x t h
      linarith [(abs_le.1 hs).2]
  obtain ⟨⟨a, u⟩, rfl⟩ := C.mem_range_band x hx
  have ht : 0 ≤ t.1 := by
    have h := hz.1
    rw [C.height_collar] at h
    exact nonneg_of_mul_nonneg_right h C.depth_pos
  have e : P.sign (C.collar (C.band (a, u), t)) = C.margin * u := by
    rw [C.sign_collar_eq _ t hx, C.sign_band]
  refine ⟨a, u, t, rfl, ht, ?_, e⟩
  rw [e, abs_mul, abs_of_pos hm] at hs
  nlinarith

omit hB in
/-- On the band the suture function is linear along the collar as well. -/
theorem sign_collar_band {a : P.sutures} (u t : Ioo (-1 : ℝ) 1) :
    P.sign (C.collar (C.band (a, u), t)) = C.margin * u := by
  rw [C.sign_collar_eq _ t, C.sign_band]
  rw [C.sign_band, abs_mul, abs_of_pos C.margin_pos]
  exact mul_lt_of_lt_one_right C.margin_pos (abs_lt.2 ⟨u.2.1, u.2.2⟩)

/-- Off the window, of two zeros on the lines over one suture point the parameter of the band
moves at most linearly with the level, and the gauge times the height rises with the level. -/
theorem outside_compare (hφ : P.IsSheet φ) {a : P.sutures} {u u' t t' : Ioo (-1 : ℝ) 1}
    (hout : C.band (a, u) ∉ range C.window)
    (hz : C.collar (C.band (a, u), t) ∈ P.gapSurface φ δ) (ht : C.depth * t ≤ c)
    (ht' : 0 ≤ t'.1) (htt : t'.1 ≤ t.1) (h0 : P.gapSign φ δ (C.collar (C.band (a, u'), t')) = 0) :
    C.margin * C.width ^ 2 * |(u' : ℝ) - u| ≤ 16 * C.depth * (t - t') ∧
      cutGauge φ (C.collar (C.band (a, u'), t')) * (C.depth * t') ≤ δ := by
  have hw := C.width_pos
  have hm := C.margin_pos
  have hD := C.depth_pos
  have hδ := hB.width_pos
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  have hout' : C.band (a, u') ∉ range C.window :=
    fun h => hout ((C.band_mem_range_window_iff u u').2 h)
  obtain ⟨hhle, hσle⟩ := hB.outside_bounds hφ hout hz ht
  set z := C.collar (C.band (a, u), t)
  set z' := C.collar (C.band (a, u'), t')
  have hh : P.height z = C.depth * t := C.height_collar _ _
  have hh' : P.height z' = C.depth * t' := C.height_collar _ _
  have hz'0 : 0 ≤ P.height z' := hh' ▸ mul_nonneg hD.le ht'
  have hh'le : P.height z' ≤ P.height z := by
    rw [hh, hh']
    exact mul_le_mul_of_nonneg_left htt hD.le
  set q := 8 * δ / C.width ^ 4 with hq
  have hq0 : 0 ≤ q := by positivity
  have hhq : P.height z ≤ q := by
    rw [hh]
    refine hhle.trans ?_
    rw [hq, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hw.le C.width_lt_one.le (show 2 ≤ 4 by norm_num)) hδ.le
    linarith [mul_pos hδ (pow_pos hw 2)]
  set Δ := |(u' : ℝ) - u| + (t - t') with hΔdef
  have hdt : 0 ≤ (t : ℝ) - t' := sub_nonneg.2 htt
  have hmove : ∀ {f : N → ℝ},
      (∀ s s' r, |f (C.collar (C.band (a, s), r)) - f (C.collar (C.band (a, s'), r))| ≤
        B.speed * |(s : ℝ) - s'|) →
      (∀ x r r', |f (C.collar (x, r)) - f (C.collar (x, r'))| ≤ B.speed * |(r : ℝ) - r'|) →
      |f z' - f z| ≤ B.speed * Δ := fun {f} h1 h2 => by
    have e : B.speed * Δ = B.speed * |(u' : ℝ) - u| + B.speed * |(t' : ℝ) - t| := by
      rw [abs_sub_comm (t' : ℝ) t, abs_of_nonneg hdt, ← mul_add]
    rw [e]
    exact (abs_sub_le _ (f (C.collar (C.band (a, u), t'))) _).trans
      (add_le_add (h1 u' u t') (h2 _ t' t))
  have hdd := hmove (fun s s' r => B.gauge_band a s s' r) B.gauge_collar
  have hvv := hmove (f := fun y => (φ y).im) (fun s s' r => B.im_band a s s' r) B.im_collar
  have hd' : C.width ^ 2 / 2 ≤ cutGauge φ z' := C.gauge_collar _ t' hout' ht'
  have hd4 : cutGauge φ z ≤ 4 := cutGauge_le_four hφ hz.1
  have hd0 : 0 ≤ cutGauge φ z := Complex.normSq_nonneg _
  have hhc : P.height z' ≤ 1 / 2 := by linarith [hB.height_le_half, hh ▸ ht]
  have hA' : C.width ^ 2 / 4 ≤ cutGauge φ z' + δ - cutGauge φ z' * P.height z' := by
    linarith [mul_le_mul_of_nonneg_left hhc (show 0 ≤ cutGauge φ z' from Complex.normSq_nonneg _)]
  have hσ : P.sign z = C.margin * u := sign_collar_band u t
  have hσ' : P.sign z' = C.margin * u' := sign_collar_band u' t'
  have hi' : |(φ z').im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hφ.norm_eq_one z' hz'0).le
  have e0 := hz.2.2
  simp only [gapSign] at e0 h0
  have e : (P.sign z' - P.sign z) * (cutGauge φ z' + δ - cutGauge φ z' * P.height z') =
      (P.height z' - P.height z) * (φ z').im + P.height z * ((φ z').im - (φ z).im) -
        P.sign z * ((cutGauge φ z' - cutGauge φ z) * (1 - P.height z') -
          cutGauge φ z * (P.height z' - P.height z)) := by linear_combination h0 - e0
  have hdh : |P.height z' - P.height z| = C.depth * (t - t') := by
    rw [abs_of_nonpos (sub_nonpos.2 hh'le), hh, hh']
    ring
  have hΔ0 : 0 ≤ Δ := add_nonneg (abs_nonneg _) hdt
  have hmain : C.margin * |(u' : ℝ) - u| * (C.width ^ 2 / 4) ≤
      C.depth * (t - t') + q * (B.speed * Δ) +
        q * (B.speed * Δ + 4 * (C.depth * (t - t'))) := by
    have h1 : C.margin * |(u' : ℝ) - u| = |P.sign z' - P.sign z| := by
      rw [hσ, hσ', ← mul_sub, abs_mul, abs_of_pos hm]
    rw [h1]
    calc |P.sign z' - P.sign z| * (C.width ^ 2 / 4)
        ≤ |P.sign z' - P.sign z| * (cutGauge φ z' + δ - cutGauge φ z' * P.height z') :=
          mul_le_mul_of_nonneg_left hA' (abs_nonneg _)
      _ = |(P.height z' - P.height z) * (φ z').im + P.height z * ((φ z').im - (φ z).im) -
          P.sign z * ((cutGauge φ z' - cutGauge φ z) * (1 - P.height z') -
            cutGauge φ z * (P.height z' - P.height z))| := by
          rw [← e, abs_mul, abs_of_nonneg (le_trans (by positivity) hA')]
      _ ≤ _ := by
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, hdh]
            exact mul_le_of_le_one_right (mul_nonneg hD.le hdt) hi'
          · rw [abs_mul, abs_of_nonneg hz.1]
            exact mul_le_mul hhq hvv (abs_nonneg _) hq0
          · rw [abs_mul]
            refine mul_le_mul hσle ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hq0
            · rw [abs_mul]
              refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hdd
              rw [abs_le]
              constructor <;> linarith
            · rw [abs_mul, hdh, abs_of_nonneg hd0]
              exact mul_le_mul_of_nonneg_right hd4 (mul_nonneg hD.le hdt)
  have hq1 : 2 * (q * B.speed) ≤ C.margin * C.width ^ 2 / 8 := by
    have h := hB.width_lines
    rw [hq, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (pow_pos hw 4)]
    nlinarith
  have hq2 : q * (3 * B.speed + 4 * C.depth) ≤ C.depth := by
    rw [hq, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hw 4)]
    linarith [hB.width_depth]
  have hlin : C.margin * C.width ^ 2 * |(u' : ℝ) - u| ≤ 16 * C.depth * (t - t') :=
    band_shift_le hK.le hq0 (abs_nonneg _) hdt hq1 hq2 hmain
  refine ⟨hlin, ?_⟩
  have e2 : cutGauge φ z' * P.height z' - cutGauge φ z * P.height z =
      P.height z * (cutGauge φ z' - cutGauge φ z) - cutGauge φ z' * (C.depth * (t - t')) := by
    rw [hh, hh']
    ring
  have hg : P.height z * (B.speed * Δ) ≤ C.width ^ 2 / 2 * (C.depth * (t - t')) :=
    gauge_shift_le hm C.margin_le_one hw C.width_lt_one.le hK.le hδ.le hD.le (abs_nonneg _) hdt
      hB.width_graph hlin (hh ▸ hhle)
  rw [← hh']
  have h3 := hz.2.1
  have h4 := (abs_le.1 hdd).2
  linarith [mul_le_mul_of_nonneg_left h4 hz.1,
    mul_le_mul_of_nonneg_right hd' (mul_nonneg hD.le hdt)]

/-- Over a point of the sutures and a level there is at most one zero. -/
theorem band_unique (hφ : P.IsSheet φ) {a : P.sutures} {u u' t : Ioo (-1 : ℝ) 1}
    (hz : C.collar (C.band (a, u), t) ∈ P.gapSurface φ δ)
    (hz' : C.collar (C.band (a, u'), t) ∈ P.gapSurface φ δ) (ht : C.depth * t ≤ c) : u = u' := by
  have ht0 : 0 ≤ t.1 := nonneg_of_mul_nonneg_right (C.height_collar _ t ▸ hz.1) C.depth_pos
  by_cases hw : C.band (a, u) ∈ range C.window
  · have hu := C.apply_band_eq (s' := u') hw
    have e := hz.2.2
    have e' := hz'.2.2
    simp only [gapSign, cutGauge, C.height_collar, sign_collar_band,
      C.apply_collar_of_mem hw ht0,
      C.apply_collar_of_mem ((C.band_mem_range_window_iff u u').1 hw) ht0, hu] at e e'
    have hA := gapWeight_pos hB.width_pos hz.2.1
    simp only [cutGauge, C.height_collar, C.apply_collar_of_mem hw ht0] at hA
    refine Subtype.ext (mul_left_cancel₀ C.margin_pos.ne' (mul_right_cancel₀ hA.ne' ?_))
    linarith
  · have h := (hB.outside_compare hφ hw hz ht ht0 le_rfl hz'.2.2).1
    rw [sub_self, mul_zero] at h
    refine (Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))))).symm
    exact nonpos_of_mul_nonpos_right h (mul_pos C.margin_pos (pow_pos C.width_pos 2))

/-- Below a zero over a point of the sutures there are zeros at all lower levels. -/
theorem band_below (hφ : P.IsSheet φ) {a : P.sutures} {u t t' : Ioo (-1 : ℝ) 1}
    (hz : C.collar (C.band (a, u), t) ∈ P.gapSurface φ δ) (ht : C.depth * t ≤ c)
    (ht' : 0 ≤ t'.1) (htt : t'.1 ≤ t.1) (hu : |u.1| < 3 / 8) :
    ∃ u', |u'.1| < 3 / 8 ∧ C.collar (C.band (a, u'), t') ∈ P.gapSurface φ δ := by
  have hD := C.depth_pos
  have hm := C.margin_pos
  have hδ := hB.width_pos
  have hh' : ∀ x, 0 ≤ P.height (C.collar (x, t')) := fun x => C.height_nonneg x ht'
  by_cases hw : C.band (a, u) ∈ range C.window
  · set d := cutGauge φ (C.band (a, u)).1
    set v := (φ (C.band (a, u)).1).im
    have hd0 : 0 ≤ d := Complex.normSq_nonneg _
    have hval : ∀ (s : Ioo (-1 : ℝ) 1) {r : Ioo (-1 : ℝ) 1}, 0 ≤ r.1 →
        cutGauge φ (C.collar (C.band (a, s), r)) = d ∧
          (φ (C.collar (C.band (a, s), r))).im = v := fun s r hr => by
      have hs := (C.band_mem_range_window_iff u s).1 hw
      simp only [cutGauge, C.apply_collar_of_mem hs hr, C.apply_band_eq (s' := s) hw, d, v,
        and_self]
    obtain ⟨e1, e2⟩ := hval u (ht'.trans htt)
    have h1 := hz.2.1
    rw [C.height_collar, e1] at h1
    have hA := gapWeight_pos hδ hz.2.1
    rw [C.height_collar, e1] at hA
    have hmul : d * (C.depth * t') ≤ d * (C.depth * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htt hD.le) hd0
    have hA' : 0 < d + δ - d * (C.depth * t') := by linarith
    have e := hz.2.2
    simp only [gapSign, C.height_collar, sign_collar_band, e1, e2] at e
    set r := C.depth * t' * v / (C.margin * (d + δ - d * (C.depth * t')))
    have hr : |r| ≤ |u.1| := by
      simp only [r, abs_div, abs_mul, abs_of_pos hm, abs_of_pos hA', abs_of_pos hD,
        abs_of_nonneg ht']
      rw [div_le_iff₀ (mul_pos hm hA')]
      have h2 : C.margin * |u.1| * (d + δ - d * (C.depth * t)) = C.depth * t * |v| := by
        rw [← abs_of_pos hA, ← abs_of_pos hm, ← abs_mul, ← abs_mul, sub_eq_zero.1 e, abs_mul,
          abs_mul, abs_of_pos hD, abs_of_nonneg (ht'.trans htt)]
      have h3 : C.depth * t' * |v| ≤ C.depth * t * |v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htt hD.le) (abs_nonneg v)
      nlinarith [mul_nonneg hm.le (abs_nonneg u.1)]
    have hr1 : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(abs_le.1 hr).1, hu],
      by linarith [(abs_le.1 hr).2, hu]⟩
    obtain ⟨f1, f2⟩ := hval ⟨r, hr1⟩ ht'
    refine ⟨⟨r, hr1⟩, lt_of_le_of_lt hr hu, hh' _, ?_, ?_⟩
    · rw [C.height_collar, f1]
      linarith
    · simp only [gapSign, C.height_collar, sign_collar_band, f1, f2]
      have hr' : C.margin * r * (d + δ - d * (C.depth * t')) = C.depth * t' * v := by
        have h := (mul_pos hm hA').ne'
        rw [mul_right_comm, mul_comm]
        exact div_mul_cancel₀ _ h
      linarith
  · obtain ⟨hhle, -⟩ := hB.outside_bounds hφ hw hz ht
    let lev : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨max (-(1 / 4)) (min (1 / 4) s),
      lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))⟩
    have hlev : ∀ s ∈ Icc (-(1 / 4) : ℝ) (1 / 4), (lev s).1 = s := fun s hs => by
      show max _ (min _ s) = s
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have hf : Continuous fun s => P.gapSign φ δ (C.collar (C.band (a, lev s), t')) :=
      (contMDiff_gapSign hφ.contMDiff δ).continuous.comp (C.isOpenEmbedding_collar.continuous.comp
        (((C.isOpenEmbedding_band.continuous.comp
          (continuous_const.prodMk (by fun_prop : Continuous lev)))).prodMk continuous_const))
    have hend : ∀ s, |(lev s).1| = 1 / 4 →
        |P.height (C.collar (C.band (a, lev s), t')) *
          (φ (C.collar (C.band (a, lev s), t'))).im| <
        C.margin * (1 / 4) * (cutGauge φ (C.collar (C.band (a, lev s), t')) + δ -
          cutGauge φ (C.collar (C.band (a, lev s), t')) *
            P.height (C.collar (C.band (a, lev s), t'))) := fun s _ => by
      set z' := C.collar (C.band (a, lev s), t')
      have hd' : C.width ^ 2 / 2 ≤ cutGauge φ z' :=
        C.gauge_collar _ t' (fun h => hw ((C.band_mem_range_window_iff u (lev s)).2 h)) ht'
      have hzc : P.height z' ≤ C.depth * t := by
        rw [C.height_collar]
        exact mul_le_mul_of_nonneg_left htt hD.le
      have hA := (hB.weight_mem_Icc (hh' _) (hzc.trans ht)).1
      rw [abs_mul, abs_of_nonneg (hh' _)]
      calc P.height z' * |(φ z').im| ≤ P.height z' * 1 := mul_le_mul_of_nonneg_left
            ((Complex.abs_im_le_norm _).trans (hφ.norm_eq_one z' (hh' _)).le) (hh' _)
        _ ≤ 2 * δ / C.width ^ 2 := by linarith
        _ < C.margin * (1 / 4) * (C.width ^ 2 / 4) := by
            rw [div_lt_iff₀ (pow_pos C.width_pos 2)]
            linarith [hB.width_window]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h0 : P.gapSign φ δ (C.collar (C.band (a, lev (-(1 / 4))), t')) ≤ 0 := by
      have hl := hlev (-(1 / 4)) ⟨le_rfl, by norm_num⟩
      have := (abs_lt.1 (hend (-(1 / 4)) (by rw [hl]; norm_num))).1
      simp only [gapSign, sign_collar_band, hl]
      linarith
    have h1 : 0 ≤ P.gapSign φ δ (C.collar (C.band (a, lev (1 / 4)), t')) := by
      have hl := hlev (1 / 4) ⟨by norm_num, le_rfl⟩
      have := (abs_lt.1 (hend (1 / 4) (by rw [hl]; norm_num))).2
      simp only [gapSign, sign_collar_band, hl]
      linarith
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 4)
      hf.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨h0, h1⟩)
    refine ⟨lev s, ?_, hh' _, ?_, hse⟩
    · rw [hlev s hs]
      exact lt_of_le_of_lt (abs_le.2 ⟨hs.1, hs.2⟩) (by norm_num)
    · rw [C.height_collar]
      exact (hB.outside_compare hφ hw hz ht ht' htt hse).2

/-- The part near the sutures is a graph over a set of levels star shaped about zero. -/
theorem exists_gapBand [T2Space N] (hφ : P.IsSheet φ) :
    ∃ F : Set (P.sutures × Ioo (-1 : ℝ) 1), (∀ a, (a, ⟨0, by norm_num⟩) ∈ F) ∧
      (∀ a s s', (a, s) ∈ F → s' ∈ uIcc s ⟨0, by norm_num⟩ → (a, s') ∈ F) ∧
      ∃ e : ↥(P.gapSurface φ δ ∩ {z | P.height z < c ∧ |P.sign z| < 3 * C.margin / 8}) ≃ₜ F,
        ∀ z, C.depth * (e z).1.2.1 = P.height z.1 := by
  classical
  have hc := hB.height_pos
  have hm := C.margin_pos
  set K : Set N := P.gapSurface φ δ ∩ {z | P.height z ≤ c ∧ |P.sign z| ≤ 3 * C.margin / 8}
  set W : Set N := P.gapSurface φ δ ∩ {z | P.height z < c ∧ |P.sign z| < 3 * C.margin / 8}
  have : CompactSpace K := isCompact_iff_compactSpace.1 <|
    (isCompact_gapSurface hφ.contMDiff δ).inter_right
      ((isClosed_le P.continuous_height continuous_const).inter
        (isClosed_le P.continuous_sign.abs continuous_const))
  have hex : ∀ z : K, ∃ a u, ∃ t : Ioo (-1 : ℝ) 1, C.collar (C.band (a, u), t) = z.1 ∧ 0 ≤ t.1 ∧
      |u.1| ≤ 3 / 8 ∧ P.sign z.1 = C.margin * u := fun z =>
    hB.exists_band_form z.2.1 z.2.2.1 z.2.2.2
  choose a u t hp ht hu hσ using hex
  have hc1 : Continuous fun z => (C.band (a z, u z), t z) :=
    C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
      (continuous_subtype_val.congr fun z => (hp z).symm)
  have hc2 : Continuous fun z => (a z, u z) :=
    C.isOpenEmbedding_band.isEmbedding.continuous_iff.2 hc1.fst
  let q : K → P.sutures × Ioo (-1 : ℝ) 1 := fun z => (a z, t z)
  have hqc : Continuous q := hc2.fst.prodMk hc1.snd
  have hth : ∀ z, C.depth * (t z).1 = P.height z.1 := fun z => by rw [← hp z, C.height_collar]
  have hqi : Injective q := fun z z' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' : a z = a z' := h1
    have h2' : t z = t z' := h2
    have hu' : u z = u z' := hB.band_unique hφ (a := a z) (t := t z)
      (by rw [hp z]; exact z.2.1) (by rw [h1', h2', hp z']; exact z'.2.1)
      ((hth z).trans_le z.2.2.1)
    exact Subtype.ext (by rw [← hp z, ← hp z', h1', h2', hu'])
  have hWK : W ⊆ K := fun z hz => ⟨hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩
  set F : Set (P.sutures × Ioo (-1 : ℝ) 1) := {p | C.depth * p.2.1 < c ∧
    ∃ u : Ioo (-1 : ℝ) 1, |u.1| < 3 / 8 ∧ C.collar (C.band (p.1, u), p.2) ∈ P.gapSurface φ δ}
  have hnn : ∀ {p : P.sutures × Ioo (-1 : ℝ) 1}, p ∈ F → 0 ≤ p.2.1 := fun hp => by
    obtain ⟨-, u, -, hz⟩ := hp
    exact nonneg_of_mul_nonneg_right (C.height_collar _ _ ▸ hz.1) C.depth_pos
  refine ⟨F, fun a => ⟨by simpa using hc, ⟨0, by norm_num⟩, by norm_num, ?_⟩,
    fun b s s' hs hss => ?_, ?_⟩
  · rw [C.collar_zero, C.band_zero]
    exact ⟨a.2.1.ge, by rw [a.2.1, mul_zero]; exact hB.width_pos.le,
      by simp [gapSign, a.2.1, a.2.2]⟩
  · obtain ⟨hsc, v, hv, hz⟩ := hs
    have hs0 : 0 ≤ s.1 := hnn ⟨hsc, v, hv, hz⟩
    rw [uIcc_of_ge (show (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) ≤ s from hs0)] at hss
    exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hss.2)
      C.depth_pos.le) hsc, hB.band_below hφ hz hsc.le hss.1 hss.2 hv⟩
  have himage : q '' (Subtype.val ⁻¹' W) = F := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hth z).trans_lt hz.2.1, u z, ?_, by rw [hp z]; exact z.2.1⟩
      have h := hz.2.2
      rw [hσ z, abs_mul, abs_of_pos hm] at h
      nlinarith
    · rintro ⟨hsc, v, hv, hz⟩
      have hW : C.collar (C.band (p.1, v), p.2) ∈ W := ⟨hz, by rwa [C.height_collar], by
        rw [sign_collar_band, abs_mul, abs_of_pos hm]
        nlinarith⟩
      set z : K := ⟨_, hWK hW⟩
      refine ⟨z, hW, ?_⟩
      have h := C.isOpenEmbedding_collar.injective (hp z)
      have h' : C.band (a z, u z) = C.band (p.1, v) := congrArg Prod.fst h
      exact Prod.ext (show a z = p.1 from congrArg Prod.fst (C.isOpenEmbedding_band.injective h'))
        (show t z = p.2 from congrArg Prod.snd h)
  exact ⟨((subsetHomeomorph hWK).trans ((hqc.isClosedEmbedding hqi).isEmbedding.homeomorphImage _)
    ).trans (Homeomorph.setCongr himage), fun z => hth ⟨z.1, hWK z.2⟩⟩

/-- The part near the sutures has the Euler characteristic of the sutures. -/
theorem hasEulerChar_gap_sutures [T2Space N] (hφ : P.IsSheet φ) {χ : ℤ}
    (hs : HasEulerChar P.sutures χ) :
    HasEulerChar ↥(P.gapSurface φ δ ∩ {z | P.height z < c ∧ |P.sign z| < 3 * C.margin / 8})
      χ := by
  obtain ⟨F, hF0, hstar, e, -⟩ := hB.exists_gapBand hφ
  exact (((hasEulerChar_of_star IsEmbedding.id _ hF0 hstar hs)).of_homeomorph
    (Homeomorph.setCongr (image_id F))).of_homeomorph e.symm

/-- A zero near the sutures is joined among the zeros to the edge. -/
theorem exists_mem_edge [T2Space N] (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.gapSurface φ δ)
    (hh : P.height z < c) (hs : |P.sign z| < 3 * C.margin / 8) :
    ∃ y ∈ connectedComponentIn (P.gapSurface φ δ) z, P.height y = 0 := by
  obtain ⟨F, hF0, hstar, e, he⟩ := hB.exists_gapBand hφ
  rcases hez : e ⟨z, hz, hh, hs⟩ with ⟨⟨a, t⟩, hp⟩
  let z₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hmem : ∀ s ∈ uIcc t.1 0, ∃ hs : s ∈ Ioo (-1 : ℝ) 1, ((a, ⟨s, hs⟩) : _ × _) ∈ F :=
    fun s hs => by
      have hs1 : s ∈ Ioo (-1 : ℝ) 1 := ordConnected_Ioo.uIcc_subset t.2 z₀.2 hs
      refine ⟨hs1, hstar a t _ hp ?_⟩
      rcases le_total t z₀ with h | h
      · rw [uIcc_of_le h]
        rwa [uIcc_of_le (show t.1 ≤ (0 : ℝ) from h)] at hs
      · rw [uIcc_of_ge h]
        rwa [uIcc_of_ge (show (0 : ℝ) ≤ t.1 from h)] at hs
  have : PreconnectedSpace (uIcc t.1 0) := Subtype.preconnectedSpace isPreconnected_uIcc
  let γ : uIcc t.1 0 → N := fun s => (e.symm ⟨(a, ⟨s.1, (hmem s s.2).fst⟩), (hmem s s.2).snd⟩).1
  have hγ : Continuous γ := by fun_prop
  refine ⟨γ ⟨0, right_mem_uIcc⟩, (isPreconnected_range hγ).subset_connectedComponentIn
    ⟨⟨t.1, left_mem_uIcc⟩, ?_⟩ (range_subset_iff.2 fun s => (e.symm _).2.1) ⟨_, rfl⟩, ?_⟩
  · show (e.symm ⟨(a, t), hp⟩).1 = z
    rw [← hez, e.symm_apply_apply]
  · rw [← he]
    simp

end Bounds.IsGapThin

end Canon.Sutured.CutCollar

end
