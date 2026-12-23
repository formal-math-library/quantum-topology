/-
Smoothness of the immersion of the plumbing of two bands in the plane.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingPlane

/-!
# Smoothness of the plumbing of two bands in the plane

The map `planeMap` and the height `planeHeight` are given by one formula on the band and by
another one off the band.  On the part of the band away from its core the two formulas for the
map agree, and on the part of the vertical strip there the height vanishes, so that near every
point of the strip off the band the map and the height are given by the formulas of the strip.
Hence both are smooth at every point of the band and of the strip.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.isOpen_band`, `Skein.TwicePuncturedDisc.Plumbing.isOpen_strip`.
* `Skein.TwicePuncturedDisc.Plumbing.fold_band_eq_fold_strip`: the two formulas agree on the band
  away from its core.
* `Skein.TwicePuncturedDisc.Plumbing.planeMap_eventuallyEq_band`,
  `Skein.TwicePuncturedDisc.Plumbing.planeMap_eventuallyEq_strip`,
  `Skein.TwicePuncturedDisc.Plumbing.planeHeight_eventuallyEq_band`,
  `Skein.TwicePuncturedDisc.Plumbing.planeHeight_eventuallyEq_strip`: the local formulas.
* `Skein.TwicePuncturedDisc.Plumbing.contDiffAt_planeMap`,
  `Skein.TwicePuncturedDisc.Plumbing.contDiffAt_planeHeight`: smoothness on the band and the
  strip.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The band and the strip are open -/

/-- A point `q` of `band` satisfies `|offHalf q.2| < 1/2`. -/
theorem abs_offHalf_lt_half_of_mem_band {q : ℝ × ℝ} (hq : q ∈ band) : |offHalf q.2| < 1 / 2 :=
  lt_trans (mem_band.1 hq) (by norm_num)

/-- A point `q` of `strip` satisfies `|offHalf q.1| < 1/2`. -/
theorem abs_offHalf_lt_half_of_mem_strip {q : ℝ × ℝ} (hq : q ∈ strip) : |offHalf q.1| < 1 / 2 :=
  lt_trans (mem_strip.1 hq) (by norm_num)

/-- Off the band, the second coordinate is at distance at most `1/4` from the nearest integer. -/
theorem abs_offInt_le_of_notMem_band {q : ℝ × ℝ} (hq : q ∉ band) : |offInt q.2| ≤ 1 / 4 := by
  have h1 := abs_offInt_add_abs_offHalf q.2
  have h2 : 1 / 4 ≤ |offHalf q.2| := not_lt.1 hq
  linarith

/-- The signed distance of the second coordinate to the nearest half-integer is smooth at every
point `q` of the plane with `|offHalf q.2| < 1/2`. -/
theorem contDiffAt_offHalf_snd {q : ℝ × ℝ} (h : |offHalf q.2| < 1 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => offHalf p.2) q :=
  (contDiffAt_offHalf h).comp q contDiffAt_snd

/-- The signed distance of the first coordinate to the nearest half-integer is smooth at every point
`q` of the plane with `|offHalf q.1| < 1/2`. -/
theorem contDiffAt_offHalf_fst {q : ℝ × ℝ} (h : |offHalf q.1| < 1 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => offHalf p.1) q :=
  (contDiffAt_offHalf h).comp q contDiffAt_fst

/-- The signed distance of the second coordinate to the nearest integer is smooth at every point `q`
of the plane with `|offInt q.2| < 1/2`. -/
theorem contDiffAt_offInt_snd {q : ℝ × ℝ} (h : |offInt q.2| < 1 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => offInt p.2) q :=
  (contDiffAt_offInt h).comp q contDiffAt_snd

/-- The points near a point of the band are in the band. -/
theorem eventually_mem_band {q : ℝ × ℝ} (hq : q ∈ band) : ∀ᶠ p in 𝓝 q, p ∈ band :=
  ((contDiffAt_offHalf_snd (abs_offHalf_lt_half_of_mem_band hq)).continuousAt.abs).eventually_lt
    continuousAt_const hq

/-- The points near a point of the strip are in the strip. -/
theorem eventually_mem_strip {q : ℝ × ℝ} (hq : q ∈ strip) : ∀ᶠ p in 𝓝 q, p ∈ strip :=
  ((contDiffAt_offHalf_fst (abs_offHalf_lt_half_of_mem_strip hq)).continuousAt.abs).eventually_lt
    continuousAt_const hq

/-- The set `band` is open. -/
theorem isOpen_band : IsOpen band :=
  isOpen_iff_mem_nhds.2 fun _ hq => eventually_mem_band hq

/-- The set `strip` is open. -/
theorem isOpen_strip : IsOpen strip :=
  isOpen_iff_mem_nhds.2 fun _ hq => eventually_mem_strip hq

/-- The points near a point off the band are away from the core of the band. -/
theorem eventually_le_abs_offHalf {q : ℝ × ℝ} (hq : q ∉ band) :
    ∀ᶠ p in 𝓝 q, 1 / 100 ≤ |offHalf p.2| := by
  have h1 := abs_offInt_le_of_notMem_band hq
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, |offInt p.2| < 49 / 100 :=
    ((contDiffAt_offInt_snd (lt_of_le_of_lt h1 (by norm_num))).continuousAt.abs).eventually_lt
      continuousAt_const (lt_of_le_of_lt h1 (by norm_num))
  filter_upwards [h2] with p hp
  have h3 := abs_offInt_add_abs_offHalf p.2
  linarith

/-! ### The two formulas on the band away from its core -/

/-- For `|ν| ≤ 1/4` the cosine of `π * ν` is at least `1/2`. -/
theorem half_le_cos_pi_mul {ν : ℝ} (h : |ν| ≤ 1 / 4) : 1 / 2 ≤ cos (π * ν) := by
  rw [← Real.cos_abs, abs_mul, abs_of_pos pi_pos, ← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ?_
  nlinarith [pi_pos]

/-- **The formulas of the band and of the strip agree on the band away from its core.** -/
theorem fold_band_eq_fold_strip {q : ℝ × ℝ} (hb : q ∈ band) (hq : 1 / 100 ≤ |offHalf q.2|) :
    foldX (bandMu q) (bandAngle q) = foldX (stripMu q) (stripAngle q) ∧
      foldY (bandMu q) (bandAngle q) = foldY (stripMu q) (stripAngle q) := by
  obtain ⟨k, hk⟩ := exists_eq_offHalf_add q.1
  have hb' := abs_lt.1 (mem_band.1 hb)
  have hc := half_le_cos_pi_mul (mem_band.1 hb).le
  have hpi : π * (1 / 2) = π / 2 := by ring
  rcases le_abs.1 hq with hν | hν
  · have hang : bandAngle q = stripBase q + k * (2 * π) := by
      rw [bandAngle, stripBase, shear_of_ge hν]
      nth_rewrite 1 [hk]
      ring
    have hint : offInt q.2 = offHalf q.2 - 1 / 2 := offInt_of_offHalf_pos (by linarith)
    have hsin : sin (π * offInt q.2) = -cos (π * offHalf q.2) := by
      rw [hint, mul_sub, hpi, sin_sub_pi_div_two]
    have hcos : cos (π * offInt q.2) = sin (π * offHalf q.2) := by
      rw [hint, mul_sub, hpi, cos_sub_pi_div_two]
    have hsa : stripAngle q = stripBase q := by
      rw [stripAngle, hsin, turn_of_le (by linarith)]
      ring
    have hmu : bandMu q = stripMu q := by
      rw [bandMu, stripMu, hang, sin_add_int_mul_two_pi, hcos]
    rw [hmu, hang, hsa, foldX_add_int_mul_two_pi, foldY_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · have hang : bandAngle q = stripBase q + π + k * (2 * π) := by
      rw [bandAngle, stripBase, shear_of_le (by linarith)]
      nth_rewrite 1 [hk]
      ring
    have hint : offInt q.2 = offHalf q.2 + 1 / 2 :=
      offInt_of_offHalf_neg (by linarith) (by linarith)
    have hsin : sin (π * offInt q.2) = cos (π * offHalf q.2) := by
      rw [hint, mul_add, hpi, sin_add_pi_div_two]
    have hcos : cos (π * offInt q.2) = -sin (π * offHalf q.2) := by
      rw [hint, mul_add, hpi, cos_add_pi_div_two]
    have hsa : stripAngle q = -stripBase q := by
      rw [stripAngle, hsin, turn_of_ge hc]
      ring
    have hmu : bandMu q = -stripMu q := by
      rw [bandMu, stripMu, hang, sin_add_int_mul_two_pi, sin_add_pi, hcos]
      ring
    have e : stripBase q + π = π - -stripBase q := by ring
    rw [hmu, hang, hsa, foldX_add_int_mul_two_pi, foldY_add_int_mul_two_pi, e, foldX_neg_pi_sub,
      foldY_neg_pi_sub]
    exact ⟨rfl, rfl⟩

/-- The angle at which a strip leaves the band lies between `19/100` and `61/100`. -/
theorem stripBase_mem_Ioo {q : ℝ × ℝ} (hq : q ∈ strip) :
    19 / 100 < stripBase q ∧ stripBase q < 61 / 100 := by
  have h := abs_lt.1 (mem_strip.1 hq)
  have h1 := pi_lt_d2
  have h2 := pi_pos
  unfold stripBase
  constructor <;> nlinarith [h.1, h.2]

/-- On the strip, the cosine of the angle `stripBase` is at most `197/200`. -/
theorem cos_stripBase_le {q : ℝ × ℝ} (hq : q ∈ strip) : cos (stripBase q) ≤ 197 / 200 := by
  have h := stripBase_mem_Ioo hq
  have h1 : cos (stripBase q) ≤ cos (19 / 100) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three]) h.1.le
  have h2 := abs_le.1 (Real.cos_bound (x := 19 / 100) (by rw [abs_of_pos] <;> norm_num))
  have h3 : |(19 / 100 : ℝ)| = 19 / 100 := abs_of_pos (by norm_num)
  rw [h3] at h2
  norm_num at h2
  linarith [h2.2]

/-- On the strip, the cosine of the angle `stripBase` is positive. -/
theorem cos_stripBase_pos {q : ℝ × ℝ} (hq : q ∈ strip) : 0 < cos (stripBase q) := by
  have h := stripBase_mem_Ioo hq
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

/-- The height vanishes on the part of the band in the strip away from the core of the band. -/
theorem lift_bandAngle_eq_zero {q : ℝ × ℝ} (hb : q ∈ band) (hs : q ∈ strip)
    (hq : 1 / 100 ≤ |offHalf q.2|) : lift (bandAngle q) = 0 := by
  obtain ⟨k, hk⟩ := exists_eq_offHalf_add q.1
  have hb' := abs_lt.1 (mem_band.1 hb)
  rcases le_abs.1 hq with hν | hν
  · have hang : bandAngle q = stripBase q + k * (2 * π) := by
      rw [bandAngle, stripBase, shear_of_ge hν]
      nth_rewrite 1 [hk]
      ring
    refine lift_of_cos_le ?_
    rw [hang, cos_add_int_mul_two_pi]
    exact cos_stripBase_le hs
  · have hang : bandAngle q = stripBase q + π + k * (2 * π) := by
      rw [bandAngle, stripBase, shear_of_le (by linarith)]
      nth_rewrite 1 [hk]
      ring
    refine lift_of_cos_le ?_
    rw [hang, cos_add_int_mul_two_pi, cos_add_pi]
    linarith [cos_stripBase_pos hs]

/-! ### The local formulas -/

/-- Near a point of the band, the map of the plane is given by the formula of the band. -/
theorem planeMap_eventuallyEq_band {q : ℝ × ℝ} (hq : q ∈ band) :
    planeMap =ᶠ[𝓝 q] fun p => !₂[foldX (bandMu p) (bandAngle p), foldY (bandMu p) (bandAngle p)] := by
  filter_upwards [eventually_mem_band hq] with p hp
  exact planeMap_of_mem_band hp

/-- Near a point of the strip off the band, the map of the plane is given by the formula of the
strip. -/
theorem planeMap_eventuallyEq_strip {q : ℝ × ℝ} (hq : q ∉ band) :
    planeMap =ᶠ[𝓝 q]
      fun p => !₂[foldX (stripMu p) (stripAngle p), foldY (stripMu p) (stripAngle p)] := by
  filter_upwards [eventually_le_abs_offHalf hq] with p hp
  by_cases hpb : p ∈ band
  · rw [planeMap_of_mem_band hpb, (fold_band_eq_fold_strip hpb hp).1,
      (fold_band_eq_fold_strip hpb hp).2]
  · exact planeMap_of_notMem_band hpb

/-- Near a point of the band, the height is the lift of the angle of the band. -/
theorem planeHeight_eventuallyEq_band {q : ℝ × ℝ} (hq : q ∈ band) :
    planeHeight =ᶠ[𝓝 q] fun p => lift (bandAngle p) := by
  filter_upwards [eventually_mem_band hq] with p hp
  exact planeHeight_of_mem_band hp

/-- Near a point of the strip off the band, the height vanishes. -/
theorem planeHeight_eventuallyEq_strip {q : ℝ × ℝ} (hs : q ∈ strip) (hq : q ∉ band) :
    planeHeight =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [eventually_le_abs_offHalf hq, eventually_mem_strip hs] with p hp hps
  by_cases hpb : p ∈ band
  · rw [planeHeight_of_mem_band hpb, lift_bandAngle_eq_zero hpb hps hp]
  · exact planeHeight_of_notMem_band hpb

/-! ### Smoothness -/

/-- The angle `bandAngle` is smooth at every point of the band. -/
theorem contDiffAt_bandAngle {q : ℝ × ℝ} (hq : q ∈ band) : ContDiffAt ℝ ∞ bandAngle q := by
  unfold bandAngle
  exact (((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_const).add contDiffAt_const).add
    (contDiffAt_const.mul (contDiff_shear.contDiffAt.comp q
      (contDiffAt_offHalf_snd (abs_offHalf_lt_half_of_mem_band hq))))

/-- The coordinate `bandMu` is smooth at every point of the band. -/
theorem contDiffAt_bandMu {q : ℝ × ℝ} (hq : q ∈ band) : ContDiffAt ℝ ∞ bandMu q := by
  unfold bandMu
  exact (contDiff_sin.contDiffAt.comp q (contDiffAt_bandAngle hq)).add
    (contDiffAt_const.mul (contDiff_sin.contDiffAt.comp q (contDiffAt_const.mul
      (contDiffAt_offHalf_snd (abs_offHalf_lt_half_of_mem_band hq)))))

/-- The angle `stripBase` is smooth at every point of the strip. -/
theorem contDiffAt_stripBase {q : ℝ × ℝ} (hq : q ∈ strip) : ContDiffAt ℝ ∞ stripBase q := by
  unfold stripBase
  exact (contDiffAt_const.mul (contDiffAt_offHalf_fst (abs_offHalf_lt_half_of_mem_strip hq))).add
    contDiffAt_const

/-- The angle `stripAngle` is smooth at every point `q` of the strip with `|offInt q.2| < 1/2`. -/
theorem contDiffAt_stripAngle {q : ℝ × ℝ} (hq : q ∈ strip) (h : |offInt q.2| < 1 / 2) :
    ContDiffAt ℝ ∞ stripAngle q := by
  unfold stripAngle
  exact ((contDiffAt_stripBase hq).mul (contDiff_turn.contDiffAt.comp q
    (contDiff_sin.contDiffAt.comp q (contDiffAt_const.mul (contDiffAt_offInt_snd h))))).neg

/-- The coordinate `stripMu` is smooth at every point `q` of the strip with `|offInt q.2| < 1/2`. -/
theorem contDiffAt_stripMu {q : ℝ × ℝ} (hq : q ∈ strip) (h : |offInt q.2| < 1 / 2) :
    ContDiffAt ℝ ∞ stripMu q := by
  unfold stripMu
  exact (contDiff_sin.contDiffAt.comp q (contDiffAt_stripBase hq)).add
    (contDiffAt_const.mul (contDiff_cos.contDiffAt.comp q (contDiffAt_const.mul
      (contDiffAt_offInt_snd h))))

/-- A map to the Euclidean plane with smooth coordinates is smooth. -/
theorem contDiffAt_euclidean {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f q)
    (hg : ContDiffAt ℝ ∞ g q) :
    ContDiffAt ℝ ∞ (fun p => (!₂[f p, g p] : EuclideanSpace ℝ (Fin 2))) q := by
  have hpi : ContDiffAt ℝ ∞ (fun p => ![f p, g p]) q := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp q hpi

/-- The fold after smooth coordinates is smooth. -/
theorem contDiffAt_fold_comp {m t : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hm : ContDiffAt ℝ ∞ m q)
    (ht : ContDiffAt ℝ ∞ t q) :
    ContDiffAt ℝ ∞ (fun p => (!₂[foldX (m p) (t p), foldY (m p) (t p)] : EuclideanSpace ℝ (Fin 2)))
      q := by
  have hX : ContDiffAt ℝ ∞ (fun p => foldX (m p) (t p)) q :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => foldX p.1 p.2) (f := fun p => (m p, t p)) q
      contDiff_foldX.contDiffAt (hm.prodMk ht)
  have hY : ContDiffAt ℝ ∞ (fun p => foldY (m p) (t p)) q :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => foldY p.1 p.2) (f := fun p => (m p, t p)) q
      contDiff_foldY.contDiffAt (hm.prodMk ht)
  exact contDiffAt_euclidean hX hY

/-- **The map of the plane is smooth on the band and the strip.** -/
theorem contDiffAt_planeMap {q : ℝ × ℝ} (hq : q ∈ band ∪ strip) : ContDiffAt ℝ ∞ planeMap q := by
  by_cases hb : q ∈ band
  · exact (contDiffAt_fold_comp (contDiffAt_bandMu hb) (contDiffAt_bandAngle hb)).congr_of_eventuallyEq
      (planeMap_eventuallyEq_band hb)
  · have hs : q ∈ strip := hq.resolve_left hb
    have h : |offInt q.2| < 1 / 2 :=
      lt_of_le_of_lt (abs_offInt_le_of_notMem_band hb) (by norm_num)
    exact (contDiffAt_fold_comp (contDiffAt_stripMu hs h)
      (contDiffAt_stripAngle hs h)).congr_of_eventuallyEq (planeMap_eventuallyEq_strip hb)

/-- **The height is smooth on the band and the strip.** -/
theorem contDiffAt_planeHeight {q : ℝ × ℝ} (hq : q ∈ band ∪ strip) :
    ContDiffAt ℝ ∞ planeHeight q := by
  by_cases hb : q ∈ band
  · exact (contDiff_lift.contDiffAt.comp q (contDiffAt_bandAngle hb)).congr_of_eventuallyEq
      (planeHeight_eventuallyEq_band hb)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (planeHeight_eventuallyEq_strip (hq.resolve_left hb) hb)

end Skein.TwicePuncturedDisc.Plumbing
