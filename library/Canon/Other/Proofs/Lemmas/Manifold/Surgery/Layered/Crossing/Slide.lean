import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.BandChart
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented

/-!
# The slide at a crossing

A component running straight below another one in a chart round the latter may be slid over it:
it then makes an arch over it, along which its time falls by one.

## Main results

* `CrossingWindow.isBandSlide`: the band slide;
* `CrossingWindow.isKirbyEquivalent_archLink`: the link with the arch is Kirby equivalent.
-/

noncomputable section

open Set Function Filter Complex
open scoped ContDiff Topology

namespace Canon

namespace LayerCrossing

theorem turnFactor_eq_one {x : ℝ} {n : ℤ} (h : |x + n| < 1 / 4) :
    turnFactor x = 1 ∧ deriv phase x = 0 := by
  obtain ⟨hf, hd⟩ := flat_phase (x := x + n) (.inl ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩)
  refine ⟨turnFactor_add_int x n ▸ hf, ?_⟩
  have he : deriv phase (x + n) = deriv phase x := by
    rw [← deriv_comp_add_const phase (n : ℝ),
      show (fun y => phase (y + n)) = fun y => phase y + n from funext fun y => phase_add_int y n,
      deriv_add_const]
  rwa [he] at hd

theorem bandPoint_of_out {u : ℝ} (h : u ≤ -(1 / 2) ∨ 63 / 2 ≤ u) :
    ∃ n : ℤ, bandPoint u = ((n : ℝ), (bandSide u : ℂ) - I) ∧ bandField u = (-1, 0) := by
  rcases h with h | h
  · refine ⟨0, ?_, by simp [bandField, point, bandHeight_of_le h]⟩
    simp [bandPoint_apply, point, bandTime_of_le h, bandHeight_of_le h, sub_eq_add_neg]
  · refine ⟨-1, ?_, by simp [bandField, point, bandHeight_of_ge h]⟩
    simp [bandPoint_apply, point, bandTime_of_ge h, bandHeight_of_ge h, sub_eq_add_neg]

theorem bandPoint_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) :
    bandPoint u = (bandTime u, 1) ∧ bandField u = (0, 1) :=
  ⟨by simp [bandPoint_apply, point, bandSide_of_mid h₁ h₂, bandHeight_of_mid h₁ h₂],
    by simp [bandField, point, bandHeight_of_mid h₁ h₂]⟩

end LayerCrossing

namespace CrossingWindow

open LayerCrossing

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} (W : CrossingWindow L i j)

/-- Across the core the differential of the chart is constant near it. -/
theorem fderiv_chart_across {t : ℝ} {w : ℂ} (hw : ‖w‖ < 8) (v : ℂ) :
    fderiv ℝ W.chart (t, w) (0, v) = fderiv ℝ W.chart (t, 0) (0, v) := by
  have hline : HasDerivAt (fun r : ℝ => ((t, w) : ℝ × ℂ) + r • (0, v)) (0, v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), v)).const_add (t, w)
  have h₁ : HasDerivAt (fun r : ℝ => W.chart ((t, w) + r • (0, v)))
      (fderiv ℝ W.chart (t, w) (0, v)) 0 :=
    (W.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have hlin : HasDerivAt (fun r : ℝ => ((0 : ℝ), w) + r • ((0 : ℝ), v)) ((0 : ℝ), v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), v)).const_add ((0 : ℝ), w)
  refine h₁.unique ((((fderiv ℝ W.chart (t, 0)).hasFDerivAt.comp_hasDerivAt 0 hlin).const_add
    (W.chart (t, 0))).congr_of_eventuallyEq ?_)
  have hc : ContinuousAt (fun r : ℝ => ‖w + r • v‖) 0 := by fun_prop
  filter_upwards [hc.eventually (Iio_mem_nhds (show ‖w + (0 : ℝ) • v‖ < 8 by simpa using hw))]
    with r hr
  show W.chart ((t, w) + r • ((0 : ℝ), v)) =
    W.chart (t, 0) + fderiv ℝ W.chart (t, 0) (((0 : ℝ), w) + r • ((0 : ℝ), v))
  rw [show ((t, w) : ℝ × ℂ) + r • ((0 : ℝ), v) = (t, w + r • v) by simp,
    show ((0 : ℝ), w) + r • ((0 : ℝ), v) = ((0 : ℝ), w + r • v) by simp]
  exact W.affine t _ (le_of_lt hr)

/-- The framing pushes the upper component along circles round it. -/
theorem pushOff_upper {r : ℝ} (h0 : 0 ≤ r) (h8 : r ≤ 8) (t : ℝ) :
    L.pushOff j r t = W.chart ((W.sense : ℤ) * t, (r : ℂ) * turnFactor ((W.sense : ℤ) * t)) := by
  rw [SpatialFramedLink.pushOff, W.curve_upper, W.framing_upper, ← map_smul,
    W.affine _ ((r : ℂ) * turnFactor ((W.sense : ℤ) * t))
      (by rw [norm_mul, norm_turnFactor, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0]; exact h8)]
  simp [turnFactor, real_smul]

theorem chart_congr {x y : ℝ × ℂ} {n : ℤ} (h₁ : y.1 = x.1 + n) (h₂ : y.2 = x.2) :
    W.chart y = W.chart x ∧ fderiv ℝ W.chart y = fderiv ℝ W.chart x := by
  rw [show y = (x.1 + n, x.2) from Prod.ext h₁ h₂, W.chart_add_int, W.fderiv_chart_add_int]
  exact ⟨rfl, rfl⟩

theorem exists_time {u : ℝ} (hu : u ∈ Icc (-(447 / 2) : ℝ) (381 / 2)) :
    ∃ t ∈ Ioo W.start W.stop, bandParam (W.pos t) = u := by
  obtain ⟨p, hp, rfl⟩ := intermediate_value_Icc (by norm_num : (-6 : ℝ) ≤ 6)
    contDiff_bandParam.continuous.continuousOn (show u ∈ Icc (bandParam (-6)) (bandParam 6) by
      rw [bandParam_of_le (p := -6) (by norm_num), bandParam_of_ge (p := 6) (by norm_num)]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  obtain ⟨t, ht, rfl⟩ :=
    W.surjOn (show p ∈ Icc (-7 : ℝ) 7 from ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  exact ⟨t, ht, rfl⟩

/-- The chart of the band in space. -/
def bandMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := W.chart (bandChart q)

theorem injective_bandMap : Injective W.bandMap := fun p q h => by
  obtain ⟨h2, n, h1⟩ := W.injective_mod _ _ h
  have hp := abs_lt.1 (bandChart_time_abs_lt p)
  have hq := abs_lt.1 (bandChart_time_abs_lt q)
  have hn : n = 0 := by
    have c : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast c.1, by exact_mod_cast c.2⟩
    omega
  subst hn
  exact injective_bandChart (Prod.ext (by simpa using h1.symm) h2)

theorem fderiv_bandMap_apply (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ W.bandMap q v = fderiv ℝ W.chart (bandChart q) (fderiv ℝ bandChart q v) :=
  DFunLike.congr_fun ((W.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp q
    (contDiff_bandChart.differentiable (by simp) q).hasFDerivAt).fderiv v

theorem fderiv_bandMap_vertical {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0)
    {x : ℝ × ℂ} {n : ℤ} (h₁ : x.1 = (bandChart q).1 + n) (h₂ : x.2 = (bandChart q).2)
    {v : ℝ × ℂ} (hv : v = point (climb (q 0) - 1) (climb (q 0)) 0) :
    ∃ k : ℝ, 0 < k ∧
      fderiv ℝ W.chart x v = k • fderiv ℝ W.bandMap q (EuclideanSpace.single 2 1) := by
  have hc : 0 < 3 * squashSlope 5 0 / 32 := by
    have := squashSlope_pos (c := 5) (by norm_num) 0
    positivity
  refine ⟨(3 * squashSlope 5 0 / 32)⁻¹, inv_pos.2 hc, ?_⟩
  rw [W.fderiv_bandMap_apply, fderiv_bandChart_vertical hq, map_smul,
    inv_smul_smul₀ hc.ne', (W.chart_congr h₁ h₂).2, hv]

/-- The arc of the slide, at a time. -/
theorem band_cases (t : ℝ) :
    ((∀ n : ℤ, t - n ∉ Ioo W.start W.stop) ∧
      W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam) t = L.curve i t ∧
      W.arcFraming ((fun u => turn (bandPoint u)) ∘ bandParam)
        ((fun u => turnField (bandPoint u) (bandField u)) ∘ bandParam) t = L.framing i t) ∨
    ∃ n : ℤ, t - n ∈ Ioo W.start W.stop ∧
      W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam) t =
        W.chart (turn (bandPoint (bandParam (W.pos (t - n))))) ∧
      W.arcFraming ((fun u => turn (bandPoint u)) ∘ bandParam)
        ((fun u => turnField (bandPoint u) (bandField u)) ∘ bandParam) t =
        fderiv ℝ W.chart (turn (bandPoint (bandParam (W.pos (t - n)))))
          (turnField (bandPoint (bandParam (W.pos (t - n))))
            (bandField (bandParam (W.pos (t - n))))) := by
  by_cases h : ∃ n : ℤ, t - n ∈ Ioo W.start W.stop
  · obtain ⟨n, hn⟩ := h
    exact .inr ⟨n, hn, W.arcCurve_eq isArc_band hn, W.arcFraming_eq isArc_band hn⟩
  · exact .inl ⟨not_exists.1 h, W.arcCurve_eq_curve (not_exists.1 h), W.glue_eq_right fun n hn =>
      not_exists.1 h n ⟨W.start_lt.trans_le hn.1, hn.2.trans_lt W.lt_stop⟩⟩

theorem arc_eq_straight {t : ℝ} {n : ℤ} (ht : t - n ∈ Ioo W.start W.stop)
    (hu : bandParam (W.pos (t - n)) ≤ -(1 / 2) ∨ 63 / 2 ≤ bandParam (W.pos (t - n))) :
    W.chart (turn (bandPoint (bandParam (W.pos (t - n))))) =
        W.chart (0, (LayerCrossing.bandSide (bandParam (W.pos (t - n))) : ℂ) - I) ∧
      fderiv ℝ W.chart (turn (bandPoint (bandParam (W.pos (t - n)))))
          (turnField (bandPoint (bandParam (W.pos (t - n))))
            (bandField (bandParam (W.pos (t - n))))) =
        fderiv ℝ W.chart (0, (LayerCrossing.bandSide (bandParam (W.pos (t - n))) : ℂ) - I) (-1, 0) ∧
      ∃ s ∈ Ioo W.start W.stop, W.pos s = LayerCrossing.bandSide (bandParam (W.pos (t - n))) := by
  obtain ⟨m, hm, hf⟩ := bandPoint_of_out hu
  rw [hm, turn_intCast, hf, turnField_intCast]
  obtain ⟨h1, h2⟩ := W.chart_congr (x := ((0 : ℝ),
    (LayerCrossing.bandSide (bandParam (W.pos (t - n))) : ℂ) - I))
    (y := ((m : ℝ), (LayerCrossing.bandSide (bandParam (W.pos (t - n))) : ℂ) - I)) (n := m)
      (zero_add _).symm rfl
  refine ⟨h1, by rw [h2], ?_⟩
  by_cases h6 : 6 ≤ |W.pos (t - n)|
  · refine ⟨t - n, ht, ?_⟩
    rcases le_abs.1 h6 with h | h
    · rw [bandSide_bandParam (.inr (by linarith))]
    · rw [bandSide_bandParam (.inl (by linarith))]
  · have hp := abs_le.1 (le_of_not_ge h6)
    have a := monotone_bandSide (strictMono_bandParam.monotone hp.1)
    have b := monotone_bandSide (strictMono_bandParam.monotone hp.2)
    rw [bandSide_bandParam (p := -6) (.inl (by norm_num))] at a
    rw [bandSide_bandParam (p := 6) (.inr (by norm_num))] at b
    exact W.surjOn ⟨by linarith, by linarith⟩

theorem turn_bandPoint_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) :
    turn (bandPoint u) = (bandTime u, turnFactor (bandTime u)) ∧
      turnField (bandPoint u) (bandField u) = (0, turnFactor (bandTime u)) := by
  obtain ⟨hp, hf⟩ := bandPoint_of_mid h₁ h₂
  simp [turn, turnField, hp, hf]

theorem chart_parallel (x : ℝ) :
    W.chart (x, turnFactor x) = L.pushOff j 1 ((W.sense : ℤ) * x) ∧
      fderiv ℝ W.chart (x, turnFactor x) (0, turnFactor x) = L.framing j ((W.sense : ℤ) * x) := by
  have hs : ((W.sense : ℤ) : ℝ) * (((W.sense : ℤ) : ℝ) * x) = x := by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  refine ⟨by rw [W.pushOff_upper zero_le_one (by norm_num), hs, ofReal_one, one_mul], ?_⟩
  rw [W.framing_upper, hs]
  exact W.fderiv_chart_across (by rw [norm_turnFactor]; norm_num) _

theorem cube_abs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bandSide (-1) ∨ q ∈ bandSide 1) :
    q ∈ bandCube ∧ q 2 = 0 := by
  rcases hq with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    exact ⟨fun k => by fin_cases k <;> simp [h0, h2, h1], h2⟩

/-- A side of the band lies where it should. -/
theorem bandChart_sides {q : EuclideanSpace ℝ (Fin 3)} (h2 : q 2 = 0) :
    (q 0 = -1 → bandChart q = (0, ((1 + sideways (q 1) / 32 : ℝ) : ℂ) - I)) ∧
      (q 0 = 1 → bandChart q = (sideways (q 1) / 32, 1)) := by
  constructor <;> intro h0 <;>
    simp [bandChart, h0, h2, climb_one, climb_neg_one, sideways_zero, point, sub_eq_add_neg]

/-- The straight segment meets the band in its lower side only. -/
theorem preimage_lower : W.bandMap ⁻¹' range (L.curve i) ∩ bandCube = bandSide (-1) := by
  ext q
  constructor
  · rintro ⟨⟨t, ht⟩, hq⟩
    obtain ⟨n, hn⟩ := W.lower_close t _ (norm_bandChart_snd_lt q).le ht
    have hc : L.curve i t = L.curve i (t - n) := by
      simpa using ((L.periodic i).sub_int_mul_eq n (x := t)).symm
    rw [hc, W.curve_lower _ hn] at ht
    obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ ht
    have he : bandChart q = point m (W.pos (t - n)) (-1) :=
      Prod.ext (by simpa [point] using h1) (by rw [← h2]; simp [point, sub_eq_add_neg])
    obtain ⟨-, h0, h3, -⟩ := eq_of_bandChart_lower he
    exact ⟨h0, hq 1, h3⟩
  · intro hq
    refine ⟨?_, (cube_abs (.inl hq)).1⟩
    have hy := sideways_mem hq.2.1
    obtain ⟨t, ht, hp⟩ := W.surjOn (show 1 + sideways (q 1) / 32 ∈ Icc (-7 : ℝ) 7 from
      ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩)
    exact ⟨t, by rw [W.curve_lower t ht, hp, bandMap, (bandChart_sides hq.2.2).1 hq.1]⟩

theorem sense_mul (x : ℝ) : ((W.sense : ℤ) : ℝ) * (((W.sense : ℤ) : ℝ) * x) = x := by
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul]

/-- The parallel meets the band in its upper side only. -/
theorem preimage_upper : W.bandMap ⁻¹' range (L.pushOff j 1) ∩ bandCube = bandSide 1 := by
  ext q
  constructor
  · rintro ⟨⟨t, ht⟩, hq⟩
    rw [W.pushOff_upper zero_le_one (by norm_num), ofReal_one, one_mul] at ht
    obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ ht
    simp only at h1 h2
    have hflat : turnFactor ((W.sense : ℤ) * t) = 1 :=
      (turnFactor_eq_one (n := m) (by rw [← h1]; exact bandChart_time_abs_lt q)).1
    rw [hflat] at h2
    have he : bandChart q = point (bandChart q).1 1 0 := Prod.ext rfl (by simp [point, ← h2])
    obtain ⟨h0, h3, -⟩ := eq_of_bandChart_upper he
    have hz : sideways (q 2) = sideways 0 := by rw [sideways_zero]; linarith
    exact ⟨h0, hq 1, strictMono_sideways.injective hz⟩
  · intro hq
    refine ⟨⟨(W.sense : ℤ) * (sideways (q 1) / 32), ?_⟩, (cube_abs (.inr hq)).1⟩
    have hy := sideways_mem hq.2.1
    rw [← (W.chart_parallel _).1, bandMap, (bandChart_sides hq.2.2).2 hq.1,
      (turnFactor_eq_one (n := 0) (x := sideways (q 1) / 32) (by
        push_cast
        rw [add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
        linarith)).1]

theorem notMem_cube_lower {x : ℝ} (h : W.chart (0, (x : ℂ) - I) ∉ W.bandMap '' bandCube) :
    2 / 32 < |x - 1| := by
  by_contra hle
  obtain ⟨y, hy, hv⟩ := exists_sideways_eq (r := 32 * (x - 1))
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith [not_lt.1 hle])
  refine h ⟨!₂[-1, y, 0], (cube_abs (.inl ⟨by simp, by simpa using hy, by simp⟩)).1, ?_⟩
  rw [bandMap, (bandChart_sides (q := !₂[-1, y, 0]) (by simp)).1 (by simp)]
  congr 2
  simp [hv]

theorem notMem_cube_upper {x : ℝ} {n : ℤ}
    (h : W.chart (x, turnFactor x) ∉ W.bandMap '' bandCube) : 2 / 32 < |x + n| := by
  by_contra hle
  obtain ⟨y, hy, hv⟩ := exists_sideways_eq (r := 32 * (x + n))
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith [not_lt.1 hle])
  refine h ⟨!₂[1, y, 0], (cube_abs (.inr ⟨by simp, by simpa using hy, by simp⟩)).1, ?_⟩
  rw [bandMap, (bandChart_sides (q := !₂[1, y, 0]) (by simp)).2 (by simp),
    (turnFactor_eq_one (x := x) (n := n) (by linarith [not_lt.1 hle])).1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hv]
  rw [show 32 * (x + (n : ℝ)) / 32 = x + n by ring, W.chart_add_int]

theorem arc_mem_of_corner {u : ℝ}
    (hu : u ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∪ Icc (61 / 2 : ℝ) (63 / 2)) :
    W.chart (turn (bandPoint u)) ∈ W.bandMap '' bandCube := by
  obtain ⟨q, n, hq, he⟩ := exists_bandChart_eq hu
  refine ⟨q, hq, ?_⟩
  have h1 : (turn (bandPoint u)).1 = (bandChart q).1 + n := by rw [he]; rfl
  have hflat : turnFactor (bandPoint u).1 = 1 :=
    (turnFactor_eq_one (n := -n) (by
      rw [he]; simpa [point] using bandChart_time_abs_lt q)).1
  have h2 : (turn (bandPoint u)).2 = (bandChart q).2 := by
    rw [turn, hflat, one_mul, he]
    exact Complex.re_add_im _
  exact (W.chart_congr h1 h2).1.symm

/-- Off the band the slid curve runs along the two curves with their framings, and conversely. -/
theorem arc_outside {t : ℝ}
    (h : W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam) t ∉ W.bandMap '' bandCube) :
    (∃ s, W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam) t = L.curve i s ∧
        W.arcFraming ((fun u => turn (bandPoint u)) ∘ bandParam)
          ((fun u => turnField (bandPoint u) (bandField u)) ∘ bandParam) t = L.framing i s) ∨
      ∃ s, W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam) t = L.pushOff j 1 s ∧
        W.arcFraming ((fun u => turn (bandPoint u)) ∘ bandParam)
          ((fun u => turnField (bandPoint u) (bandField u)) ∘ bandParam) t = L.framing j s := by
  rcases W.band_cases t with ⟨-, hc, hf⟩ | ⟨n, hn, hc, hf⟩
  · exact .inl ⟨t, hc, hf⟩
  rw [hc] at h
  set u := bandParam (W.pos (t - n)) with hu
  by_cases hout : u ≤ -(1 / 2) ∨ 63 / 2 ≤ u
  · obtain ⟨h1, h2, s, hs, hp⟩ := W.arc_eq_straight hn hout
    refine .inl ⟨s, ?_, ?_⟩
    · rw [hc, h1, W.curve_lower s hs, hp]
    · rw [hf, h2, W.framing_lower s hs, hp]
  · rw [not_or, not_le, not_le] at hout
    by_cases hmid : u ∈ Icc (1 / 2 : ℝ) (61 / 2)
    · obtain ⟨h1, h2⟩ := turn_bandPoint_of_mid hmid.1 hmid.2
      obtain ⟨e1, e2⟩ := W.chart_parallel (bandTime u)
      exact .inr ⟨_, by rw [hc, h1, e1], by rw [hf, h2, h1, e2]⟩
    · refine absurd (W.arc_mem_of_corner ?_) h
      rcases not_and_or.1 hmid with h' | h' <;> rw [not_le] at h'
      · exact .inl ⟨hout.1.le, h'.le⟩
      · exact .inr ⟨h'.le, hout.2.le⟩

theorem sub_intCast_periodic {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Periodic f 1) (t : ℝ)
    (n : ℤ) : f (t - n) = f t := by simpa using hf.sub_int_mul_eq n (x := t)

theorem lower_subset {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ range (L.curve i))
    (h : x ∉ W.bandMap '' bandCube) :
    x ∈ range (W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam)) := by
  obtain ⟨t, rfl⟩ := hx
  rcases W.band_cases t with ⟨-, hc, -⟩ | ⟨n, hn, -, -⟩
  · exact ⟨t, hc⟩
  rcases le_or_gt 6 |W.pos (t - n)| with h6 | h6
  · exact ⟨t, by rw [W.arcCurve_eq isArc_band hn, (W.chart_arc_eq isArc_band hn h6).1,
      sub_intCast_periodic (L.periodic i)]⟩
  rw [← sub_intCast_periodic (L.periodic i) t n, W.curve_lower _ hn] at h ⊢
  set s := W.pos (t - n)
  have hs := W.notMem_cube_lower h
  rw [abs_lt] at h6
  obtain ⟨u, hu, hus, hur⟩ : ∃ u, (u ≤ -(1 / 2) ∨ 63 / 2 ≤ u) ∧ LayerCrossing.bandSide u = s ∧
      u ∈ Icc (-(447 / 2) : ℝ) (381 / 2) := by
    rcases lt_abs.1 hs with h' | h'
    · exact ⟨32 * (s - 1) + 61 / 2, .inr (by linarith),
        by rw [bandSide_of_ge (by linarith)]; ring, by linarith, by linarith⟩
    · exact ⟨32 * (s - 1) + 1 / 2, .inl (by linarith),
        by rw [bandSide_of_le (by linarith)]; ring, by linarith, by linarith⟩
  obtain ⟨t', ht', rfl⟩ := W.exists_time hur
  refine ⟨t', ?_⟩
  rw [W.arcCurve_eq (n := 0) isArc_band (by simpa using ht')]
  obtain ⟨h1, -, -⟩ := W.arc_eq_straight (t := t') (n := 0) (by simpa using ht') (by simpa using hu)
  simp only [Int.cast_zero, sub_zero] at h1 ⊢
  exact h1.trans (by rw [hus])

theorem upper_subset {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ range (L.pushOff j 1))
    (h : x ∉ W.bandMap '' bandCube) :
    x ∈ range (W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam)) := by
  obtain ⟨t, rfl⟩ := hx
  rw [← W.sense_mul t, ← (W.chart_parallel _).1] at h ⊢
  set r := ((W.sense : ℤ) : ℝ) * t
  set T := r + ((-(⌈r⌉) : ℤ) : ℝ) with hT
  have hT0 : T ≤ 0 := by rw [hT]; push_cast; linarith [Int.le_ceil r]
  have hT1 : -1 < T := by rw [hT]; push_cast; linarith [Int.ceil_lt_add_one r]
  have hTeq : W.chart (T, turnFactor T) = W.chart (r, turnFactor r) :=
    (W.chart_congr (x := (r, turnFactor r)) (y := (T, turnFactor T)) (n := -⌈r⌉) hT
      (by simp only [hT, turnFactor_add_int])).1
  rw [← hTeq] at h ⊢
  have h0 := W.notMem_cube_upper (n := 0) h
  have h1 := W.notMem_cube_upper (n := 1) h
  push_cast at h0 h1
  rw [add_zero, abs_of_nonpos hT0] at h0
  rw [abs_of_pos (by linarith : (0 : ℝ) < T + 1)] at h1
  have hu1 : (1 / 2 : ℝ) ≤ -(32 * T) - 1 / 2 := by linarith
  have hu2 : -(32 * T) - 1 / 2 ≤ (61 / 2 : ℝ) := by linarith
  obtain ⟨t', ht', he⟩ := W.exists_time (u := -(32 * T) - 1 / 2) ⟨by linarith, by linarith⟩
  refine ⟨t', ?_⟩
  rw [W.arcCurve_eq (n := 0) isArc_band (by simpa using ht')]
  simp only [comp_apply, Int.cast_zero, sub_zero, he, (turn_bandPoint_of_mid hu1 hu2).1,
    bandTime_of_mid hu1 hu2]
  rw [show -(-(32 * T) - 1 / 2 + 1 / 2) / 32 = T by ring]

theorem arc_in_cube {q : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : W.bandMap q = W.arcCurve ((fun u => turn (bandPoint u)) ∘ bandParam) t) :
    q 1 ≠ 0 ∧ q 2 = 0 ∧ ∃ k : ℝ, 0 < k ∧
      W.arcFraming ((fun u => turn (bandPoint u)) ∘ bandParam)
        ((fun u => turnField (bandPoint u) (bandField u)) ∘ bandParam) t =
        k • fderiv ℝ W.bandMap q (EuclideanSpace.single 2 1) := by
  rcases W.band_cases t with ⟨hout, hc, -⟩ | ⟨n, hn, hc, hf⟩
  · rw [hc] at h
    obtain ⟨m, hm⟩ := W.lower_close t _ (norm_bandChart_snd_lt q).le h.symm
    exact absurd hm (hout m)
  rw [hc] at h
  set u := bandParam (W.pos (t - n))
  obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ h.symm
  have h1' : (bandChart q).1 = bandTime u + m := by
    simpa [turn, bandPoint_apply, point] using h1
  obtain ⟨hflat, hd⟩ := turnFactor_eq_one (x := bandTime u) (n := m)
    (by rw [← h1']; exact bandChart_time_abs_lt q)
  have h2' : (bandChart q).2 = (point (bandTime u) (LayerCrossing.bandSide u) (bandHeight u)).2 := by
    rw [← h2]
    simp [turn, bandPoint_apply, point, hflat]
  have he : bandChart q = point (bandTime u + m) (LayerCrossing.bandSide u) (bandHeight u) :=
    Prod.ext h1' h2'
  obtain ⟨hy, hz, hA⟩ := mem_band_of_bandChart_eq he
  refine ⟨hy, hz, ?_⟩
  rw [hf]
  refine W.fderiv_bandMap_vertical (n := -m) hz ?_ h2 ?_
  · rw [h1']; push_cast; simp [turn, bandPoint_apply, point]
  · simp [turnField, bandPoint_apply, bandField, point, hflat, hd, hA]

include W in
/-- The framing pushes the upper component along an annulus off the other components. -/
theorem isParallelWidth : L.IsParallelWidth j 1 := by
  have hs : ((W.sense : ℤ) : ℝ) ≠ 0 := by simp
  refine ⟨one_pos, fun r hr t => ?_, fun r hr r' hr' t u h => ?_, fun k hk r hr t u h => ?_⟩
  · have hK : HasDerivAt (fun v : ℝ => (((W.sense : ℤ) : ℝ) * v,
        (r : ℂ) * turnFactor ((W.sense : ℤ) * v)))
        (((W.sense : ℤ) : ℝ),
          deriv (fun v : ℝ => (r : ℂ) * turnFactor ((W.sense : ℤ) * v)) t) t := by
      refine HasDerivAt.prodMk (by simpa using (hasDerivAt_id' t).const_mul ((W.sense : ℤ) : ℝ)) ?_
      exact ((contDiff_const.mul (contDiff_turnFactor.comp
        (contDiff_const.mul contDiff_id))).differentiable (by simp) t).hasDerivAt
    have hd : deriv (L.pushOff j r) t =
        fderiv ℝ W.chart (((W.sense : ℤ) : ℝ) * t, (r : ℂ) * turnFactor ((W.sense : ℤ) * t))
          (((W.sense : ℤ) : ℝ),
            deriv (fun v : ℝ => (r : ℂ) * turnFactor ((W.sense : ℤ) * v)) t) := by
      rw [show L.pushOff j r = fun v => W.chart (((W.sense : ℤ) : ℝ) * v,
        (r : ℂ) * turnFactor ((W.sense : ℤ) * v)) from funext fun v =>
          W.pushOff_upper hr.1 (by linarith [hr.2]) v]
      exact ((W.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hK).deriv
    rw [hd, W.framing_upper, ← W.fderiv_chart_across (w := (r : ℂ) * turnFactor ((W.sense : ℤ) * t))
      (by rw [norm_mul, norm_turnFactor, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1]; linarith [hr.2]), LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have e := W.injective_fderiv _ (hab.trans (map_zero _).symm)
    have ha : a = 0 := by simpa [hs] using congrArg Prod.fst e
    subst ha
    simpa [turnFactor] using congrArg Prod.snd e
  · rw [W.pushOff_upper hr.1 (by linarith [hr.2]), W.pushOff_upper hr'.1 (by linarith [hr'.2])] at h
    obtain ⟨h2, n, h1⟩ := W.injective_mod _ _ h
    simp only at h1 h2
    rw [h1, turnFactor_add_int] at h2
    refine ⟨by exact_mod_cast mul_right_cancel₀ (turnFactor_ne_zero _) h2, (W.sense : ℤ) * n, ?_⟩
    have := congrArg (((W.sense : ℤ) : ℝ) * ·) h1
    simp only [W.sense_mul, mul_add] at this
    push_cast
    exact this
  · have hle : ‖(r : ℂ) * turnFactor ((W.sense : ℤ) * t)‖ ≤ 8 := by
      rw [norm_mul, norm_turnFactor, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1]
      linarith [hr.2]
    rw [W.pushOff_upper hr.1 (by linarith [hr.2])] at h
    rcases eq_or_ne k i with rfl | hki
    · obtain ⟨n, hn⟩ := W.lower_close u _ hle h.symm
      rw [← sub_intCast_periodic (L.periodic k) u n, W.curve_lower _ hn] at h
      obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ h
      simp only at h1 h2
      rw [(turnFactor_eq_one (x := ((W.sense : ℤ) : ℝ) * t) (n := m) (by rw [← h1]; norm_num)).1]
        at h2
      simpa using congrArg im h2
    · exact W.others k hki hk u _ hle h.symm

theorem disjoint_cube {k : Fin L.numComponents} (hk : k ≠ i) :
    Disjoint (range (L.curve k)) (W.bandMap '' bandCube) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨q, -, he⟩
  rcases eq_or_ne k j with rfl | hkj
  · rw [W.curve_upper] at he
    have := congrArg re (W.injective_mod _ _ he).1
    exact (bandChart_side_pos q).ne' (by simpa using this)
  · exact W.others k hk hkj t _ (norm_bandChart_snd_lt q).le he.symm

/-- The band slide at a crossing. -/
theorem isBandSlide : L.IsBandSlide (W.arcLink isArc_band) := by
  refine ⟨Equiv.refl _, i, j, 1, W.bandMap, W.ne, W.isParallelWidth,
    W.contDiff_chart.comp contDiff_bandChart, W.injective_bandMap, fun q => ?_, fun k hk => ?_,
    fun k hk => W.disjoint_cube hk, W.preimage_lower, W.preimage_upper, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · intro u v huv
    rw [W.fderiv_bandMap_apply, W.fderiv_bandMap_apply] at huv
    exact injective_fderiv_bandChart q (W.injective_fderiv _ huv)
  · exact ⟨SpatialFramedLink.replace_curve_of_ne _ hk,
      SpatialFramedLink.replace_framing_of_ne _ hk⟩
  · rintro r ⟨hr0, hr1⟩ t q - hq he
    rw [W.pushOff_upper hr0 (by linarith)] at he
    obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ he.symm
    simp only at h1 h2
    rw [(turnFactor_eq_one (x := ((W.sense : ℤ) : ℝ) * t) (n := m)
      (by rw [← h1]; exact bandChart_time_abs_lt q)).1, mul_one] at h2
    obtain ⟨-, h3, -⟩ := eq_of_bandChart_upper (q := q) (t := (bandChart q).1) (r := r)
      (Prod.ext rfl (by rw [← h2]; simp [point]))
    rw [hq, sideways_zero] at h3
    linarith
  · erw [SpatialFramedLink.replace_curve_self]
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      rcases W.arc_outside hx with ⟨s, hs, -⟩ | ⟨s, hs, -⟩
      · exact .inl ⟨s, hs.symm⟩
      · exact .inr ⟨s, hs.symm⟩
    · rintro ⟨hx | hx, hn⟩
      · exact ⟨W.lower_subset hx hn, hn⟩
      · exact ⟨W.upper_subset hx hn, hn⟩
  · erw [SpatialFramedLink.replace_curve_self]
    rintro q ⟨⟨t, ht⟩, -⟩
    obtain ⟨h1, h2, -⟩ := W.arc_in_cube ht.symm
    exact ⟨h1, h2⟩
  · intro t q hq he
    have hmem : q ∈ bandSide (-1) := W.preimage_lower ▸ ⟨⟨t, he.symm⟩, hq⟩
    obtain ⟨n, hn⟩ := W.lower_close t _ (norm_bandChart_snd_lt q).le he.symm
    rw [← sub_intCast_periodic (L.periodic i) t n, W.curve_lower _ hn] at he
    obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ he
    rw [← sub_intCast_periodic (L.isFraming i).periodic t n, W.framing_lower _ hn]
    exact W.fderiv_bandMap_vertical (n := m) hmem.2.2 h1 h2.symm
      (by simp [point, hmem.1, climb_neg_one])
  · intro t q hq he
    have hmem : q ∈ bandSide 1 := W.preimage_upper ▸ ⟨⟨t, he.symm⟩, hq⟩
    obtain ⟨e1, e2⟩ := W.chart_parallel (((W.sense : ℤ) : ℝ) * t)
    rw [W.sense_mul] at e1 e2
    rw [← e1] at he
    obtain ⟨h2, m, h1⟩ := W.injective_mod _ _ he
    rw [← e2]
    refine W.fderiv_bandMap_vertical (n := m) hmem.2.2 h1 h2.symm ?_
    simp only at h1 h2
    rw [(turnFactor_eq_one (x := ((W.sense : ℤ) : ℝ) * t) (n := -m)
      (by rw [h1]; push_cast; simpa using bandChart_time_abs_lt q)).1]
    simp [point, hmem.1, climb_one]
  · intro t q hq he
    erw [SpatialFramedLink.replace_curve_self] at he
    erw [SpatialFramedLink.replace_framing_self]
    exact (W.arc_in_cube he).2.2
  · intro t s ht he
    erw [SpatialFramedLink.replace_curve_self] at ht he
    erw [SpatialFramedLink.replace_framing_self]
    refine ⟨1, one_pos, ?_⟩
    rcases W.arc_outside ht with ⟨s', h1, h2⟩ | ⟨s', h1, -⟩
    · obtain ⟨m, hm⟩ := (L.eq_imp i i _ _ (h1.symm.trans he)).2
      rw [one_smul, h2, hm]
      simpa using ((L.isFraming i).periodic.int_mul m s').symm
    · exact absurd (h1.symm.trans he) (W.isParallelWidth.2.2.2 i W.ne 1 ⟨zero_le_one, le_rfl⟩ s' s)
  · intro t s ht he
    erw [SpatialFramedLink.replace_curve_self] at ht he
    erw [SpatialFramedLink.replace_framing_self]
    refine ⟨1, one_pos, ?_⟩
    rcases W.arc_outside ht with ⟨s', h1, -⟩ | ⟨s', h1, h2⟩
    · exact absurd (he.symm.trans h1) (W.isParallelWidth.2.2.2 i W.ne 1 ⟨zero_le_one, le_rfl⟩ s s')
    · obtain ⟨-, m, hm⟩ := W.isParallelWidth.2.2.1 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
        s' s (h1.symm.trans he)
      rw [one_smul, h2, hm]
      simpa using ((L.isFraming j).periodic.int_mul m s').symm

/-- The link with the arch over the core is Kirby equivalent to the original one. -/
theorem isKirbyEquivalent_archLink :
    L.IsKirbyEquivalent (W.arcLink (isArc_graph ⟨zero_le_one, le_rfl⟩)) :=
  .rel _ _ (.inr (.inr (.inr ⟨L, W.arcLink isArc_band,
    (SpatialFramedLink.isIsotopic_refl L).isIsotopicUnoriented, W.isBandSlide,
    W.isIsotopic_bandLink_archLink.isIsotopicUnoriented⟩)))

end CrossingWindow

end Canon
