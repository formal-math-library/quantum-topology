import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Profiles
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs through a crossing

Round a component of a framed link a chart gives coordinates `(t, w)`: the time along it and the
position across it. Another component runs straight below it at time `0`. Replacing the straight
segment by an arc of the chart gives a framed link, and smooth families of arcs give isotopies.

## Main definitions

* `CrossingWindow L i j`: the chart round `j` and the segment of `i` in it;
* `LayerCrossing.IsArc J V`: a framed arc which may replace the segment;
* `CrossingWindow.arcLink`: the link with the segment replaced.
-/

noncomputable section

open Set Function Filter Complex
open scoped ContDiff Topology

namespace Canon

namespace LayerCrossing

/-- A framed arc in the coordinates of a crossing: straight below the core at integral times
outside `[-6, 6]`, inside within distance `8` of the core and off it. -/
structure IsArc (J V : ℝ → ℝ × ℂ) : Prop where
  contDiff_curve : ContDiff ℝ ∞ J
  contDiff_field : ContDiff ℝ ∞ V
  straight : ∀ p, 6 ≤ |p| → (∃ n : ℤ, J p = ((n : ℝ), (p : ℂ) - I)) ∧ V p = (-1, 0)
  norm_le : ∀ p, |p| ≤ 6 → ‖(J p).2‖ ≤ 8
  ne_zero : ∀ p, (J p).2 ≠ 0
  injective : ∀ p q (n : ℤ), (J q).1 = (J p).1 + n → (J q).2 = (J p).2 → p = q
  deriv_ne_zero : ∀ p, deriv J p ≠ 0
  ne_smul : ∀ p (r : ℝ), V p ≠ r • deriv J p

end LayerCrossing

/-- The component `i` of a framed link runs straight below the component `j` in a chart round the
latter which is affine across it near it, and nothing else comes near. -/
structure CrossingWindow (L : SpatialFramedLink) (i j : Fin L.numComponents) where
  /-- The chart. -/
  chart : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The ends of the interval in which `i` crosses. -/
  start : ℝ
  stop : ℝ
  /-- A closed interval inside, containing all the times at which `i` is close to `j`. -/
  innerStart : ℝ
  innerStop : ℝ
  /-- The position of `i` across `j`. -/
  pos : ℝ → ℝ
  /-- The direction of `j` in the chart. -/
  sense : ℤˣ
  ne : i ≠ j
  contDiff_chart : ContDiff ℝ ∞ chart
  periodic_chart : ∀ t w, chart (t + 1, w) = chart (t, w)
  injective_mod : ∀ x y, chart x = chart y → x.2 = y.2 ∧ ∃ n : ℤ, y.1 = x.1 + n
  injective_fderiv : ∀ x, Injective (fderiv ℝ chart x)
  affine : ∀ t w, ‖w‖ ≤ 8 → chart (t, w) = chart (t, 0) + fderiv ℝ chart (t, 0) (0, w)
  start_lt : start < innerStart
  inner_le : innerStart ≤ innerStop
  lt_stop : innerStop < stop
  stop_lt : stop < start + 1
  contDiffOn_pos : ContDiffOn ℝ ∞ pos (Ioo start stop)
  deriv_pos_ne_zero : ∀ t ∈ Ioo start stop, deriv pos t ≠ 0
  mem_inner : ∀ t ∈ Ioo start stop, |pos t| < 7 → t ∈ Icc innerStart innerStop
  surjOn : SurjOn pos (Ioo start stop) (Icc (-7) 7)
  curve_lower : ∀ t ∈ Ioo start stop, L.curve i t = chart (0, (pos t : ℂ) - I)
  framing_lower : ∀ t ∈ Ioo start stop,
    L.framing i t = fderiv ℝ chart (0, (pos t : ℂ) - I) (-1, 0)
  lower_close : ∀ t x, ‖x.2‖ ≤ 8 → L.curve i t = chart x → ∃ n : ℤ, t - n ∈ Ioo start stop
  curve_upper : ∀ t, L.curve j t = chart ((sense : ℤ) * t, 0)
  framing_upper : ∀ t, L.framing j t = fderiv ℝ chart ((sense : ℤ) * t, 0)
    (0, exp ((2 * Real.pi * LayerCrossing.phase ((sense : ℤ) * t) : ℝ) * I))
  others : ∀ k, k ≠ i → k ≠ j → ∀ t x, ‖x.2‖ ≤ 8 → L.curve k t ≠ chart x

namespace CrossingWindow

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} (W : CrossingWindow L i j)

open LayerCrossing

theorem chart_add_int (t : ℝ) (w : ℂ) (n : ℤ) : W.chart (t + n, w) = W.chart (t, w) := by
  have h := (show Periodic
    (fun u => W.chart (u, w)) 1 from fun u => W.periodic_chart u w).int_mul n t
  simpa using h

theorem fderiv_chart_add_int (t : ℝ) (w : ℂ) (n : ℤ) :
    fderiv ℝ W.chart (t + n, w) = fderiv ℝ W.chart (t, w) := by
  rw [show ((t + n : ℝ), w) = (t, w) + ((n : ℝ), (0 : ℂ)) by simp, ← fderiv_comp_add_right]
  exact congrArg (fderiv ℝ · (t, w)) (funext fun x => by
    rw [show x + ((n : ℝ), (0 : ℂ)) = (x.1 + n, x.2) from Prod.ext rfl (add_zero _)]
    exact W.chart_add_int _ _ _)

theorem injOn_pos : InjOn W.pos (Ioo W.start W.stop) := by
  intro x hx y hy h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hlt
      (W.contDiffOn_pos.continuousOn.mono fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩) h
    exact W.deriv_pos_ne_zero z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hd
  · obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hlt
      (W.contDiffOn_pos.continuousOn.mono fun t ht => ⟨hy.1.trans_le ht.1,
        ht.2.trans_lt hx.2⟩) h.symm
    exact W.deriv_pos_ne_zero z ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩ hd

/-- A function on the crossing interval continued by another one. -/
def glue (f g : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if W.start + Int.fract (t - W.start) ∈ Icc W.innerStart W.innerStop then
    f (W.start + Int.fract (t - W.start)) else g t

variable {f g : ℝ → EuclideanSpace ℝ (Fin 3)}

theorem glue_eq_of_mem (hg : Periodic g 1)
    (hfg : ∀ t ∈ Ioo W.start W.stop, t ∉ Icc W.innerStart W.innerStop → f t = g t)
    {t : ℝ} {n : ℤ} (h : t - n ∈ Ioo W.start W.stop) : W.glue f g t = f (t - n) := by
  have hf : W.start + Int.fract (t - W.start) = t - n := by
    have : Int.fract (t - W.start) = t - n - W.start := by
      rw [show t - W.start = t - n - W.start + (n : ℤ) by ring, Int.fract_add_intCast]
      exact Int.fract_eq_self.2 ⟨by linarith [h.1], by linarith [h.2, W.stop_lt]⟩
    linarith
  rw [glue, hf]
  split_ifs with hin
  · rfl
  · rw [hfg _ h hin]
    simpa using (hg.sub_int_mul_eq n (x := t)).symm

theorem glue_eq_right {t : ℝ} (h : ∀ n : ℤ, t - n ∉ Icc W.innerStart W.innerStop) :
    W.glue f g t = g t := by
  refine if_neg ?_
  have := h ⌊t - W.start⌋
  rwa [show t - (⌊t - W.start⌋ : ℝ) = W.start + Int.fract (t - W.start) by
    rw [Int.fract]; ring] at this

theorem periodic_glue (hg : Periodic g 1) : Periodic (W.glue f g) 1 := fun t => by
  simp only [glue, show t + 1 - W.start = t - W.start + 1 by ring, Int.fract_add_one, hg t]

/-- Every time is a time of the crossing or has a neighbourhood free of the inner interval. -/
theorem mem_window_or (t : ℝ) : (∃ n : ℤ, t - n ∈ Ioo W.start W.stop) ∨
    ∀ᶠ u : ℝ in 𝓝 t, ∀ n : ℤ, u - n ∉ Icc W.innerStart W.innerStop := by
  set m := ⌊t - W.start⌋
  have h1 : (m : ℝ) ≤ t - W.start := Int.floor_le _
  have h2 : t - W.start < m + 1 := Int.lt_floor_add_one _
  by_cases h : t - m ∈ Icc W.innerStart W.innerStop
  · exact .inl ⟨m, W.start_lt.trans_le h.1, h.2.trans_lt W.lt_stop⟩
  · right
    rcases not_and_or.1 h with h | h <;> rw [not_le] at h
    · filter_upwards [Ioo_mem_nhds (show W.innerStop + m - 1 < t by
          linarith [W.lt_stop, W.stop_lt]) (show t < W.innerStart + m by linarith)] with u hu n hn
      have h3 : (n : ℝ) < m := by linarith [hn.1, hu.2]
      have h4 : (n : ℝ) ≤ m - 1 := by exact_mod_cast Int.le_sub_one_iff.2 (Int.cast_lt.1 h3)
      linarith [hn.2, hu.1]
    · filter_upwards [Ioo_mem_nhds (show W.innerStop + m < t by linarith)
          (show t < W.innerStart + m + 1 by linarith [W.start_lt])] with u hu n hn
      have h3 : (m : ℝ) < n := by linarith [hn.2, hu.1]
      have h4 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 h3)
      linarith [hn.1, hu.2]

/-- A smooth family on the crossing interval continued by a smooth periodic function is smooth. -/
theorem contDiff_glue {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Ioo W.start W.stop)) (hg : ContDiff ℝ ∞ g)
    (hg1 : Periodic g 1)
    (hfg : ∀ u, ∀ t ∈ Ioo W.start W.stop, t ∉ Icc W.innerStart W.innerStop → f u t = g t) :
    ContDiff ℝ ∞ (uncurry fun u => W.glue (f u) g) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases W.mem_window_or x.2 with ⟨n, hn⟩ | h
  · have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => uncurry f (p.1, p.2 - n)) x :=
      (hf.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hn⟩)).comp x
        (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_snd.sub continuous_const).isOpen_preimage _ isOpen_Ioo).mem_nhds
      (show x ∈ (fun p : ℝ × ℝ => p.2 - n) ⁻¹' Ioo W.start W.stop from hn)] with p hp
    exact W.glue_eq_of_mem hg1 (hfg p.1) hp
  · refine (hg.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with p hp
    exact W.glue_eq_right hp

/-- The curve of the component `i` with the segment replaced by an arc. -/
def arcCurve (J : ℝ → ℝ × ℂ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  W.glue (fun t => W.chart (J (W.pos t))) (L.curve i)

/-- The framing of the component `i` with the segment replaced by a framed arc. -/
def arcFraming (J V : ℝ → ℝ × ℂ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  W.glue (fun t => fderiv ℝ W.chart (J (W.pos t)) (V (W.pos t))) (L.framing i)

variable {J V : ℝ → ℝ × ℂ}

theorem chart_arc_eq (h : IsArc J V) {t : ℝ} (ht : t ∈ Ioo W.start W.stop) (h6 : 6 ≤ |W.pos t|) :
    W.chart (J (W.pos t)) = L.curve i t ∧
      fderiv ℝ W.chart (J (W.pos t)) (V (W.pos t)) = L.framing i t := by
  obtain ⟨⟨n, hn⟩, hV⟩ := h.straight _ h6
  rw [hn, hV, W.curve_lower t ht, W.framing_lower t ht, show ((n : ℝ)) = 0 + n by ring,
    W.chart_add_int, W.fderiv_chart_add_int]
  exact ⟨rfl, rfl⟩

theorem six_le_abs_pos {t : ℝ} (ht : t ∈ Ioo W.start W.stop)
    (hin : t ∉ Icc W.innerStart W.innerStop) : 6 ≤ |W.pos t| := by
  by_contra h
  exact hin (W.mem_inner t ht (by linarith))

theorem arcCurve_eq (h : IsArc J V) {t : ℝ} {n : ℤ} (ht : t - n ∈ Ioo W.start W.stop) :
    W.arcCurve J t = W.chart (J (W.pos (t - n))) :=
  W.glue_eq_of_mem (L.periodic i)
    (fun _ hu hin => (W.chart_arc_eq h hu (W.six_le_abs_pos hu hin)).1) ht

theorem arcFraming_eq (h : IsArc J V) {t : ℝ} {n : ℤ} (ht : t - n ∈ Ioo W.start W.stop) :
    W.arcFraming J V t = fderiv ℝ W.chart (J (W.pos (t - n))) (V (W.pos (t - n))) :=
  W.glue_eq_of_mem (L.isFraming i).periodic
    (fun _ hu hin => (W.chart_arc_eq h hu (W.six_le_abs_pos hu hin)).2) ht

theorem arcCurve_eq_curve {t : ℝ} (h : ∀ n : ℤ, t - n ∉ Ioo W.start W.stop) :
    W.arcCurve J t = L.curve i t :=
  W.glue_eq_right fun n hn => h n ⟨W.start_lt.trans_le hn.1, hn.2.trans_lt W.lt_stop⟩

theorem contDiff_arcCurve {J V : ℝ → ℝ → ℝ × ℂ} (hJ : ContDiff ℝ ∞ (uncurry J))
    (h : ∀ u, IsArc (J u) (V u)) : ContDiff ℝ ∞ (uncurry fun u => W.arcCurve (J u)) :=
  W.contDiff_glue ((W.contDiff_chart.comp hJ).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      (W.contDiffOn_pos.comp contDiff_snd.contDiffOn fun _ hp => hp.2))) (L.smooth i) (L.periodic i)
    fun u _ ht hin => (W.chart_arc_eq (h u) ht (W.six_le_abs_pos ht hin)).1

theorem contDiff_arcFraming {J V : ℝ → ℝ → ℝ × ℂ} (hJ : ContDiff ℝ ∞ (uncurry J))
    (hV : ContDiff ℝ ∞ (uncurry V)) (h : ∀ u, IsArc (J u) (V u)) :
    ContDiff ℝ ∞ (uncurry fun u => W.arcFraming (J u) (V u)) :=
  W.contDiff_glue ((((W.contDiff_chart.fderiv_right le_rfl).comp hJ).clm_apply hV).comp_contDiffOn
      (contDiff_fst.contDiffOn.prodMk
        (W.contDiffOn_pos.comp contDiff_snd.contDiffOn fun _ hp => hp.2)))
    (L.isFraming i).smooth (L.isFraming i).periodic
    fun u _ ht hin => (W.chart_arc_eq (h u) ht (W.six_le_abs_pos ht hin)).2

theorem hasDerivAt_arcCurve (h : IsArc J V) {t : ℝ} {n : ℤ} (ht : t - n ∈ Ioo W.start W.stop) :
    HasDerivAt (W.arcCurve J)
      (fderiv ℝ W.chart (J (W.pos (t - n))) (deriv W.pos (t - n) • deriv J (W.pos (t - n)))) t := by
  have hp : HasDerivAt (fun u => W.pos (u - n)) (deriv W.pos (t - n)) t := by
    exact (((W.contDiffOn_pos.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt.comp t
        ((hasDerivAt_id' t).sub_const (n : ℝ))).congr_deriv (mul_one _)
  have hJ : HasDerivAt J (deriv J (W.pos (t - n))) (W.pos (t - n)) :=
    (h.contDiff_curve.differentiable (by simp) _).hasDerivAt
  refine (((W.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hJ.scomp t hp))).congr_of_eventuallyEq ?_
  filter_upwards [((continuous_id.sub continuous_const).isOpen_preimage _ isOpen_Ioo).mem_nhds
    (show t ∈ (fun u : ℝ => u - n) ⁻¹' Ioo W.start W.stop from ht)] with u hu
  exact W.arcCurve_eq h hu

theorem deriv_arcCurve_out {t : ℝ} (h : ∀ᶠ u : ℝ in 𝓝 t, ∀ n : ℤ,
    u - n ∉ Icc W.innerStart W.innerStop) :
    deriv (W.arcCurve J) t = deriv (L.curve i) t :=
  EventuallyEq.deriv_eq (h.mono fun _ hu => W.glue_eq_right hu)

/-- A framed arc may stand in the place of the segment. -/
theorem fitsAt_arc (h : IsArc J V) :
    SpatialFramedLink.FitsAt L i (W.arcCurve J) (W.arcFraming J V) := by
  have hc := W.contDiff_arcCurve (J := fun _ => J) (V := fun _ => V)
    (h.contDiff_curve.comp contDiff_snd) fun _ => h
  have hf := W.contDiff_arcFraming (J := fun _ => J) (V := fun _ => V)
    (h.contDiff_curve.comp contDiff_snd) (h.contDiff_field.comp contDiff_snd) fun _ => h
  refine
    { smooth := hc.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
      periodic := W.periodic_glue (L.periodic i)
      deriv_ne_zero := fun t h0 => ?_
      eq_imp := fun s t hst => ?_
      ne_curve := fun k hk s t hst => ?_
      isFraming := ⟨hf.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id),
        W.periodic_glue (L.isFraming i).periodic, fun t r hr => ?_⟩ }
  · rcases W.mem_window_or t with ⟨n, hn⟩ | hout
    · rw [(W.hasDerivAt_arcCurve h hn).deriv] at h0
      have := W.injective_fderiv _ (h0.trans (map_zero _).symm)
      exact h.deriv_ne_zero _ ((smul_eq_zero.1 this).resolve_left (W.deriv_pos_ne_zero _ hn))
    · exact L.deriv_ne_zero i t (by rwa [W.deriv_arcCurve_out hout] at h0)
  · have key : ∀ (s t : ℝ) (n : ℤ), s - n ∈ Ioo W.start W.stop →
        (∀ m : ℤ, t - m ∉ Ioo W.start W.stop) → W.arcCurve J s = W.arcCurve J t → False := by
      intro s t n hn hout he
      rw [W.arcCurve_eq h hn, W.arcCurve_eq_curve hout] at he
      rcases le_or_gt 6 |W.pos (s - n)| with h6 | h6
      · rw [(W.chart_arc_eq h hn h6).1] at he
        obtain ⟨k, hk⟩ := (L.eq_imp i i _ _ he).2
        exact hout k (by rwa [show t - k = s - n by linarith])
      · obtain ⟨m, hm⟩ := W.lower_close t _ (h.norm_le _ h6.le) he.symm
        exact hout m hm
    by_cases hs : ∃ n : ℤ, s - n ∈ Ioo W.start W.stop
    · obtain ⟨n, hn⟩ := hs
      by_cases ht : ∃ m : ℤ, t - m ∈ Ioo W.start W.stop
      · obtain ⟨m, hm⟩ := ht
        rw [W.arcCurve_eq h hn, W.arcCurve_eq h hm] at hst
        obtain ⟨h2, k, h1⟩ := W.injective_mod _ _ hst
        have := W.injOn_pos hn hm (h.injective _ _ k h1 h2.symm)
        exact ⟨m - n, by push_cast; linarith⟩
      · exact (key s t n hn (not_exists.1 ht) hst).elim
    · by_cases ht : ∃ m : ℤ, t - m ∈ Ioo W.start W.stop
      · obtain ⟨m, hm⟩ := ht
        exact (key t s m hm (not_exists.1 hs) hst.symm).elim
      · rw [W.arcCurve_eq_curve (not_exists.1 hs), W.arcCurve_eq_curve (not_exists.1 ht)] at hst
        exact (L.eq_imp i i _ _ hst).2
  · by_cases hs : ∃ n : ℤ, s - n ∈ Ioo W.start W.stop
    · obtain ⟨n, hn⟩ := hs
      rw [W.arcCurve_eq h hn] at hst
      rcases le_or_gt 6 |W.pos (s - n)| with h6 | h6
      · rw [(W.chart_arc_eq h hn h6).1] at hst
        exact hk (L.eq_imp i k _ _ hst).1.symm
      · rcases eq_or_ne k j with rfl | hkj
        · rw [W.curve_upper] at hst
          exact h.ne_zero _ (W.injective_mod _ _ hst).1
        · exact W.others k hk hkj t _ (h.norm_le _ h6.le) hst.symm
    · rw [W.arcCurve_eq_curve (not_exists.1 hs)] at hst
      exact hk (L.eq_imp i k _ _ hst).1.symm
  · rcases W.mem_window_or t with ⟨n, hn⟩ | hout
    · rw [W.arcFraming_eq h hn, (W.hasDerivAt_arcCurve h hn).deriv, ← map_smul] at hr
      exact h.ne_smul _ (r * deriv W.pos (t - n)) (by rw [W.injective_fderiv _ hr, smul_smul])
    · rw [W.deriv_arcCurve_out hout,
        show W.arcFraming J V t = L.framing i t from W.glue_eq_right hout.self_of_nhds] at hr
      exact (L.isFraming i).ne_smul_deriv t r hr

/-- The link with the segment replaced by a framed arc. -/
def arcLink (h : IsArc J V) : SpatialFramedLink := SpatialFramedLink.replace (W.fitsAt_arc h)

/-- A smooth family of framed arcs gives isotopic links. -/
theorem isIsotopic_arcLink_of_family {J V : ℝ → ℝ → ℝ × ℂ} (hJ : ContDiff ℝ ∞ (uncurry J))
    (hV : ContDiff ℝ ∞ (uncurry V)) (h : ∀ u, IsArc (J u) (V u)) {J₀ V₀ J₁ V₁ : ℝ → ℝ × ℂ}
    (h₀ : IsArc J₀ V₀) (h₁ : IsArc J₁ V₁) (e₀ : J 0 = J₀) (f₀ : V 0 = V₀) (e₁ : J 1 = J₁)
    (f₁ : V 1 = V₁) : (W.arcLink h₀).IsIsotopic (W.arcLink h₁) :=
  SpatialFramedLink.isIsotopic_replace (W.contDiff_arcCurve hJ h) (W.contDiff_arcFraming hJ hV h)
    (fun u => W.fitsAt_arc (h u)) (W.fitsAt_arc h₀) (W.fitsAt_arc h₁)
    (congrArg W.arcCurve e₀) (congrArg₂ W.arcFraming e₀ f₀) (congrArg W.arcCurve e₁)
    (congrArg₂ W.arcFraming e₁ f₁)

end CrossingWindow

end Canon
