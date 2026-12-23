import Canon.Lemmas.RibbonTangleFunctor.StraightBands
import Canon.Lemmas.RibbonTangleFunctor.Turns
import Canon.Lemmas.Topology.RibbonTangle.CupCap
import Canon.Topology.Knot.RibbonTangle.Functor.Elementary

/-!
# Pictures of cups and caps

The standard cup and the standard cap have pictures that can be deformed into the arcs of the
duality of a point.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_picture_of_turn`: the statement.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonTangle Real
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

/-- The places of the edges of a strip of half turns in the chart that carries its ends to `1 / 4`
and `3 / 4`. -/
def turnPlace (t : ℝ) : ℝ := 1 / 2 - arctan (cos (π * stdStep t)) / π

/-- The depth of the edges of a strip of half turns with ends at the distance `r` from the axis. -/
def turnDepth (r t : ℝ) : ℝ := stdDepth t + r / 2 * sin (π * stdStep t)

/-- The derivative of the places. -/
theorem hasDerivAt_turnPlace (t : ℝ) : HasDerivAt turnPlace
    (1 / (1 + cos (π * stdStep t) ^ 2) * sin (π * stdStep t) * stdSlope t) t := by
  have h1 : HasDerivAt (fun t => π * stdStep t) (π * stdSlope t) t :=
    (hasDerivAt_stdStep t).const_mul π
  refine (((h1.cos.arctan).div_const π).const_sub (1 / 2)).congr_deriv ?_
  field_simp

/-- The derivative of the depth. -/
theorem hasDerivAt_turnDepth (r t : ℝ) : HasDerivAt (turnDepth r)
    ((1 - 2 * stdStep t + stdSlope t * (1 - 2 * t)) +
      r / 2 * (cos (π * stdStep t) * (π * stdSlope t))) t :=
  (hasDerivAt_stdDepth t).add ((((hasDerivAt_stdStep t).const_mul π).sin).const_mul (r / 2))

/-- The edges of a strip of half turns are arcs that turn once. -/
theorem isTurn_turn {r : ℝ} (hr : 0 < r) (hr' : r < 1) : IsTurn turnPlace (turnDepth r) where
  contDiff_place := contDiff_const.sub ((contDiff_arctan.comp (contDiff_cos.comp
    (contDiff_const.mul (contDiff_stdStep (n := ⊤))))).div_const _)
  contDiff_depth := by
    have := (contDiff_stdStep (n := ⊤))
    unfold turnDepth stdDepth
    fun_prop
  start := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    rw [turnPlace, stdStep_of_le ht.le, mul_zero, cos_zero, arctan_one]
    field_simp
    norm_num
  finish := by
    filter_upwards [lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
    rw [turnPlace, stdStep_of_ge ht.le, mul_one, cos_pi, arctan_neg, arctan_one]
    field_simp
    norm_num
  depth_start := by simp [turnDepth, stdDepth, stdStep_of_le]
  depth_finish := by
    rw [turnDepth, stdDepth, stdStep_of_ge (by norm_num)]
    norm_num
  mem t := by
    have h1 := neg_pi_div_two_lt_arctan (cos (π * stdStep t))
    have h2 := arctan_lt_pi_div_two (cos (π * stdStep t))
    have h3 : arctan (cos (π * stdStep t)) / π < 1 / 2 := by rw [div_lt_iff₀ pi_pos]; linarith
    have h4 : -(1 / 2) < arctan (cos (π * stdStep t)) / π := by rw [lt_div_iff₀ pi_pos]; linarith
    constructor <;> unfold turnPlace <;> linarith
  depth_lt t := by
    have h1 := stdDepth_le_half t
    have h2 := sin_le_one (π * stdStep t)
    unfold turnDepth
    nlinarith
  before t ht := by
    have h1 := cos_pos_of_lt ht
    have h2 := stdStep_lt_half ht
    have h3 := stdSlope_nonneg t
    refine ⟨?_, ?_⟩
    · have := div_pos (arctan_pos.2 h1) pi_pos
      unfold turnPlace
      linarith
    · rw [(hasDerivAt_turnDepth r t).deriv]
      have h4 := mul_nonneg h3 (show 0 ≤ 1 - 2 * t by linarith)
      have h5 : 0 ≤ r / 2 * (cos (π * stdStep t) * (π * stdSlope t)) := by positivity
      linarith
  middle := by
    refine ⟨?_, ?_⟩
    · rw [turnPlace, stdStep_half, mul_one_div, cos_pi_div_two, arctan_zero, zero_div, sub_zero]
    · rw [(hasDerivAt_turnPlace _).deriv, stdStep_half, mul_one_div, cos_pi_div_two, sin_pi_div_two,
        stdSlope_half]
      norm_num
  after t ht := by
    have h0 : 1 - t < 1 / 2 := by linarith
    have h1 := cos_pos_of_lt h0
    have h2 := stdStep_lt_half h0
    have h3 := stdSlope_nonneg t
    rw [stdStep_one_sub] at h1 h2
    rw [mul_sub, mul_one, cos_pi_sub, neg_pos] at h1
    refine ⟨?_, ?_⟩
    · have := div_neg_of_neg_of_pos (arctan_lt_zero.2 h1) pi_pos
      unfold turnPlace
      linarith
    · rw [(hasDerivAt_turnDepth r t).deriv]
      have h4 := mul_nonneg h3 (show 0 ≤ 2 * t - 1 by linarith)
      have h5 : 0 ≤ r / 2 * (-cos (π * stdStep t) * (π * stdSlope t)) := by
        have := neg_pos.2 h1
        positivity
      nlinarith

variable {V : Type u} {K : RibbonTangle V} {top d : Bool}

/-- The distance from the axis of the ends of the edge `s = 0` of a strip of half turns. -/
def turnRadius (top d : Bool) : ℝ := 1 / 2 - outward top * outward d / 4

/-- The edge of a strip of half turns, and the fact that the strip faces the front there. -/
theorem edge_turn {b : Fin K.bands} (h : ∀ p : I × I,
      K.toFun (.inl (b, p)) =
        _root_.RibbonTangle.turn (-outward top) ((along d p).1, (along d p).2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    K.edge (.inl b) t = (1 / 2 - turnRadius top d * cos (π * stdStep (stdCrossHeight d t)), 0,
      level top - outward top * turnDepth (turnRadius top d) (stdCrossHeight d t)) ∧
      det3 (deriv (K.edge (.inl b)) t) (K.side (.inl b) t) (0, -1, 0) < 0 := by
  let g : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    _root_.RibbonTangle.turn (-outward top) (stdCrossHeight d p.1, stdCrossHeight d p.2)
  have hg : ContDiff ℝ ∞ g := (contDiff_turn _).comp
    (((contDiff_stdCrossHeight d).comp contDiff_fst).prodMk
      ((contDiff_stdCrossHeight d).comp contDiff_snd))
  have hl : (1 - -outward top) / 2 = level top := by cases top <;> norm_num [outward, level]
  have hr : 1 / 2 - -outward top * stdOffset (stdCrossHeight d 0) = turnRadius top d := by
    cases d <;> cases top <;> norm_num [stdOffset, stdCrossHeight, turnRadius, outward]
  have h0 : ∀ t, g (t, 0) = (1 / 2 - turnRadius top d * cos (π * stdStep (stdCrossHeight d t)), 0,
      level top - outward top * turnDepth (turnRadius top d) (stdCrossHeight d t)) := by
    intro t
    simp only [g, _root_.RibbonTangle.turn, hl, hr, turnDepth]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  have hh : HasDerivAt (stdCrossHeight d) (outward d) t := hasDerivAt_stdCrossHeight d t
  obtain ⟨w, hw⟩ : ∃ w, w = stdCrossHeight d t := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r, r = turnRadius top d := ⟨_, rfl⟩
  rw [← hr'] at h0 hr ⊢
  have hS : HasDerivAt (fun t => stdStep (stdCrossHeight d t)) (stdSlope w * outward d) t :=
    hw ▸ (hasDerivAt_stdStep (stdCrossHeight d t)).comp t hh
  have hT : HasDerivAt (fun t => turnDepth r (stdCrossHeight d t)) ((1 - 2 * stdStep w +
      stdSlope w * (1 - 2 * w) + r / 2 * (cos (π * stdStep w) * (π * stdSlope w))) * outward d) t :=
    hw ▸ (hasDerivAt_turnDepth r (stdCrossHeight d t)).comp t hh
  have hv : HasDerivAt (fun t => g (t, 0)) (r * (sin (π * stdStep w) * (π * stdSlope w)) *
      outward d, 0, -(outward top * ((1 - 2 * stdStep w + stdSlope w * (1 - 2 * w) +
        r / 2 * (cos (π * stdStep w) * (π * stdSlope w))) * outward d))) t := by
    have h1 := (hS.const_mul π).cos
    rw [← hw] at h1
    simp only [h0]
    exact (((h1.const_mul r).const_sub (1 / 2)).congr_deriv (by ring)).prodMk
      ((hasDerivAt_const t (0 : ℝ)).prodMk ((hT.const_mul (outward top)).const_sub (level top)))
  have hs : HasDerivAt (fun s => g (t, s)) (-(outward top * outward d / 2 * cos (π * stdStep w)), 0,
      -(outward d / 4 * sin (π * stdStep w))) 0 := by
    have h1 : HasDerivAt (fun s => 1 / 2 - -outward top * stdOffset (stdCrossHeight d s))
        (outward top * outward d / 2) 0 :=
      ((((hasDerivAt_stdOffset _).comp 0 (hasDerivAt_stdCrossHeight d 0)).const_mul
        (-outward top)).const_sub (1 / 2)).congr_deriv (by unfold outward; ring)
    have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
    rw [hw]
    refine HasDerivAt.prodMk ((h1.mul_const (cos (π * stdStep (stdCrossHeight d t)))).const_sub _)
      (HasDerivAt.prodMk (hasDerivAt_const _ _) ?_)
    refine (((((h1.div_const 2).mul_const (sin (π * stdStep (stdCrossHeight d t)))).const_add
      (stdDepth (stdCrossHeight d t))).const_mul (-outward top)).const_add _).congr_deriv ?_
    linear_combination (-outward d / 4 * sin (π * stdStep (stdCrossHeight d t))) * ho
  obtain ⟨h1, h2, h3⟩ := edge_of_strip (hg.differentiable (by simp)) (fun p => (h p).trans (by
    cases d <;> rfl)) ht hv hs
  refine ⟨h1.trans (h0 t), ?_⟩
  rw [h2, h3]
  have hr0 : 0 < r := by
    rw [hr', turnRadius]
    cases top <;> cases d <;> norm_num [outward]
  have h4 := halfTurn_transverse hr0 w
  have h5 := sin_sq_add_cos_sq (π * stdStep w)
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hd : outward d * outward d = 1 := by cases d <;> simp [outward]
  have h6 : det3 (r * (sin (π * stdStep w) * (π * stdSlope w)) *
      outward d, 0, -(outward top * ((1 - 2 * stdStep w + stdSlope w * (1 - 2 * w) +
        r / 2 * (cos (π * stdStep w) * (π * stdSlope w))) * outward d)))
      (-(outward top * outward d / 2 * cos (π * stdStep w)), 0,
        -(outward d / 4 * sin (π * stdStep w))) (0, -1, 0) =
      -(1 / 2) * (π * stdSlope w * r / 2 + (1 - 2 * stdStep w + stdSlope w * (1 - 2 * w)) *
        cos (π * stdStep w)) := by
    simp only [det3]
    linear_combination (-(r * (π * stdSlope w) * sin (π * stdStep w) ^ 2 / 4) -
      outward top * outward top * cos (π * stdStep w) / 2 * (1 - 2 * stdStep w + stdSlope w *
        (1 - 2 * w) + r / 2 * (cos (π * stdStep w) * (π * stdSlope w)))) * hd -
      cos (π * stdStep w) / 2 * (1 - 2 * stdStep w + stdSlope w * (1 - 2 * w) +
        r / 2 * (cos (π * stdStep w) * (π * stdSlope w))) * ho -
      (r * (π * stdSlope w) / 4) * h5
  rw [h6]
  linarith

/-- The chart that carries the points at the distance `r` from the axis `x = 1 / 2` to `1 / 4` and
`3 / 4`. -/
def turnChart (r : ℝ) (p : ℝ × ℝ) : ℝ := 1 / 2 + arctan ((p.1 - 1 / 2) / r) / π

/-- The chart increases along the rows. -/
theorem isIncreasing_turnChart {r : ℝ} (hr : 0 < r) : IsIncreasing (turnChart r) where
  contDiff := contDiff_const.add ((contDiff_arctan.comp
    ((contDiff_fst.sub contDiff_const).div_const _)).div_const _)
  mem p := by
    have h1 := neg_pi_div_two_lt_arctan ((p.1 - 1 / 2) / r)
    have h2 := arctan_lt_pi_div_two ((p.1 - 1 / 2) / r)
    have h3 : arctan ((p.1 - 1 / 2) / r) / π < 1 / 2 := by rw [div_lt_iff₀ pi_pos]; linarith
    have h4 : -(1 / 2) < arctan ((p.1 - 1 / 2) / r) / π := by rw [lt_div_iff₀ pi_pos]; linarith
    constructor <;> unfold turnChart <;> linarith
  increasing p := by
    have h1 : HasDerivAt (fun x => 1 / 2 + arctan ((x - 1 / 2) / r) / π) _ p.1 :=
      ((((hasDerivAt_id p.1).sub_const (1 / 2)).div_const r).arctan.div_const π).const_add (1 / 2)
    have h2 : HasFDerivAt (turnChart r) _ p := h1.hasFDerivAt.comp p hasFDerivAt_fst
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    positivity

/-- The radius of the edge of a strip of half turns is positive and less than `1`. -/
theorem turnRadius_mem (top d : Bool) : turnRadius top d ∈ Ioo (0 : ℝ) 1 := by
  cases top <;> cases d <;> norm_num [turnRadius, outward]

variable {s t : List (V × Bool)} {A B : Boundary V} {a : V}

/-- The chart of a strip of half turns. -/
theorem isChart_turnChart (hfar : (if top then s else t) = [])
    (hnear : (if top then t else s) = [(a, d != top), (a, d == top)])
    (hAB : IsTurnBoundary A B top (!d) a) : IsChart s t A B (turnChart (turnRadius top d)) := by
  have h0 : IsLevelChart [] (if top then A else B) (!top) (turnChart (turnRadius top d)) :=
    ⟨fun k => k.elim0, hAB.1.trans (range_eq_empty (ι := Fin 0) _).symm, fun k => k.elim0⟩
  have h1 : IsLevelChart [(a, d != top), (a, d == top)] (if top then B else A) top
      (turnChart (turnRadius top d)) := by
    refine ⟨![1 / 4, 3 / 4], ?_, fun k => Filter.Eventually.of_forall fun z => ?_⟩
    · rw [IsReading, hAB.2]
      refine Set.ext fun z => Iff.trans ?_ (Fin.exists_fin_two (p := fun k => _ = z)).symm
      cases d <;> cases top <;> simp [eq_comm]
    · have h2 : ∀ x, (x - 1 / 2) / turnRadius top d = -1 → turnChart (turnRadius top d) (x, z) =
          1 / 4 := fun x hx => by
        rw [turnChart, hx, arctan_neg, arctan_one]
        field_simp
        norm_num
      have h3 : ∀ x, (x - 1 / 2) / turnRadius top d = 1 → turnChart (turnRadius top d) (x, z) =
          3 / 4 := fun x hx => by
        rw [turnChart, hx, arctan_one]
        field_simp
        norm_num
      match k with
      | 0 => exact h2 _ (by cases top <;> cases d <;> norm_num [edgeEnd, turnRadius, outward])
      | 1 => exact h3 _ (by cases top <;> cases d <;> norm_num [edgeEnd, turnRadius, outward])
  have h2 := isIncreasing_turnChart (turnRadius_mem top d).1
  cases top
  · obtain rfl : s = _ := hnear
    obtain rfl : t = _ := hfar
    exact ⟨h2, h1, h0⟩
  · obtain rfl : s = _ := hfar
    obtain rfl : t = _ := hnear
    exact ⟨h2, h0, h1⟩

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {u : ℝ × ℝ → ℝ}
  {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The figure of the picture of a ribbon tangle with one band and no annulus. -/
theorem figure_diagram_single (hu : IsChart K.source K.target A B u) (hN : K.IsNormalField N)
    (hK : K.annuli = 0) (e : Fin 1 ≃ Fin K.bands) {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, slabMap u (K.edge (.inl (e 0)) t) = γ t ∧
      fderiv ℝ (slabMap u) (K.edge (.inl (e 0)) t) (N (K.edge (.inl (e 0)) t)) = ν t) :
    (K.diagram hu hN.isFramedStrands).figure = curveFigure γ ν (-1) (K.label (.inl (e 0))) := by
  have hδ : ContDiff ℝ ∞ fun t => slabMap u (K.edge (.inl (e 0)) t) :=
    (contDiff_slabMap hu.contDiff).comp (K.contDiff_edge _)
  refine Eq.trans ?_ (curveFigureOn_congr zero_lt_one (hδ.differentiable (by simp)) hγ
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) (-1) (K.label (.inl (e 0))))
  have h1 : ∀ t (a b r : ℝ), (slabMap u (K.edge (.inl (e 0)) t),
      -fderiv ℝ (slabMap u) (K.edge (.inl (e 0)) t) (a • deriv (K.edge (.inl (e 0))) t),
      fderiv ℝ (slabMap u) (K.edge (.inl (e 0)) t) (b • N (K.edge (.inl (e 0)) t) +
        r • deriv (K.edge (.inl (e 0))) t), K.label (.inl (e 0))) =
      (slabMap u (K.edge (.inl (e 0)) t),
        (a * -1) • deriv (fun t => slabMap u (K.edge (.inl (e 0)) t)) t,
        b • fderiv ℝ (slabMap u) (K.edge (.inl (e 0)) t) (N (K.edge (.inl (e 0)) t)) +
          r • deriv (fun t => slabMap u (K.edge (.inl (e 0)) t)) t, K.label (.inl (e 0))) := by
    intro t a b r
    rw [deriv_slabMap_comp hu.contDiff (K.contDiff_edge _)]
    simp
  rw [strandFigure_diagram]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨c | j, t, ht, a, ha, b, hb, r, rfl⟩
    · obtain ⟨i, rfl⟩ := e.surjective c
      obtain rfl := Subsingleton.elim i 0
      exact ⟨t, ht, a, ha, b, hb, r, h1 t a b r⟩
    · exact (Fin.cast hK j).elim0
  · rintro ⟨t, ht, a, ha, b, hb, r, rfl⟩
    exact ⟨.inl (e 0), t, ht, a, ha, b, hb, r, (h1 t a b r).symm⟩

/-- **The picture of a strip of half turns.** -/
theorem exists_picture_of_turn (hfar : (if top then K.source else K.target) = [])
    (hnear : (if top then K.target else K.source) = [(a, d != top), (a, d == top)])
    (hK : K.annuli = 0) (e : Fin 1 ≃ Fin K.bands) (h : ∀ i (p : I × I),
      K.toFun (.inl (e i, p)) =
        _root_.RibbonTangle.turn (-outward top) ((along d p).1, (along d p).2))
    (hAB : IsTurnBoundary A B top (!d) a) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ D D' : Diagram A B, K.IsPicture D ∧
      D'.figure = arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward d) a ∧ D.IsDeformableTo D' := by
  have hu := isChart_turnChart hfar hnear hAB
  have hN : K.IsNormalField fun _ => (0, -1, 0) := by
    refine isNormalField_front fun c t ht => ?_
    rcases c with b | j
    · obtain ⟨i, rfl⟩ := e.surjective b
      exact (edge_turn (h i) ht).2
    · exact (Fin.cast hK j).elim0
  have hlab : K.label (.inl (e 0)) = a := by
    obtain ⟨hk, h1⟩ := getElem_of_end (K := K) (b := e 0) (e := false) (top := top)
      (k := if d then 0 else 1) (by
        rw [h]
        cases top <;> cases d <;> norm_num [_root_.RibbonTangle.turn, along, ribbonEnd, outward,
          stdOffset, stdDepth, level, stdStep_of_le, stdStep_of_ge])
    have h2 := h1.symm.trans (List.getElem_of_eq hnear hk)
    cases d <;> exact congrArg Prod.fst h2
  have hr := turnRadius_mem top d
  obtain ⟨D', hD'⟩ := (isTurn_arc.isGood hAB).exists_diagram hA hB
  refine ⟨K.diagram hu hN.isFramedStrands, D', ⟨_, _, hu, hN, figure_diagram hu hN⟩,
    (figure_of_turnCurves hD').trans (Eq.trans (by cases d <;> simp [outward])
      (arcFigure_centre top _ a).symm), isDeformableTo_of_isTurn (isTurn_turn hr.1 hr.2) isTurn_arc
        hAB hA hB ?_ (figure_of_turnCurves hD')⟩
  have h1 : Differentiable ℝ (turnArc top turnPlace (turnDepth (turnRadius top d))) := by
    have h2 := isTurn_turn hr.1 hr.2
    exact (contDiff_const.prodMk (h2.contDiff_place.prodMk (contDiff_const.sub
      (contDiff_const.mul h2.contDiff_depth)))).differentiable (n := ∞) (by simp)
  refine (figure_diagram_single hu hN hK e (γ := fun t => turnArc top turnPlace
    (turnDepth (turnRadius top d)) (stdCrossHeight d t)) (ν := fun _ => (1, 0, 0))
    (h1.comp ((contDiff_stdCrossHeight d).differentiable (by simp))) fun t ht => ?_).trans ?_
  · rw [(edge_turn (h 0) ht).1, fderiv_slabMap hu.contDiff]
    refine ⟨Prod.ext slabDepth_zero (Prod.ext ?_ rfl),
      Prod.ext (by simp) (Prod.ext (map_zero (fderiv ℝ _ _)) rfl)⟩
    show turnChart _ (_, _) = turnPlace _
    rw [turnChart, turnPlace, sub_sub_cancel_left, neg_div, mul_div_cancel_left₀ _ hr.1.ne',
      arctan_neg, neg_div, sub_eq_add_neg]
  · rw [hlab]
    cases d
    · have h3 := curveFigure_comp_affine_rev zero_lt_one (turnArc top turnPlace
        (turnDepth (turnRadius top false))) (fun _ => (1, 0, 0)) (-1) a
      simpa [stdCrossHeight, curveFigure, outward] using h3
    · rfl

end ComparisonTheorems.RibbonTangleFunctor

end
