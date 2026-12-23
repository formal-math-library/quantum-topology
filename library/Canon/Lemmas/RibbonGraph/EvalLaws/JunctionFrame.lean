/-
The framing of the junction of a chord with the two legs of an arc.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionFamily

/-!
# The framing of the curves of a junction

Let `J` be an arc that crosses the square of a chart along a chord, with the data of its
junction with the two legs outside the square (`RibbonGraphB.ArcJunction`). The framings of the
curves of the junction are nowhere tangent to the curves:

* in the first half of the time the curve is the arc, and its framing is a mean of the framing
  of the arc and of the normal vector of the chart, which lie on one side of the chart
  (`RibbonGraphB.ArcJunction.linearIndependent_of_le_half`);
* in the second half of the time, between the two splices, the curve is a curve of the chart
  framed by the normal vector of the chart
  (`RibbonGraphB.ArcJunction.linearIndependent_of_mem`);
* in the second half of the time, in the two splices, the curve and its framing are those of the
  spliced curves of the two corners, for which the statement is assumed
  (`RibbonGraphB.ArcJunction.linearIndependent_curve_frame`).
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- A non-zero vector of the plane of two vectors and a vector off that plane are
independent. -/
theorem linearIndependent_of_det3_ne_zero {a b f : ℝ × ℝ × ℝ} {x y : ℝ}
    (hxy : x • a + y • b ≠ 0) (hf : det3 a b f ≠ 0) :
    LinearIndependent ℝ ![x • a + y • b, f] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e := congrArg (det3Last a b) hst
  simp only [map_add, map_smul, det3Last_apply, det3_self_outer, det3_self_right, smul_eq_mul,
    mul_zero, add_zero, zero_add, map_zero] at e
  have ht : t = 0 := (mul_eq_zero.1 e).resolve_right hf
  rw [ht, zero_smul, add_zero] at hst
  exact ⟨(smul_eq_zero.1 hst).resolve_right hxy, ht⟩

/-- A pair of vectors stays independent when the first is multiplied by a non-zero number. -/
theorem linearIndependent_smul_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {x y : E}
    (h : LinearIndependent ℝ ![x, y]) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ ![c • x, y] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  rw [smul_smul] at hst
  obtain ⟨h1, h2⟩ := h (s * c) t hst
  exact ⟨(mul_eq_zero.1 h1).resolve_right hc, h2⟩

namespace ArcJunction

variable (J : ArcJunction)

/-- The velocity of the arc inside the square, through the partial derivatives of the chart. -/
theorem deriv_γ_of_mem {v : ℝ} (hv : v ∈ Ioo J.lo J.hi) :
    deriv J.γ v = (deriv J.Q v * (J.x₁ - J.x₀)) •
        fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (1, 0) +
      deriv J.Q v • fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (0, 1) := by
  have hev : J.γ =ᶠ[𝓝 v] fun v => J.K (chord J.x₀ J.x₁ (J.Q v)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
    exact J.arc v' ⟨hv'.1.le, hv'.2.le⟩
  have hQ : HasDerivAt J.Q (deriv J.Q v) v :=
    (J.contDiff_Q.differentiable (by simp) v).hasDerivAt
  have hc : HasDerivAt (fun v => chord J.x₀ J.x₁ (J.Q v))
      (deriv J.Q v * (J.x₁ - J.x₀), deriv J.Q v) v := by
    refine HasDerivAt.prodMk ?_ hQ
    simpa using (hQ.mul_const (J.x₁ - J.x₀)).const_add J.x₀
  have hK : HasFDerivAt J.K (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)))
      (chord J.x₀ J.x₁ (J.Q v)) := (J.contDiff_K.differentiable (by simp) _).hasFDerivAt
  have hd : deriv (fun v => J.K (chord J.x₀ J.x₁ (J.Q v))) v =
      fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (deriv J.Q v * (J.x₁ - J.x₀), deriv J.Q v) :=
    (hK.comp_hasDerivAt v hc).deriv
  rw [hev.deriv_eq, hd, fderiv_apply_eq_partials]

/-- **The framing in the first half of the time.** The curve is the arc, and its framing is a
mean of the framing of the arc and of the normal vector of the chart, on the front side of the
chart: it is not tangent to the curve. -/
theorem linearIndependent_of_le_half {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ 1 / 2)
    {v : ℝ} (hv : v ∈ Ioo J.lo J.hi) :
    LinearIndependent ℝ ![deriv (fun v => J.curve δ (u, v)) v, J.frame δ (u, v)] := by
  have hv' : v ∈ Icc J.lo J.hi := ⟨hv.1.le, hv.2.le⟩
  have hp : chord J.x₀ J.x₁ (J.Q v) ∈ unitSquare := by
    rw [← J.path_zero]
    exact J.path_mem_unitSquare ⟨le_rfl, zero_le_one⟩ hv'
  have hcurve : (fun v => J.curve δ (u, v)) = J.γ := funext fun v => J.curve_of_le_half hδ hu v
  have hind := linearIndependent_partials (J.immersion _ hp)
  have hQ := J.deriv_Q_pos v hv'
  rw [hcurve, J.deriv_γ_of_mem hv]
  refine linearIndependent_of_det3_ne_zero ?_ ?_
  · -- the velocity of the arc does not vanish
    rw [← fderiv_apply_eq_partials J.K _ (deriv J.Q v * (J.x₁ - J.x₀), deriv J.Q v)]
    intro h0
    have h1 := J.immersion _ hp (h0.trans (map_zero _).symm)
    exact hQ.ne' (congrArg Prod.snd h1)
  · -- the framing is on the front side of the chart
    have hw0 : 0 ≤ smoothStep 0 (1 / 2) u * J.blend δ v :=
      mul_nonneg (smoothStep_nonneg _ _ _) (J.blend_nonneg δ v)
    have hw1 : smoothStep 0 (1 / 2) u * J.blend δ v ≤ 1 :=
      mul_le_one₀ (smoothStep_le_one _ _ _) (J.blend_nonneg δ v) (J.blend_le_one δ v)
    have hfront := J.front v hv'
    have hcross := det3_cross3_pos hind
    have hframe : J.frame δ (u, v) = J.ν v + (smoothStep 0 (1 / 2) u * J.blend δ v) •
        (cross3 (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (1, 0))
          (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (0, 1)) - J.ν v) := by
      show J.ν v + _ • (chartNormal J.K (J.path (smoothStep (1 / 2) 1 u) v) - J.ν v) = _
      rw [smoothStep_of_le (by norm_num) hu, J.path_zero, chartNormal]
    have hdet : det3 (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (1, 0))
        (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (0, 1)) (J.frame δ (u, v)) =
        (1 - smoothStep 0 (1 / 2) u * J.blend δ v) *
          det3 (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (1, 0))
            (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (0, 1)) (J.ν v) +
        smoothStep 0 (1 / 2) u * J.blend δ v *
          det3 (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (1, 0))
            (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (0, 1))
            (cross3 (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (1, 0))
              (fderiv ℝ J.K (chord J.x₀ J.x₁ (J.Q v)) (0, 1))) := by
      rw [hframe, ← det3Last_apply, map_add, map_smul, map_sub]
      simp only [det3Last_apply, smul_eq_mul]
      ring
    rw [hdet]
    exact (lt_of_lt_of_le (lt_min hfront hcross)
      (le_mean hw0 hw1 (min_le_left _ _) (min_le_right _ _))).ne'

/-- **The framing in the second half of the time, between the splices.** The curve is a curve
of the chart and its framing is the normal vector of the chart: it is not tangent to the
curve. -/
theorem linearIndependent_of_mem {δ u : ℝ} (hδ : 0 < δ) (hu : 1 / 2 ≤ u) {v : ℝ}
    (h₁ : J.lo + 2 * δ * J.botLen < v) (h₂ : v < J.hi - 2 * δ * J.topLen) :
    LinearIndependent ℝ ![deriv (fun v => J.curve δ (u, v)) v, J.frame δ (u, v)] := by
  have hσ : smoothStep (1 / 2) 1 u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hb := mul_pos (mul_pos two_pos hδ) J.botLen_pos
  have ht := mul_pos (mul_pos two_pos hδ) J.topLen_pos
  have hv : v ∈ Icc J.lo J.hi := ⟨by linarith, by linarith⟩
  have hev : (fun v => J.curve δ (u, v)) =ᶠ[𝓝 v]
      fun v => J.K (J.path (smoothStep (1 / 2) 1 u) v) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show v ∈ Ioo _ _ from ⟨h₁, h₂⟩)] with v' hv'
    exact J.curve_of_mem hδ u hv'.1.le hv'.2.le
  have hpath : DifferentiableAt ℝ (fun v => J.path (smoothStep (1 / 2) 1 u) v) v :=
    ((J.contDiff_path.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) v
  rw [hev.deriv_eq, J.frame_of_mem hδ hu h₁.le h₂.le]
  refine linearIndependent_deriv_chartNormal (J.contDiff_K.differentiable (by simp) _)
    (J.immersion _ (J.path_mem_unitSquare hσ hv)) hpath ?_
  intro h0
  have hsnd : HasDerivAt (fun v => (J.path (smoothStep (1 / 2) 1 u) v).2)
      (deriv (fun v => J.path (smoothStep (1 / 2) 1 u) v) v).2 v := by
    simpa using hpath.hasDerivAt.hasFDerivAt.snd.hasDerivAt
  have hpos := J.deriv_path_snd_pos hσ hv
  rw [hsnd.deriv, h0] at hpos
  exact lt_irrefl _ hpos

/-- **The framings of the curves of a junction are not tangent to the curves.** Suppose that
in the two corners the spliced framings are not tangent to the spliced curves, for all paths of
the family and all splicing widths `δ` with `2 * δ` at most `ηb`, at the bottom base, and at
most `ηt`, at the top base. Then for such a width, small enough for the two splices to be
disjoint, the framing of every curve of the junction is not tangent to the curve, between the
times `δ` of the two legs. -/
theorem linearIndependent_curve_frame {ηb ηt : ℝ}
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηb → ∀ t ∈ Icc 0 (2 * δ),
      LinearIndependent ℝ ![deriv (spliced δ J.botArc
          fun t => J.K (J.path u (J.lo + t * J.botLen))) t,
        spliced δ J.botFrame (fun t => chartNormal J.K (J.path u (J.lo + t * J.botLen))) t])
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηt → ∀ t ∈ Icc 0 (2 * δ),
      LinearIndependent ℝ ![deriv (spliced δ J.topArc
          fun t => J.K (J.path u (J.hi - t * J.topLen))) t,
        spliced δ J.topFrame (fun t => chartNormal J.K (J.path u (J.hi - t * J.topLen))) t])
    {δ : ℝ} (hδ : 0 < δ) (hδb : 2 * δ ≤ ηb) (hδt : 2 * δ ≤ ηt)
    (hδ' : 2 * δ * J.botLen + 2 * δ * J.topLen < J.hi - J.lo) (u : ℝ)
    {v : ℝ} (hv : v ∈ Icc (J.lo + δ * J.botLen) (J.hi - δ * J.topLen)) :
    LinearIndependent ℝ ![deriv (fun v => J.curve δ (u, v)) v, J.frame δ (u, v)] := by
  have hB := J.botLen_pos
  have hT := J.topLen_pos
  have hδB := mul_pos hδ hB
  have hδT := mul_pos hδ hT
  rcases le_or_gt u (1 / 2) with hu2 | hu2
  · exact J.linearIndependent_of_le_half hδ hu2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hσ : smoothStep (1 / 2) 1 u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  rcases le_or_gt v (J.lo + 2 * δ * J.botLen) with hv1 | hv1
  · -- the corner at the bottom base
    have ht' : (v - J.lo) / J.botLen ∈ Icc 0 (2 * δ) := by
      rw [mem_Icc, le_div_iff₀ hB, div_le_iff₀ hB]
      constructor <;> linarith [hv.1]
    have hLI := hb _ hσ δ hδ hδb _ ht'
    have hd : HasDerivAt (spliced δ J.botArc
        fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen)))
        (deriv (spliced δ J.botArc
          fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen)))
          ((v - J.lo) / J.botLen)) ((v - J.lo) / J.botLen) :=
      (differentiableAt_of_deriv_ne_zero (hLI.ne_zero 0)).hasDerivAt
    have hev : (fun v => J.curve δ (u, v)) =ᶠ[𝓝 v] fun v => spliced δ J.botArc
        (fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen)))
        ((v - J.lo) / J.botLen) := by
      filter_upwards [Iio_mem_nhds (show v < J.hi - 2 * δ * J.topLen by linarith)] with v' hv'
      have e : v' = J.lo + (v' - J.lo) / J.botLen * J.botLen := by
        rw [div_mul_cancel₀ _ hB.ne']
        ring
      have h := J.curve_bot hδ u (t := (v' - J.lo) / J.botLen) (by rw [← e]; exact hv'.le)
      rw [← e] at h
      exact h
    have hin : HasDerivAt (fun v : ℝ => (v - J.lo) / J.botLen) (1 / J.botLen) v := by
      simpa using ((hasDerivAt_id v).sub_const J.lo).div_const J.botLen
    have e : v = J.lo + (v - J.lo) / J.botLen * J.botLen := by
      rw [div_mul_cancel₀ _ hB.ne']
      ring
    have hfr := J.frame_bot hδ hu2.le (t := (v - J.lo) / J.botLen) (by rw [← e]; linarith)
    rw [← e] at hfr
    have hd' : deriv (fun v => spliced δ J.botArc
        (fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen)))
        ((v - J.lo) / J.botLen)) v = (1 / J.botLen) • deriv (spliced δ J.botArc
          fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen)))
          ((v - J.lo) / J.botLen) := by
      have hcomp := HasDerivAt.scomp v hd hin
      exact hcomp.deriv
    rw [hev.deriv_eq, hd', hfr]
    exact linearIndependent_smul_pair hLI (one_div_ne_zero hB.ne')
  rcases le_or_gt (J.hi - 2 * δ * J.topLen) v with hv2 | hv2
  · -- the corner at the top base
    have ht' : (J.hi - v) / J.topLen ∈ Icc 0 (2 * δ) := by
      rw [mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT]
      constructor <;> linarith [hv.2]
    have hLI := ht _ hσ δ hδ hδt _ ht'
    have hd : HasDerivAt (spliced δ J.topArc
        fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen)))
        (deriv (spliced δ J.topArc
          fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen)))
          ((J.hi - v) / J.topLen)) ((J.hi - v) / J.topLen) :=
      (differentiableAt_of_deriv_ne_zero (hLI.ne_zero 0)).hasDerivAt
    have hev : (fun v => J.curve δ (u, v)) =ᶠ[𝓝 v] fun v => spliced δ J.topArc
        (fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen)))
        ((J.hi - v) / J.topLen) := by
      filter_upwards [Ioi_mem_nhds (show J.lo + 2 * δ * J.botLen < v from hv1)] with v' hv'
      have e : v' = J.hi - (J.hi - v') / J.topLen * J.topLen := by
        rw [div_mul_cancel₀ _ hT.ne']
        ring
      have h := J.curve_top hδ u (t := (J.hi - v') / J.topLen) (by rw [← e]; exact hv'.le)
      rw [← e] at h
      exact h
    have hin : HasDerivAt (fun v : ℝ => (J.hi - v) / J.topLen) (-1 / J.topLen) v := by
      simpa using ((hasDerivAt_id v).const_sub J.hi).div_const J.topLen
    have e : v = J.hi - (J.hi - v) / J.topLen * J.topLen := by
      rw [div_mul_cancel₀ _ hT.ne']
      ring
    have hfr := J.frame_top hδ hu2.le (t := (J.hi - v) / J.topLen) (by rw [← e]; exact hv1.le)
    rw [← e] at hfr
    have hd' : deriv (fun v => spliced δ J.topArc
        (fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen)))
        ((J.hi - v) / J.topLen)) v = (-1 / J.topLen) • deriv (spliced δ J.topArc
          fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen)))
          ((J.hi - v) / J.topLen) := by
      have hcomp := HasDerivAt.scomp v hd hin
      exact hcomp.deriv
    rw [hev.deriv_eq, hd', hfr]
    exact linearIndependent_smul_pair hLI (div_ne_zero (by norm_num) hT.ne')
  · exact J.linearIndependent_of_mem hδ hu2.le hv1 hv2

end ArcJunction

end RibbonGraphB

end
