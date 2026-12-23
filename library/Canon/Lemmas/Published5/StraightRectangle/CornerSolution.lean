/-
Local solutions of the Cauchy-Riemann equation at a marked point of the strip.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.CornerFill
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.Published5.StraightRectangle.Equation

/-!
# The Cauchy-Riemann equation at a marked point

## Main results

* `Published5.StraightRectangle.exists_corner_solution`: near a marked point the equation has a
  solution that is real on the edge and vanishes faster than the square root of the distance.
-/

open scoped ContDiff Real Topology ComplexConjugate
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

/-- The equation in the coordinates of the marked point at the origin. -/
theorem dbar_comp_cornerPoint {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hs : q ∈ strip) (hq : q.2 < 0)
    (hf : DifferentiableWithinAt ℝ f strip (cornerPoint q)) :
    dbar (f ∘ cornerPoint) q = conj (cornerDerivative q) * dbar f (cornerPoint q) := by
  rw [dbar, fderivWithin_comp_cornerPoint hs hq hf, fderivWithin_comp_cornerPoint hs hq hf, dbar]
  have e : conj (cornerDerivative q) = (cornerDerivative q).re - (cornerDerivative q).im * I :=
    Complex.ext (by simp) (by simp)
  simp only [real_smul, mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add, ofReal_neg, e]
  linear_combination ((cornerDerivative q).im *
    fderivWithin ℝ f strip (cornerPoint q) (0, 1)) * I_sq

/-- **A solution near a marked point.**  It is real on the edge, vanishes away from the point and,
divided by the weight in its coordinates, tends to zero. -/
theorem exists_corner_solution {A : Coefficient} {w : ℝ → ℝ} (hw : IsWeight A w) {ρ : ℝ}
    (hρ : 0 < ρ) {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (triangleStrip ∩ Metric.ball 0 ρ))
    (hgc : EndLimit (fun q => ((w q.2)⁻¹ : ℝ) * (conj (cornerDerivative q) * g (cornerPoint q)))
      (fun _ => 0) (-1)) :
    ∃ η : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ η triangleStrip ∧ (∀ t, (η (0, t)).im = 0) ∧
      (∀ p, ρ ≤ ‖p‖ → η p = 0) ∧ (∃ r > 0, ∀ p ∈ triangleStrip, ‖p‖ < r → dbar η p = g p) ∧
      EndLimit (fun q => ((w q.2)⁻¹ : ℝ) * η (cornerPoint q)) (fun _ => 0) (-1) := by
  obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt hρ
  set T := max R 1
  have hT1 : 1 ≤ T := le_max_right _ _
  set κ : ℝ → ℝ := fun t => Real.smoothTransition (-(T + 1) - t) with hκ
  have hκ0 : ∀ t, -(T + 1) ≤ t → κ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hκ1 : ∀ t, t ≤ -(T + 2) → κ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hκs : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((κ q.2 : ℝ) : ℂ) := ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd))
  set g' : ℝ × ℝ → ℂ := fun q => κ q.2 * (conj (cornerDerivative q) * g (cornerPoint q)) with hg'
  have hmem : ∀ q ∈ strip, q.2 < -T → cornerPoint q ∈ triangleStrip ∩ Metric.ball 0 ρ :=
    fun q hq ht => ⟨(cornerPoint_mem hq (by linarith)).1, mem_ball_zero_iff.2
      (hR q (by linarith [le_max_left R 1]))⟩
  have hg's : ContDiffOn ℝ ∞ g' strip := fun q hq => by
    rcases lt_or_ge q.2 (-T) with ht | ht
    · have ho : IsOpen {q : ℝ × ℝ | q.2 < -T} := isOpen_lt continuous_snd continuous_const
      refine ContDiffWithinAt.mono_of_mem_nhdsWithin (s := strip ∩ {q : ℝ × ℝ | q.2 < -T}) ?_
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht)))
      have h0 : q.2 < 0 := by linarith
      have hn : {q : ℝ × ℝ | q.2 < 0} ∈ 𝓝 q :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds h0
      exact hκs.contDiffAt.contDiffWithinAt.mul ((conjCLE.contDiff.contDiffAt.comp q
        (contDiffOn_cornerDerivative.contDiffAt hn)).contDiffWithinAt.mul
          ((hg _ (hmem q hq ht)).comp q (contDiffOn_cornerPoint.contDiffAt hn).contDiffWithinAt
            fun q' hq' => hmem q' hq'.1 hq'.2))
    · have ho : {q : ℝ × ℝ | -(T + 1) < q.2} ∈ 𝓝 q :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (show -(T + 1) < q.2 by linarith)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [ho] with q' hq'
      rw [hg']
      simp [hκ0 q'.2 (le_of_lt hq')]
  obtain ⟨ζ, hζ, hζr, hζe, hζl⟩ := exists_weighted_solution hw hg's fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine (EndLimit.const (0 : ℂ) 1).congr (T₀ := 0) fun q _ ht => ?_
      simp [hg', hκ0 q.2 (by simp at ht; linarith)]
    · refine hgc.congr (T₀ := T + 2) fun q _ ht => ?_
      simp [hg', hκ1 q.2 (by simp at ht; linarith)]
  obtain ⟨ε₁, hε₁, hε₁', hC⟩ := exists_cornerCoordinate_lt (T + 2)
  set ε := min ε₁ ρ
  have hε : 0 < ε := lt_min hε₁ hρ
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hleft : ∀ p : ℝ × ℝ, ‖p‖ < ε → p.1 < 1 / 2 := fun p hp => by
    have := (le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hp)
    linarith [min_le_left ε₁ ρ]
  obtain ⟨R', hR'⟩ := exists_forall_norm_cornerPoint_lt (show 0 < ε / 3 by positivity)
  set η : ℝ × ℝ → ℂ := fun p => b p * ζ (cornerCoordinate p) with hη
  -- in the coordinates of the marked point
  have hηE : ∀ q ∈ strip, q.2 < 0 → ‖cornerPoint q‖ < ε / 3 → η (cornerPoint q) = ζ q :=
    fun q hq h0 hn => by
      have h1 : b (cornerPoint q) = 1 :=
        b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hn.le)
      rw [hη]
      simp only
      rw [h1, cornerCoordinate_cornerPoint h0 hq.1, ofReal_one, one_mul]
  have hηs : ContDiffOn ℝ ∞ η triangleStrip := fun p hp => by
    rcases lt_or_ge ‖p‖ ε with hn | hn
    · have ho : {p : ℝ × ℝ | p.1 < 1 / 2} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (hleft p hn)
      refine ContDiffWithinAt.mono_of_mem_nhdsWithin
        (s := triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2}) ?_
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ho))
      exact (ofRealCLM.contDiff.contDiffAt.comp p b.contDiff.contDiffAt).contDiffWithinAt.mul
        ((hζ _ (cornerCoordinate_mem hp (hleft p hn)).1).comp p
          (contDiffOn_cornerCoordinate p ⟨hp, hleft p hn⟩) fun p' hp' =>
            (cornerCoordinate_mem hp'.1 hp'.2).1)
    · have ho : {p : ℝ × ℝ | ε / 2 < ‖p‖} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (show ε / 2 < ‖p‖ by linarith)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [ho] with p' hp'
      have : b p' = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hp')
      simp [hη, this]
  refine ⟨η, hηs, fun t => ?_, fun p hp => ?_, ⟨ε / 3, by positivity, fun p hp hn => ?_⟩, ?_⟩
  · have h1 : (ζ (cornerCoordinate (0, t))).im = 0 := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [show cornerCoordinate (0, t) = (1, (cornerCoordinate (0, t)).2) from
          Prod.ext (cornerCoordinate_edge.2 ht) rfl]
        exact (hζr _).2
      · rw [show cornerCoordinate (0, 0) = (0, (cornerCoordinate (0, 0)).2) from
          Prod.ext (by simp [cornerCoordinate, halfPlanePoint]) rfl]
        exact (hζr _).1
      · rw [show cornerCoordinate (0, t) = (0, (cornerCoordinate (0, t)).2) from
          Prod.ext (cornerCoordinate_edge.1 ht) rfl]
        exact (hζr _).1
    simp [hη, h1]
  · have : b p = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right]
      show ε / 2 ≤ ‖p‖
      linarith [min_le_right ε₁ ρ])
    simp [hη, this]
  · have hp2 := hleft p (by linarith)
    obtain ⟨hq, hq0⟩ := cornerCoordinate_mem hp hp2
    have hqp := cornerPoint_cornerCoordinate hp hp2
    have hqT := hC p hp (by linarith [min_le_left ε₁ ρ])
    set q := cornerCoordinate p
    have hn' : ‖cornerPoint q‖ < ε / 3 := by rwa [hqp]
    have he : η ∘ cornerPoint =ᶠ[𝓝[strip] q] ζ := by
      have hc := (contDiffOn_cornerPoint.contDiffAt
        ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0)).continuousAt
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0),
        mem_nhdsWithin_of_mem_nhds (hc.norm.eventually_lt continuousAt_const hn')] with q' h1 h2 h3
      exact hηE q' h1 h2 h3
    have hd : DifferentiableWithinAt ℝ η strip (cornerPoint q) := by
      rw [hqp]
      exact (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((hηs p hp).differentiableWithinAt (by simp))
    have h1 := dbar_comp_cornerPoint hq hq0 hd
    rw [dbar, he.fderivWithin_eq (hηE q hq hq0 hn')] at h1
    have h2 : dbar ζ q = conj (cornerDerivative q) * g p := by
      rw [hζe q hq, hg']
      simp [hκ1 q.2 (by linarith), hqp]
    rw [hqp] at h1
    exact mul_left_cancel₀ ((map_ne_zero _).2 (cornerDerivative_ne_zero hq0)) (h1.symm.trans h2)
  · refine (hζl (-1)).congr (T₀ := max R' 1) fun q hq ht => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at ht
    rw [hηE q hq (by linarith [le_max_right R' 1]) (hR' q (by linarith [le_max_left R' 1]))]

end Published5.StraightRectangle

end
