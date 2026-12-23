/-
The lower bound of the curvature of standard solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.SpatialControl
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.LinearGrowthManifold
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarVolume
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Slice

/-!
# The curvature of a standard solution blows up everywhere

Far out a slice at time `t` is a tube of area `O(1 - t)`, so about any point the volume grows at
most like `b (1 - t) L`. By Bishop and Gromov a small ball of radius `r` then has volume
`O((1 - t) r)`, while with non-collapsing and a gradient bound at high curvature it has volume at
least `κ r³` for `r` a multiple of `1 / √Q`, `Q = max R Q₀`. So `Q ≥ c / (1 - t)`.

* `Riemannian.IsStandardSolution.exists_curvatureNorm_le_inv_sq`: the curvature on small balls.
* `Riemannian.IsStandardSolution.exists_div_le_max_scal`: the bound.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open Set MeasureTheory Bundle

set_option maxSynthPendingDepth 3

namespace Riemannian.IsStandardSolution

open Coord

/-- The slices of a standard solution are non-negatively curved. -/
theorem hasNonnegSectionalCurvature {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T t : ℝ}
    (h : IsStandardSolution G T) (ht : t ∈ Ico 0 T)
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    (hg : ∀ x, g.inner x = G t x) : KappaSolutions.HasNonnegSectionalCurvature g := by
  intro x u v _
  rw [Global.chartG, chartMetric_of_inner_eq hg (chart_mem_atlas _ x)]
  exact (h.isFlowOn.isMetricOn t).sectionalCurvature_nonneg_of_apply (mem_univ _)
    (h.nonneg t ht _) u v

/-- **The curvature on small balls.** With `|dR|² ≤ C R³` where `R > Q`, about a point with
`R ≤ Q` the balls of radii `r ≤ s / √Q` have `|Rm| ≤ r⁻²`, for `s` a constant of `C` alone. -/
theorem exists_curvatureNorm_le_inv_sq (C : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 / 2 ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ t ∈ Ico 0 T,
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
      ∀ Q, 0 < Q → (∀ z, Q < scal (G t) z →
          gradInner (G t) (scal (G t)) (scal (G t)) z ≤ C * scal (G t) z ^ 3) →
      ∀ y, scal (G t) y ≤ Q → ∀ r, 0 < r → r * √Q ≤ s₀ →
      ∀ z ∈ ball g y r, curvatureNorm g z ≤ (r ^ 2)⁻¹ := by
  set C' := max C 0
  set s₀ := min (1 / 3) (1 / (√C' * √2 + 1))
  refine ⟨s₀, lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num),
    fun G T h t ht g hg Q hQ hgrad y hy r hr0 hrs z hz => ?_⟩
  have hm := h.isFlowOn.isMetricOn t
  have hR : Global.scal g = scal (G t) := funext fun x => by
    rw [Global.scal, (Global.chartG_eq_of_inner hg x).1, (Global.chartG_eq_of_inner hg x).2]
  have hs : √C' * r * √(2 * Q) ≤ 1 := by
    have h1 : √C' * √2 * (r * √Q) ≤ (√C' * √2 + 1) * (1 / (√C' * √2 + 1)) :=
      mul_le_mul (by linarith) (hrs.trans (min_le_right _ _)) (by positivity) (by positivity)
    rw [mul_one_div_cancel (by positivity)] at h1
    rw [Real.sqrt_mul two_pos.le]
    linarith
  have hR4 : scal (G t) z ≤ 4 * (2 * Q) := by
    have h1 := Surgery.le_four_mul_of_gradInner_le (g := g) (x := y)
      ((Global.contMDiff_scal (g := g)).of_le (by simp)) (le_max_right C 0)
      (show 0 < 2 * Q by linarith) (fun w hw => ?_) (by rw [hR]; linarith) hz hs
    · rwa [hR] at h1
    · obtain ⟨e1, e2⟩ := Global.chartG_eq_of_inner hg w
      rw [hR] at hw
      rw [Global.gradInner, e1, e2, chartAt_self_eq, hR]
      exact (hgrad w (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by linarith) 3))
  obtain ⟨hR0, -, hRm⟩ := ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg hm (mem_univ z)
    (h.nonneg t ht z)
  rw [curvatureNorm_of_inner_eq hg]
  refine ((Real.sqrt_le_sqrt hRm).trans_eq (Real.sqrt_sq hR0)).trans (hR4.trans ?_)
  rw [le_inv_comm₀ (by positivity) (pow_pos hr0 2)]
  have h1 : r ^ 2 * Q ≤ (1 / 3) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) (hrs.trans (min_le_left _ _)) 2
    rwa [mul_pow, Real.sq_sqrt hQ.le] at h2
  rw [← one_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The lower bound `R ≥ c / (1 - t)`.** For standard solutions that are `κ`-noncollapsed below
the scale `ρ` and have `|dR|² ≤ C R³` where `R > Q₀`, the maximum of `R` and `Q₀` is at least
`c / (1 - t)`, for a constant `c > 0` of `κ`, `ρ`, `C` and `Q₀` alone. -/
theorem exists_div_le_max_scal {κ ρ C Q₀ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hQ₀ : 0 < Q₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T →
      (∀ t ∈ Ico 0 T, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
        ∀ x r, 0 < r → r ≤ ρ → (∀ z ∈ ball g x r, curvatureNorm g z ≤ (r ^ 2)⁻¹) →
          ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure g (ball g x r)) →
      (∀ t ∈ Ico 0 T, ∀ y, Q₀ < scal (G t) y →
        gradInner (G t) (scal (G t)) (scal (G t)) y ≤ C * scal (G t) y ^ 3) →
      ∀ t ∈ Ico 0 T, ∀ y, c / (1 - t) ≤ max (scal (G t) y) Q₀ := by
  obtain ⟨s₀, hs₀, -, hball⟩ := exists_curvatureNorm_le_inv_sq C
  obtain ⟨b, hb, hvol⟩ := exists_lintegral_volDensity_le
  set s := min s₀ (ρ * √Q₀)
  have hs : 0 < s := lt_min hs₀ (by positivity)
  refine ⟨κ * s ^ 2 / (12 * b), by positivity, fun G T h hnc hgrad t ht y => ?_⟩
  have ht1 : t < 1 := ht.2.trans_le h.le_one
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hmem : t ∈ Icc 0 t := right_mem_Icc.2 ht.1
  obtain ⟨K, hK⟩ := h.bounded t ht.2 0
  obtain ⟨Λ, hΛ, hexh⟩ := exists_exhaustion K t
  have hrad := hexh G T h ht.2 hK t hmem
  obtain ⟨D, hD1, hD⟩ := hvol t ht1 K
  obtain ⟨W, hW, hWk⟩ := hD G T h ht.2 hK t hmem
  have hm := h.isFlowOn.isMetricOn t
  obtain ⟨g, hg⟩ := exists_metric_inner_eq hm
  let _ : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  set β : Space 3 → ℝ := fun z => Real.log (Λ + ‖z‖ ^ 2) / 2 with hβ
  have hlip := ofReal_abs_log_sub_le hg hΛ hrad
  have hD0 : 0 < D := one_pos.trans_le hD1
  -- the curvature near the point
  set Q := max (scal (G t) y) Q₀ with hQdef
  have hQ : 0 < Q := hQ₀.trans_le (le_max_right _ _)
  set r := s / √Q with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r ≤ ρ := by
    rw [hr, div_le_iff₀ (by positivity)]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) hρ.le)
  have hcurv : ∀ z ∈ ball g y r, curvatureNorm g z ≤ (r ^ 2)⁻¹ :=
    hball G T h t ht g hg Q hQ (fun x hx => hgrad t ht x ((le_max_right _ _).trans_lt hx)) y
      (le_max_left _ _) r hr0
      (by rw [hr, div_mul_cancel₀ _ (Real.sqrt_pos.2 hQ).ne']; exact min_le_left _ _)
  have hlow := hnc t ht g hg y r hr0 hrρ hcurv
  -- the volume of the ball
  set c₀ := β y - Real.log D with hc₀
  have hup := (h.hasNonnegSectionalCurvature ht hg).volumeMeasure_ball_le_of_linear_growth
    (isComplete_of_inner_eq hg hΛ hrad) (y := y) (a := b * (1 - t))
    (W := W + (|c₀| + 1) * (b * (1 - t))) (fun ℓ => ?_)
    (mul_nonneg hb.le (by linarith)) (add_nonneg hW (by
      exact mul_nonneg (by positivity) (mul_nonneg hb.le (by linarith)))) (fun L hL => ?_) hr0
  · have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Nat.cast_nonneg 3)) (mul_nonneg hb.le (by linarith))) hr0.le)).1 (hlow.trans hup)
    have h2 : κ * r ^ 2 ≤ 12 * (b * (1 - t)) := by
      refine le_of_mul_le_mul_right ?_ hr0
      push_cast at h1
      linarith
    rw [hr, div_pow, Real.sq_sqrt hQ.le, mul_div_assoc', div_le_iff₀ hQ] at h2
    rw [div_div, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
    linarith
  · -- points far away
    set R := Real.exp (β y + |ℓ|)
    refine ⟨R • vec (0 : Fin 3), le_trans (ENNReal.ofReal_le_ofReal ?_) (hlip y _)⟩
    have hn : ‖R • vec (0 : Fin 3)‖ = R := by simp [norm_smul, vec, R]
    rw [abs_sub_comm, hn]
    refine le_trans ?_ (le_abs_self _)
    have h3 : 2 * (β y + |ℓ|) ≤ Real.log (Λ + R ^ 2) := by
      refine le_trans ?_ (Real.log_le_log (by positivity) (le_add_of_nonneg_left hΛ.le))
      rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
    have h4 : β y = Real.log (Λ + ‖y‖ ^ 2) / 2 := rfl
    linarith [le_abs_self ℓ]
  · -- balls are contained in balls of coordinates
    set k := ⌈L + c₀⌉₊ with hk
    have hk' : (k : ℝ) ≤ L + (|c₀| + 1) := by
      rcases le_total (L + c₀) 0 with h0 | h0
      · rw [hk, Nat.ceil_eq_zero.2 h0, Nat.cast_zero]
        positivity
      · linarith [Nat.ceil_lt_add_one h0, le_abs_self c₀, hk]
    refine (measure_mono (t := Metric.closedBall (0 : Space 3) (D * Real.exp k))
      fun z hz => ?_).trans
      ?_
    · have h3 := (abs_le.1 ((ENNReal.ofReal_le_ofReal_iff hL).1 ((hlip y z).trans hz))).1
      have h4 : Real.log (Λ + ‖z‖ ^ 2) / 2 ≤ Real.log D + k := by
        have := Nat.le_ceil (L + c₀)
        have h5 : β y = Real.log (Λ + ‖y‖ ^ 2) / 2 := rfl
        linarith
      rw [mem_closedBall_zero_iff]
      refine (pow_le_pow_iff_left₀ (norm_nonneg z) (by positivity) two_ne_zero).1 ?_
      have h6 : Λ + ‖z‖ ^ 2 ≤ Real.exp (2 * (Real.log D + k)) :=
        (Real.log_le_iff_le_exp (by positivity)).1 (by linarith)
      rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_log hD0] at h6
      nlinarith
    rw [volumeMeasure_of_inner_eq hg measurableSet_closedBall]
    refine (hWk k).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_right hk' (mul_nonneg hb.le (by linarith : (0 : ℝ) ≤ 1 - t))]

end Riemannian.IsStandardSolution
