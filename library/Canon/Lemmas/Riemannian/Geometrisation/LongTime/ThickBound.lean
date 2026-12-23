/-
The curvature scale at thick points of normalised pinched metrics.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.HamiltonIvey.BlowUp
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# The curvature scale at points that are not thin

Let the negative part of the sectional curvature be small against the scalar curvature, as
pinching gives it for the normalised metric, and let a bound `-ρ⁻²` on a ball of radius `ρ` of
volume at least `ρ³/(j+1)` bound the scalar curvature on the double ball by `K ρ⁻²`, as local
control gives it.  Then at a point that is not thin at level `j` the bound `-ρ⁻²` passes from `ρ`
to `2ρ` as long as `ρ` is small, so it holds at a radius `c` that depends only on the constants.

## Main results

* `Riemannian.HamiltonIvey.IsPinched.curvatureMemOn_scaleMetric`: pinching of the normalised
  metric.
* `Geometrisation.curvatureMemOn_ball_of_not_isThinAt`: the curvature scale is bounded below.
* `Geometrisation.le_volume_ball_one_of_not_isThinAt`: so is the volume of the unit ball.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {x : M}

/-- A curvature bound holds on smaller sets and for larger sets of values. -/
theorem CurvatureMemOn.mono {s t : Set M} {I J : Set ℝ} (h : CurvatureMemOn g s I) (hts : t ⊆ s)
    (hIJ : I ⊆ J) : CurvatureMemOn g t J :=
  fun y hy e he hye u v huv => hIJ (h y (hts hy) e he hye u v huv)

/-- The bound `-r⁻²` on a ball of radius `r` gives the bound `-ρ⁻²` on the one of radius `ρ ≤ r`. -/
theorem CurvatureMemOn.ball_of_le {r ρ : ℝ}
    (h : CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹))) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    CurvatureMemOn g (Riemannian.ball g x ρ) (Ici (-(ρ ^ 2)⁻¹)) := by
  refine h.mono (Riemannian.ball_subset_ball g x hρr) (Ici_subset_Ici.2 (neg_le_neg ?_))
  gcongr

variable [MeasurableSpace M] [BorelSpace M]

/-- At a point that is not thin at level `j` a ball with the curvature bound of its radius has
volume above `ρ³/(j+1)`. -/
theorem lt_volume_of_not_isThinAt {j : ℕ} (hx : ¬ IsThinAt g j x) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (h : CurvatureMemOn g (Riemannian.ball g x ρ) (Ici (-(ρ ^ 2)⁻¹))) :
    ρ ^ 3 / (j + 1) < (Riemannian.volumeMeasure g).real (Riemannian.ball g x ρ) :=
  not_le.1 fun hv => hx ⟨ρ, ⟨hρ, hρ1⟩, h, hv⟩

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **The curvature scale at a point that is not thin is bounded below.** -/
theorem curvatureMemOn_ball_of_not_isThinAt {D : ℝ → ℝ}
    (hpinch : ∀ ε > 0, ∀ y : M,
      CurvatureMemOn g {y} (Ici (-(ε * max (Riemannian.Global.scal g y) 0 + D ε))))
    {j : ℕ} (hx : ¬ IsThinAt g j x) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hspread : ∀ ρ, 0 < ρ → ρ ≤ c →
      CurvatureMemOn g (Riemannian.ball g x ρ) (Ici (-(ρ ^ 2)⁻¹)) →
      ρ ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x ρ) →
      ∃ K > 0, ρ ^ 2 * D (1 / (8 * K)) ≤ 1 / 8 ∧
        ∀ y ∈ Riemannian.ball g x (2 * ρ), Riemannian.Global.scal g y ≤ K / ρ ^ 2) :
    CurvatureMemOn g (Riemannian.ball g x c) (Ici (-(c ^ 2)⁻¹)) := by
  have hdouble : ∀ ρ, 0 < ρ → ρ ≤ c →
      CurvatureMemOn g (Riemannian.ball g x ρ) (Ici (-(ρ ^ 2)⁻¹)) →
      CurvatureMemOn g (Riemannian.ball g x (2 * ρ)) (Ici (-((2 * ρ) ^ 2)⁻¹)) := by
    intro ρ hρ hρc h y hy e he hye u v huv
    obtain ⟨K, hK, hKD, hKR⟩ := hspread ρ hρ hρc h
      (lt_volume_of_not_isThinAt hx hρ (hρc.trans hc1) h).le
    set ε := 1 / (8 * K) with hεdef
    have hε : 0 < ε := by positivity
    have hR := hKR y hy
    refine mem_Ici.2 (le_trans ?_ (mem_Ici.1 (hpinch ε hε y y rfl e he hye u v huv)))
    rw [neg_le_neg_iff]
    have h1 : ε * max (Riemannian.Global.scal g y) 0 ≤ 1 / 8 / ρ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (max_le hR (by positivity)) hε.le).trans_eq ?_
      rw [hεdef]
      field_simp
    have h2 : D ε ≤ 1 / 8 / ρ ^ 2 := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    calc ε * max (Riemannian.Global.scal g y) 0 + D ε ≤ 1 / 8 / ρ ^ 2 + 1 / 8 / ρ ^ 2 :=
          add_le_add h1 h2
      _ = ((2 * ρ) ^ 2)⁻¹ := by field_simp; ring
  -- a radius at which the bound holds
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
    (Riemannian.Global.contMDiff_scal g).continuous.continuousOn
  set b := |max B 0| + |D 1| + 1
  have hb : 0 < b := by positivity
  set ρ₀ := min c (Real.sqrt b⁻¹)
  have hρ₀ : 0 < ρ₀ := lt_min hc (Real.sqrt_pos.2 (inv_pos.2 hb))
  have h₀ : CurvatureMemOn g (Riemannian.ball g x ρ₀) (Ici (-(ρ₀ ^ 2)⁻¹)) := by
    intro y _ e he hye u v huv
    refine mem_Ici.2 (le_trans ?_ (mem_Ici.1 (hpinch 1 one_pos y y rfl e he hye u v huv)))
    rw [neg_le_neg_iff, one_mul]
    have hρb : b ≤ (ρ₀ ^ 2)⁻¹ := by
      rw [le_inv_comm₀ hb (by positivity)]
      refine (pow_le_pow_left₀ hρ₀.le (min_le_right _ _) 2).trans_eq ?_
      exact Real.sq_sqrt (inv_nonneg.2 hb.le)
    refine le_trans (add_le_add (max_le_max (hB ⟨y, mem_univ _, rfl⟩) le_rfl) le_rfl) ?_
    linarith [le_abs_self (max B 0), le_abs_self (D 1)]
  have hiter : ∀ n : ℕ, CurvatureMemOn g (Riemannian.ball g x (min c (2 ^ n * ρ₀)))
      (Ici (-(min c (2 ^ n * ρ₀) ^ 2)⁻¹)) := by
    intro n
    induction n with
    | zero => simpa [ρ₀] using h₀
    | succ n ih =>
      set r := min c (2 ^ n * ρ₀)
      have hr : 0 < r := lt_min hc (by positivity)
      refine (hdouble r hr (min_le_left _ _) ih).ball_of_le (lt_min hc (by positivity)) ?_
      rcases min_cases c (2 ^ n * ρ₀) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [show r = c from h]
        exact (min_le_left _ _).trans (by linarith)
      · rw [show r = 2 ^ n * ρ₀ from h]
        exact (min_le_right _ _).trans_eq (by ring)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / ρ₀) (one_lt_two (α := ℝ))
  have := hiter n
  rwa [min_eq_left ((div_lt_iff₀ hρ₀).1 hn).le] at this

/-- **The unit ball of a point that is not thin has volume bounded below.** -/
theorem le_volume_ball_one_of_not_isThinAt {j : ℕ} (hx : ¬ IsThinAt g j x) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (h : CurvatureMemOn g (Riemannian.ball g x c) (Ici (-(c ^ 2)⁻¹))) :
    c ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x 1) := by
  have := Riemannian.isFiniteMeasure_volumeMeasure g
  exact (lt_volume_of_not_isThinAt hx hc hc1 h).le.trans
    (measureReal_mono (Riemannian.ball_subset_ball g x hc1))

end Geometrisation

namespace Riemannian.HamiltonIvey

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {t d ε : ℝ}

/-- **The normalised metric of a pinched one.** For `ε > 0` the negative part of the sectional
curvature of `g / (4 (t + d))` is at most `ε max(R, 0)` up to a constant independent of `t` and `d ≤ t`. -/
theorem IsPinched.curvatureMemOn_scaleMetric (h : IsPinched g₀ t) (ht : 0 ≤ t) (hd : 0 < d) (hdt : d ≤ t)
    (hε : 0 < ε) (y : M) :
    Geometrisation.CurvatureMemOn (scaleMetric g₀ (4 * (t + d))⁻¹) {y}
      (Ici (-(ε * max (Global.scal (scaleMetric g₀ (4 * (t + d))⁻¹) y) 0 +
        4 * Real.exp (3 + ε⁻¹)))) := by
  intro z hz e he hye u v huv
  rw [mem_singleton_iff] at hz
  subst z
  set s := (4 * (t + d))⁻¹
  have hs : 0 < s := by positivity
  have hm := isMetricOn_chartMetric g₀ he
  have hy := e.map_source hye
  rw [show chartMetric (scaleMetric g₀ s).inner e = fun z => s • chartMetric g₀.inner e z from
    funext (chartMetric_scaleMetric hs e), mem_Ici, hm.sectionalCurvature_smul hy hs,
    Global.scal_scaleMetric hs]
  have hK := (h.isPinchedIn he hye).neg_le_sectionalCurvature ht hm hy hε huv
  rw [← Global.scal_eq g₀ he hye] at hK
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (inv_nonneg.2 hs.le))
  have hscal : max (s⁻¹ * Global.scal g₀ y) 0 = s⁻¹ * max (Global.scal g₀ y) 0 := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hs.le), mul_zero]
  rw [hscal]
  have hexp : s⁻¹ * (Real.exp (3 + ε⁻¹) / (1 + t)) ≤ 8 * Real.exp (3 + ε⁻¹) := by
    simp only [s, inv_inv]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add_left hdt t) (Real.exp_pos (3 + ε⁻¹)).le,
      Real.exp_pos (3 + ε⁻¹)]
  have h0 : 0 ≤ s⁻¹ * (ε * max (Global.scal g₀ y) 0) :=
    mul_nonneg (inv_nonneg.2 hs.le) (mul_nonneg hε.le (le_max_right _ _))
  linarith

end Riemannian.HamiltonIvey
