/-
The slices of a standard solution as Riemannian manifolds.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.RadialControl

/-!
# Metrics on `ℝⁿ` given in coordinates

* `Riemannian.Coord.exists_metric_inner_eq`: a metric in coordinates on all of `ℝⁿ` is
  the inner product of a Riemannian metric.
* `Riemannian.Coord.chartMetric_of_inner_eq`, `curvatureNorm_of_inner_eq`,
  `volumeMeasure_of_inner_eq`: that metric in coordinates.
* `Riemannian.Global.chartG_eq_of_inner`: the same in the preferred chart.
* `Riemannian.IsStandardSolution.exists_exhaustion`: along a standard solution with bounded
  curvature `log (Λ + |y|²) / 2` is proper and does not increase distances, for a uniform `Λ`.
* `Riemannian.IsStandardSolution.isComplete_of_inner_eq`: so the slices are complete.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set MeasureTheory Bundle
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- A metric in coordinates on all of `ℝⁿ` is the inner product of a Riemannian metric. -/
theorem exists_metric_inner_eq (hm : IsMetricOn m univ) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : Space n => TangentSpace (𝓡 n) x),
      ∀ x, g.inner x = m x := by
  have h : LocalModels.IsLocalMetric (X := Space n) (fun _ => m) :=
    { contDiffOn := fun _ _ => hm.contDiffOn.mono (subset_univ _)
      symm := fun e _ y _ u v => hm.symm y u v
      pos := fun e _ y _ u hu => hm.pos y (mem_univ y) u hu
      compat := fun e he e' he' x _ _ u v => by
        rw [chartedSpaceSelf_atlas] at he he'
        subst he
        subst he'
        simp }
  exact ⟨LocalModels.metric h, fun x => rfl⟩

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : Space n => TangentSpace (𝓡 n) x)}

/-- The metric in the only chart of `ℝⁿ`. -/
theorem chartMetric_of_inner_eq (h : ∀ x, g.inner x = m x)
    {e : OpenPartialHomeomorph (Space n) (Space n)} (he : e ∈ atlas (Space n) (Space n)) :
    chartMetric g.inner e = m := by
  rw [chartedSpaceSelf_atlas] at he
  subst he
  exact (Surgery.chartMetric_refl g.inner).trans (funext h)

/-- The norm of the curvature in coordinates. -/
theorem curvatureNorm_of_inner_eq (h : ∀ x, g.inner x = m x) (x : Space n) :
    curvatureNorm g x = √(curvatureNormSq m x) := by
  rw [curvatureNorm, chartMetric_of_inner_eq h (chart_mem_atlas _ x)]
  rfl

/-- The volume in coordinates. -/
theorem volumeMeasure_of_inner_eq (h : ∀ x, g.inner x = m x) {B : Set (Space n)}
    (hB : MeasurableSet B) :
    Riemannian.volumeMeasure g B = ∫⁻ y in B, ENNReal.ofReal (volDensity m y) := by
  have he : OpenPartialHomeomorph.refl (Space n) ∈ atlas (Space n) (Space n) := by simp
  rw [volumeMeasure_apply_of_subset_source he hB (subset_univ _)]
  simp only [Global.chartVolumeDensity_eq_volDensity, chartMetric_of_inner_eq h he]
  congr 2
  simp

end Coord

namespace Global

open Coord

variable {n : ℕ} {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
  (fun x : Space n => TangentSpace (𝓡 n) x)} {G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- On Euclidean space the preferred coordinate expression is the metric itself. -/
theorem chartG_eq_of_inner (hg : ∀ y, g.inner y = G y) (x : Space n) :
    chartG g x = G ∧ chartPt x = x :=
  ⟨chartMetric_of_inner_eq hg (chart_mem_atlas _ x), by rw [chartPt, chartAt_self_eq]; rfl⟩

end Global

namespace IsStandardSolution

open Coord

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T τ K Λ : ℝ}

/-- **A proper function that does not increase distances**, uniformly in the standard solution:
`log (Λ + |y|²) / 2` for a large `Λ`. -/
theorem exists_exhaustion (K τ : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∀ y v : Space 3, |⟪y, v⟫| ≤ (Λ + ‖y‖ ^ 2) * √(G t y v v) := by
  obtain ⟨D, hD1, hD⟩ := exists_abs_inner_le K τ
  set E := Real.exp (2 * √(9 * K) * |τ|)
  refine ⟨D * √((1 + D ^ 2) * E), by positivity, fun G T h hτT hK t ht y v => ?_⟩
  have hs := Real.sqrt_nonneg (G t y v v)
  have hD0 : 0 < D := one_pos.trans hD1
  rcases le_or_gt D ‖y‖ with hy | hy
  · refine (hD G T h hτT hK t ht y hy v).trans (mul_le_mul_of_nonneg_right ?_ hs)
    exact le_add_of_nonneg_left (by positivity)
  have hRic : ∀ s ∈ Icc 0 τ, compSq (G s) (ricComp (G s)) y ≤ 9 * K := fun s hs => by
    refine (compSq_covIter_ricComp_le (h.isFlowOn.isMetricOn s) (mem_univ y) 0).trans ?_
    push_cast
    linarith [hK s hs y]
  have hback : G 0 y v v ≤ E * G t y v v := by
    refine ((h.isFlowOn_Icc hτT).apply_le_exp_mul subset_rfl (mem_univ y) hRic ht
      (left_mem_Icc.2 (ht.1.trans ht.2)) v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [zero_sub, abs_neg]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg ht.1]; exact ht.2.trans (le_abs_self τ)) (by positivity))
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((h.isFlowOn.isMetricOn t).pos y (mem_univ y) v hv).le
  have h2 := StandardCap.two_div_mul_le_capCoord y v
  rw [← h.initial] at h2
  have h3 : ‖v‖ ^ 2 ≤ (1 + D ^ 2) * (E * G t y v v) := by
    have h4 : 2 / (1 + D ^ 2) * ‖v‖ ^ 2 ≤ E * G t y v v := by
      refine le_trans ?_ (h2.trans hback)
      gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
    nlinarith [sq_nonneg ‖v‖]
  calc |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
    _ ≤ D * √((1 + D ^ 2) * (E * G t y v v)) :=
        mul_le_mul hy.le (Real.le_sqrt_of_sq_le h3) (norm_nonneg v) hD0.le
    _ = D * √((1 + D ^ 2) * E) * √(G t y v v) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), mul_assoc D]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hs

/-- The derivative of `log (Λ + |y|²) / 2`. -/
theorem hasFDerivAt_log_add_sq (hΛ : 0 < Λ) (y : Space 3) :
    HasFDerivAt (fun z : Space 3 => Real.log (Λ + ‖z‖ ^ 2) / 2)
      ((Λ + ‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
  have h := ((Real.hasDerivAt_log (show Λ + ‖y‖ ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt y
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add Λ)).mul_const (2⁻¹ : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · simp [div_eq_mul_inv]
  · ext v
    simp
    ring

variable {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
  {t : ℝ}

/-- The differential of `log (Λ + |y|²) / 2` is at most one in the metric. -/
theorem abs_mfderiv_log_add_sq_le (hg : ∀ x, g.inner x = G t x) (hΛ : 0 < Λ)
    (h : ∀ y v : Space 3, |⟪y, v⟫| ≤ (Λ + ‖y‖ ^ 2) * √(G t y v v)) (x : Space 3)
    (v : TangentSpace (𝓡 3) x) :
    @abs ℝ _ _ (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : Space 3 => Real.log (Λ + ‖z‖ ^ 2) / 2) x v) ≤
      √(g.inner x v v) := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_log_add_sq hΛ x).fderiv, hg x]
  set w : Space 3 := v
  show |(Λ + ‖x‖ ^ 2)⁻¹ * ⟪x, w⟫| ≤ √(G t x w w)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (Λ + ‖x‖ ^ 2)⁻¹), inv_mul_le_iff₀ (by positivity)]
  exact h x w

/-- Distances dominate the change of `log (Λ + |y|²) / 2`. -/
theorem ofReal_abs_log_sub_le (hg : ∀ x, g.inner x = G t x) (hΛ : 0 < Λ)
    (h : ∀ y v : Space 3, |⟪y, v⟫| ≤ (Λ + ‖y‖ ^ 2) * √(G t y v v)) (x y : Space 3) :
    letI : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ENNReal.ofReal |Real.log (Λ + ‖x‖ ^ 2) / 2 - Real.log (Λ + ‖y‖ ^ 2) / 2| ≤
      Manifold.riemannianEDist (𝓡 3) x y := by
  let : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  refine ofReal_abs_sub_le_riemannianEDist_of_mfderiv
    (β := fun z : Space 3 => Real.log (Λ + ‖z‖ ^ 2) / 2) ?_ (fun z v => ?_) x y
  · exact (((contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity).div_const
      2).contMDiff
  · rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (abs_mfderiv_log_add_sq_le hg hΛ h z v)

/-- The slices are complete. -/
theorem isComplete_of_inner_eq (hg : ∀ x, g.inner x = G t x) (hΛ : 0 < Λ)
    (h : ∀ y v : Space 3, |⟪y, v⟫| ≤ (Λ + ‖y‖ ^ 2) * √(G t y v v)) : IsComplete g := by
  have hc : ContDiff ℝ 1 fun z : Space 3 => Real.log (Λ + ‖z‖ ^ 2) / 2 :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity).div_const 2
  refine IsComplete.of_lipschitz_proper g _ hc.contMDiff (abs_mfderiv_log_add_sq_le hg hΛ h)
    fun c => Metric.isCompact_of_isClosed_isBounded (isClosed_le hc.continuous continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : Space 3)) (r := √(Real.exp (2 * c)))).subset
        fun y hy => mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_))
  have h1 : Real.log (Λ + ‖y‖ ^ 2) ≤ 2 * c := by
    have : Real.log (Λ + ‖y‖ ^ 2) / 2 ≤ c := hy
    linarith
  linarith [(Real.log_le_iff_le_exp (by positivity)).1 h1]

end IsStandardSolution

end Riemannian
