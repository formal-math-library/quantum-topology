/-
A metric is in normal coordinates when the lemma of Gauss holds in them.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.NormalCoordinates

/-!
# Normal coordinates and the lemma of Gauss

* `Published3.Riemannian.IsNormalMetric.apply_self`: in normal coordinates `g_y(y, w) = ⟨y, w⟩`.
* `Published3.Riemannian.isNormalMetric_of_apply_self`: conversely, a metric with this property is in
  normal coordinates.
-/

open Set TopologicalSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace Published3.Riemannian

open _root_.Riemannian (christoffel christoffelLower christoffelLower_eq isInvertible_of_pos
  fderiv_bilin_apply)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Opens E}

/-- The derivative of the coefficients of a metric along a line. -/
theorem hasDerivAt_coefficient {y v : E} {t : ℝ} (hd : DifferentiableAt ℝ g (y + t • v)) (a b : E) :
    HasDerivAt (fun s : ℝ => g (y + s • v) a b) (fderiv ℝ g (y + t • v) v a b) t := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have h2 : DifferentiableAt ℝ (fun z => g z a b) (y + t • v) :=
    (hd.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  rw [← fderiv_bilin_apply hd]
  exact h2.hasFDerivAt.comp_hasDerivAt t h1

/-- The derivative of the square of the length of the position vector. -/
theorem hasDerivAt_apply_self {y : E} (hd : DifferentiableAt ℝ g y) (w : E) :
    HasDerivAt (fun s : ℝ => g (y + s • w) (y + s • w) (y + s • w))
      (fderiv ℝ g y w y y + g y y w + g y w y) 0 := by
  have hd0 : DifferentiableAt ℝ g (y + (0 : ℝ) • w) := by simpa using hd
  have h := ((hasDerivAt_coefficient hd0 y y).add ((hasDerivAt_id (0 : ℝ)).mul
    ((hasDerivAt_coefficient hd0 y w).add (hasDerivAt_coefficient hd0 w y)))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul (hasDerivAt_coefficient hd0 w w))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp
    ring
  · simp
    ring

/-- The derivative of the coefficients, when the position vector has its Euclidean length. -/
theorem fderiv_apply_self (h : ∀ y ∈ U, g y y y = ⟪y, y⟫) {y : E} (hy : y ∈ U)
    (hd : DifferentiableAt ℝ g y) (w : E) :
    fderiv ℝ g y w y y + g y y w + g y w y = 2 * ⟪y, w⟫ := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h2 : Continuous fun s : ℝ => y + s • w := by fun_prop
  refine ((hasDerivAt_apply_self hd w).unique ((h1.inner ℝ h1).congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [h2.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (by simpa using hy))] with s hs
      using h _ hs
  · simp only [zero_smul, add_zero, real_inner_comm y w]
    ring

variable [FiniteDimensional ℝ E]

namespace IsNormalMetric

variable (h : IsNormalMetric g U)
include h

theorem differentiableAt {y : E} (hy : y ∈ U) : DifferentiableAt ℝ g y :=
  (h.contDiffOn.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)

/-- The equation of the geodesics for a ray, in terms of the coefficients. -/
theorem fderiv_ray {v : E} {t : ℝ} (ht : t • v ∈ U) (w : E) :
    2 * fderiv ℝ g (t • v) v v w = fderiv ℝ g (t • v) w v v := by
  have hc : deriv (fun t : ℝ => t • v) = fun _ => v := by
    funext s
    simpa using ((hasDerivAt_id s).smul_const v).deriv
  have h1 := ((h.isGeodesicOn v).isParallelAlong_deriv t ht).2
  rw [hc] at h1
  have h2 : christoffel g (t • v) v v = 0 := neg_eq_zero.1 (h1.unique (hasDerivAt_const t v))
  have h3 : christoffelLower g (t • v) v v = 0 := by
    rw [← (isInvertible_of_pos (g (t • v)) (h.pos _ ht)).self_apply_inverse
      (christoffelLower g (t • v) v v)]
    exact (congrArg (g (t • v)) h2).trans (_root_.map_zero _)
  have h4 := christoffelLower_eq g (t • v) v v w
  rw [h3] at h4
  have h5 : (0 : ℝ) = (fderiv ℝ g (t • v) v v w + fderiv ℝ g (t • v) v v w -
    fderiv ℝ g (t • v) w v v) / 2 := h4
  linarith

/-- The rays are run at constant speed. -/
theorem apply_self_self {v : E} (hv : v ∈ U) : g v v v = ⟪v, v⟫ := by
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ U := fun t ht => by
    simpa using h.starConvex.add_smul_sub_mem hv ht.1 ht.2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (s • v) v v) 0 t := fun t ht => by
    have h1 := hasDerivAt_coefficient (y := 0) (v := v) (t := t)
      (by simpa using h.differentiableAt (hU t ht)) v v
    simp only [zero_add] at h1
    refine h1.congr_deriv ?_
    have h2 := h.fderiv_ray (hU t ht) v
    linarith
  have h1 := constant_of_has_deriv_right_zero (f := fun s : ℝ => g (s • v) v v)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [h.apply_zero] using h1

/-- **The lemma of Gauss.** -/
theorem apply_self {v : E} (hv : v ∈ U) (w : E) : g v v w = ⟪v, w⟫ := by
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ U := fun t ht => by
    simpa using h.starConvex.add_smul_sub_mem hv ht.1 ht.2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s * (g (s • v) v w - ⟪v, w⟫)) 0 t := fun t ht => by
    have h1 := hasDerivAt_coefficient (y := 0) (v := v) (t := t)
      (by simpa using h.differentiableAt (hU t ht)) v w
    simp only [zero_add] at h1
    refine ((hasDerivAt_id t).mul (h1.sub_const ⟪v, w⟫)).congr_deriv ?_
    have h2 := h.fderiv_ray (hU t ht) w
    have h3 := fderiv_apply_self (fun y hy => h.apply_self_self hy) (hU t ht)
      (h.differentiableAt (hU t ht)) w
    rw [h.symm _ (hU t ht) w] at h3
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real] at h3
    rcases ht.1.eq_or_lt with rfl | h0
    · simp [h.apply_zero]
    · simp only [id, one_mul]
      refine mul_left_cancel₀ h0.ne' ?_
      linear_combination h3 / 2 + t ^ 2 / 2 * h2
  have h1 := constant_of_has_deriv_right_zero
    (f := fun s : ℝ => s * (g (s • v) v w - ⟪v, w⟫))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [sub_eq_zero] using h1

end IsNormalMetric

/-- **Normal coordinates from the lemma of Gauss.** -/
theorem isNormalMetric_of_apply_self (h0 : 0 ∈ U) (hs : StarConvex ℝ 0 (U : Set E))
    (hg : ContDiffOn ℝ ∞ g U) (hsymm : ∀ y ∈ U, ∀ v w, g y v w = g y w v)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g y v v) (h : ∀ y ∈ U, ∀ w, g y y w = ⟪y, w⟫) :
    IsNormalMetric g U := by
  have hd : ∀ y ∈ U, DifferentiableAt ℝ g y := fun y hy =>
    (hg.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hopen : ∀ v : E, IsOpen {t : ℝ | t • v ∈ U} := fun v =>
    U.isOpen.preimage (f := fun t : ℝ => t • v) (by fun_prop)
  have hcoef : ∀ (v a b : E) (t : ℝ), t • v ∈ U →
      HasDerivAt (fun s : ℝ => g (s • v) a b) (fderiv ℝ g (t • v) v a b) t := fun v a b t ht => by
    simpa using hasDerivAt_coefficient (y := 0) (v := v) (t := t) (by simpa using hd _ ht) a b
  have hne : ∀ (v w : E) (t : ℝ), t ≠ 0 → t • v ∈ U → g (t • v) v w = ⟪v, w⟫ :=
    fun v w t ht hv => mul_left_cancel₀ ht (by simpa [inner_smul_left] using h _ hv w)
  have hline : ∀ (v w : E) (t : ℝ), t • v ∈ U → g (t • v) v w = ⟪v, w⟫ := by
    intro v w t hv
    rcases eq_or_ne t 0 with rfl | ht
    · refine tendsto_nhds_unique ((hcoef v v w 0 hv).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hopen v).mem_nhds hv)] with s hs hs'
        using (hne v w s hs hs').symm
    · exact hne v w t ht hv
  have h1 : ∀ (v w : E) (t : ℝ), t • v ∈ U → fderiv ℝ g (t • v) v v w = 0 := fun v w t hv =>
    (hcoef v v w t hv).unique <| (hasDerivAt_const t ⟪v, w⟫).congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((hopen v).mem_nhds hv) fun s hs => hline v w s hs
  have h1' : ∀ (v w : E) (t : ℝ), t • v ∈ U → fderiv ℝ g (t • v) v w v = 0 := fun v w t hv =>
    (hcoef v w v t hv).unique <| (hasDerivAt_const t ⟪v, w⟫).congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((hopen v).mem_nhds hv) fun s hs =>
        (hsymm _ hs w v).trans (hline v w s hs)
  have h2 : ∀ (v w : E) (t : ℝ), t • v ∈ U → fderiv ℝ g (t • v) w v v = 0 := by
    intro v w t hv
    rcases eq_or_ne t 0 with rfl | ht
    · have h3 := h1' (v + w) v 0 (by simpa using h0)
      have h4 := h1 v v 0 hv
      have h5 := h1 v w 0 hv
      have h6 := h1' w v 0 (by simpa using h0)
      simp only [zero_smul, map_add, FunLike.coe_add, Pi.add_apply] at *
      linarith
    · have h3 := fderiv_apply_self (fun y hy => h y hy y) hv (hd _ hv) w
      rw [hsymm _ hv w, h _ hv w] at h3
      have h4 : fderiv ℝ g (t • v) w (t • v) (t • v) = 0 := by linarith
      simpa [ht] using h4
  refine ⟨h0, hs, fun v w => ?_, hg, hsymm, hpos, fun v => ⟨hopen v, fun t ht => ?_⟩⟩
  · simpa using hline v w 0 (by simpa using h0)
  · have hc : deriv (fun t : ℝ => t • v) = fun _ => v := by
      funext s
      simpa using ((hasDerivAt_id s).smul_const v).deriv
    have h3 : christoffelLower g (t • v) v v = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [christoffelLower_eq, h1 v w t ht, h2 v w t ht]
      simp
    refine ⟨((hasDerivAt_id t).smul_const v).differentiableAt, ?_⟩
    rw [hc]
    refine (hasDerivAt_const t v).congr_deriv ?_
    change (0 : E) = -christoffel g (t • v) v v
    rw [christoffel, h3]
    simp

end Published3.Riemannian
