/-
An arch of the half-plane that has a continuous tangent and is not smooth.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Surface.HalfPlaneArcs

/-!
# An arch with a jump of the curvature

The arch `x₀ = (1 - x₁²) (2 + x₁ |x₁|)` over `-1 ≤ x₁ ≤ 1` of the closed half-plane is the image of
a continuously differentiable curve with nowhere vanishing velocity. No smooth curve on it passes
its point over `x₁ = 0` with a velocity other than zero.

## Main results

* `ContDiffAt.deriv_eq_zero_of_mul_abs`: where a smooth function `y` has a zero and `y |y|` is
  smooth, the derivative of `y` vanishes.
* `Surface.HalfPlaneArcs.mfderivWithin_eq_zero_of_kinkedArch`: a smooth curve on the arch stops over
  `x₁ = 0`.
* `Surface.HalfPlaneArcs.graphCurve_kinkedArch_spec`: the arch as a continuously differentiable
  arc that is transverse to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

/-- Where `y` has a zero and both `y` and `y |y|` are twice continuously differentiable, the
derivative of `y` vanishes. -/
theorem ContDiffAt.deriv_eq_zero_of_mul_abs {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t)
    (h0 : y t = 0) (h : ContDiffAt ℝ 2 (fun u => y u * |y u|) t) : deriv y t = 0 := by
  by_contra hne
  have hd {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t := by
    have h1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const 1)
  have h1 : (fun u => |y u|) =ᶠ[𝓝 t] fun u => deriv (fun u => y u * |y u|) u / deriv y u / 2 := by
    filter_upwards [hy.eventually (by simp), (hd hy).continuousAt.eventually_ne hne] with u hu hu'
    have h2 : deriv (fun u => y u * |y u|) u = 2 * |y u| * deriv y u :=
      ((Real.hasDerivAt_mul_abs (y u)).comp u (hu.differentiableAt two_ne_zero).hasDerivAt).deriv
    rw [h2]
    field_simp
  have h2 : DifferentiableAt ℝ (fun u => |y u|) t :=
    (((hd h).div (hd hy) hne).div_const 2).congr_of_eventuallyEq h1
  have h3 : HasDerivAt (fun u => |y u|) 0 t := by
    have h4 : IsLocalMin (fun u => |y u|) t := Filter.Eventually.of_forall fun u => by simp [h0]
    exact h4.hasDerivAt_eq_zero h2.hasDerivAt ▸ h2.hasDerivAt
  refine hne (HasDerivAt.deriv ?_)
  rw [hasDerivAt_iff_isLittleO] at h3 ⊢
  simpa [h0] using h3

noncomputable section

namespace Surface.HalfPlaneArcs

/-- The height of the arch over the point `(0, u)` of the boundary line. -/
def kinkedArch (u : ℝ) : ℝ :=
  (1 - u ^ 2) * (2 + u * |u|)

/-- The derivative of the height. -/
theorem hasDerivAt_kinkedArch (u : ℝ) :
    HasDerivAt kinkedArch (-(2 * u) * (2 + u * |u|) + (1 - u ^ 2) * (2 * |u|)) u :=
  (((hasDerivAt_pow 2 u).const_sub 1).mul
    ((Real.hasDerivAt_mul_abs u).const_add 2)).congr_deriv (by simp)

/-- A smooth curve on the arch has velocity zero where it passes the point over `0`. -/
theorem mfderivWithin_eq_zero_of_kinkedArch {σ : ℝ → EuclideanHalfSpace 2} {s : Set ℝ} {t : ℝ}
    (hs : s ∈ 𝓝 t) (hd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) 2 σ s)
    (hσ : ∀ u ∈ s, (σ u).1 0 = kinkedArch ((σ u).1 1)) (ht : (σ t).1 1 = 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) σ s t = 0 := by
  have hc : ContDiffAt ℝ 2 (fun u => (σ u).1) t :=
    (contMDiffOn_iff_contDiffOn.1 ((𝓡∂ 2).contMDiff.comp_contMDiffOn hd)).contDiffAt hs
  have hy : ContDiffAt ℝ 2 (fun u => (σ u).1 1) t := contDiffAt_euclidean.1 hc 1
  have hx : ContDiffAt ℝ 2 (fun u => (σ u).1 0) t := contDiffAt_euclidean.1 hc 0
  have h1 : 1 - (σ t).1 1 ^ 2 ≠ 0 := by simp [ht]
  have h2 : deriv (fun u => (σ u).1 1) t = 0 := by
    have hz : ContDiffAt ℝ 2 (fun u => 1 - (σ u).1 1 ^ 2) t := contDiffAt_const.sub (hy.pow 2)
    refine hy.deriv_eq_zero_of_mul_abs ht (ContDiffAt.congr_of_eventuallyEq
      ((hx.div hz h1).sub (contDiffAt_const (c := (2 : ℝ)))) ?_)
    filter_upwards [hs, hz.continuousAt.eventually_ne h1] with u hu hu'
    show _ = (σ u).1 0 / (1 - (σ u).1 1 ^ 2) - 2
    rw [hσ u hu, kinkedArch, mul_div_cancel_left₀ _ hu', add_sub_cancel_left]
  have h3 : HasDerivAt (fun u => (σ u).1 1) 0 t :=
    (hy.differentiableAt two_ne_zero).hasDerivAt.congr_deriv h2
  have h4 : HasDerivAt (fun u => (σ u).1 0) 0 t :=
    (((hasDerivAt_kinkedArch _).comp t h3).congr_deriv (mul_zero _)).congr_of_eventuallyEq
      (Filter.mem_of_superset hs hσ)
  have h5 := (hd t (mem_of_mem_nhds hs)).mdifferentiableWithinAt two_ne_zero
  refine ContinuousLinearMap.ext_ring (PiLp.ext fun i => ?_)
  fin_cases i
  · exact ((hasDerivWithinAt_val_apply h5 0).hasDerivAt hs).unique h4
  · exact ((hasDerivWithinAt_val_apply h5 1).hasDerivAt hs).unique h3

/-- The arch lies over the segment from `-1` to `1`. -/
theorem kinkedArch_pos {u : ℝ} (hu : u ∈ Ioo (-1) 1) : 0 < kinkedArch u := by
  have h1 : |(u * |u|)| ≤ 1 := by
    rw [abs_mul, abs_abs]
    exact mul_le_one₀ (abs_lt.2 hu).le (abs_nonneg _) (abs_lt.2 hu).le
  exact mul_pos (by nlinarith [hu.1, hu.2]) (by linarith [(abs_le.1 h1).1])

/-- **An arch that is differentiable only once.** It is the image of a curve with a continuous and
nowhere vanishing velocity, meets the boundary of the half-plane in its two ends only and is
transverse to the boundary there. -/
theorem graphCurve_kinkedArch_spec :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) 1 (graphCurve kinkedArch (-1) 1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve kinkedArch (-1) 1) (Icc 0 1) t ≠ 0) ∧
      InjOn (graphCurve kinkedArch (-1) 1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, graphCurve kinkedArch (-1) 1 t ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ),
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve kinkedArch (-1) 1) (Icc 0 1) e (1 : ℝ) ∉
          Manifold.boundaryTangentSpace (𝓡∂ 2) (graphCurve kinkedArch (-1) 1 e) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ha : kinkedArch (-1) = 0 := by simp [kinkedArch]
  have hb : kinkedArch 1 = 0 := by simp [kinkedArch]
  have h0 := nonneg_of_pos (fun _ => kinkedArch_pos) ha hb
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, graphCurve kinkedArch (-1) 1 t ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := fun t ht =>
    graphCurve_mem_boundary_iff hab (fun _ => kinkedArch_pos) ha hb ht
  have hf : ContDiff ℝ 1 kinkedArch :=
    (contDiff_const.sub (contDiff_id.pow 2)).mul (contDiff_const.add Real.contDiff_one_mul_abs)
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) 1 (graphCurve kinkedArch (-1) 1) (Icc 0 1) := by
    refine Manifold.contMDiffOn_of_model_comp (contMDiffOn_iff_contDiffOn.2 ?_)
    refine ContDiffOn.congr (f := fun t : ℝ => (!₂[kinkedArch (-1 + (1 - -1) * t),
      -1 + (1 - -1) * t] : EuclideanSpace ℝ (Fin 2))) (ContDiff.contDiffOn (contDiff_euclidean.2
        fun i => ?_)) fun t ht => ?_
    · fin_cases i
      · exact hf.comp (by fun_prop)
      · show ContDiff ℝ 1 fun t : ℝ => -1 + (1 - -1) * t
        fun_prop
    · simpa [graphCurve] using h0 _ (add_mul_mem_Icc hab.le ht)
  have hin (t : ℝ) : HasDerivAt (fun t : ℝ => -1 + (1 - -1) * t) 2 t := by
    have h := ((hasDerivAt_id' t).const_mul (1 - -1 : ℝ)).const_add (-1)
    norm_num at h ⊢
    exact h
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  refine ⟨hsm, fun t ht h => ?_, (injective_graphCurve hab.ne).injOn, hbd, fun e he h => ?_⟩
  · have h1 := (hu t ht).eq_deriv _ (hasDerivWithinAt_val_apply
      (hsm.mdifferentiableOn one_ne_zero t ht) 1) (hin t).hasDerivWithinAt
    rw [h] at h1
    exact two_ne_zero h1.symm
  · have he' : e ∈ Icc (0 : ℝ) 1 := by
      rcases he with rfl | rfl <;> simp
    have h1 := (hu e he').eq_deriv _ (hasDerivWithinAt_val_apply
      (hsm.mdifferentiableOn one_ne_zero e he') 0)
      ((((hasDerivAt_kinkedArch _).comp e (hin e)).hasDerivWithinAt).congr (fun t ht => by
        rw [graphCurve_val_zero, max_eq_left (h0 _ (add_mul_mem_Icc hab.le ht))]; rfl) (by
        rw [graphCurve_val_zero, max_eq_left (h0 _ (add_mul_mem_Icc hab.le he'))]; rfl))
    rw [(mem_boundaryTangentSpace_iff ((hbd e he').2 he) _).1 h] at h1
    rcases he with rfl | rfl <;> norm_num at h1

end Surface.HalfPlaneArcs

end
