/-
The gradient of a solution with a large perturbation, in the mean.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.SeibergWitten.Generic.Coefficients
import Canon.Lemmas.SeibergWitten.LargeField.FrameBounds
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm

/-!
# The gradient of a solution in the mean

Let `φ` be the spinor of a solution on a three-manifold with a large perturbation `r v`.  The
integral of `|∇ φ|²` is at most `r ∫ (1 - |φ|²)` up to a constant, which depends only on the bounds
for the frame.

## Main results

* `SeibergWitten.LargeField.HasFrameBounds.exists_secondDeriv_le`: a bound for the second
  derivatives of the frame.
* `SeibergWitten.LargeField.integral_comp_mul_laplacian_nonpos`: the theorem of the divergence.
* `SeibergWitten.LargeField.exists_integral_gradientNorm_le`: the gradient of a solution.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {K : ℝ}

/-- The second derivatives of the frame and of the unit field have a bound that is square
integrable. -/
theorem HasFrameBounds.exists_secondDeriv_le (h : HasFrameBounds he u v K) :
    ∃ Z : Y → ℝ, Continuous Z ∧
      (∀ y i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z y) ∧
      (∀ y i j k, |frameDeriv e i (frameDeriv e j fun z => v z k) y| ≤ Z y) ∧
      ∫ y, Z y ^ 2 ∂frameVolume e ≤ 108 * K := by
  have hs (i : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he i
  have h1 (i j k l : Fin 3) : Continuous (frameDeriv e i (structureFunction he j k l)) :=
    (contMDiff_frameDeriv (hs i) (contMDiff_structureFunction he j k l)).continuous
  have h2 (i j k : Fin 3) : Continuous (frameDeriv e i (frameDeriv e j fun z => v z k)) :=
    (contMDiff_frameDeriv (hs i) (contMDiff_frameDeriv (hs j)
      (contMDiff_pi_space.1 h.smooth k))).continuous
  set S : Y → ℝ := fun y => (∑ m : Fin 3 × Fin 3 × Fin 3 × Fin 3,
    frameDeriv e m.1 (structureFunction he m.2.1 m.2.2.1 m.2.2.2) y ^ 2) +
      ∑ m : Fin 3 × Fin 3 × Fin 3, frameDeriv e m.1 (frameDeriv e m.2.1 fun z => v z m.2.2) y ^ 2
  have hS (y : Y) : 0 ≤ S y := by positivity
  refine ⟨fun y => √(S y), by fun_prop, fun y i j k l => Real.abs_le_sqrt ?_,
    fun y i j k => Real.abs_le_sqrt ?_, ?_⟩
  · exact (Finset.single_le_sum (f := fun m : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      frameDeriv e m.1 (structureFunction he m.2.1 m.2.2.1 m.2.2.2) y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, j, k, l))).trans
        (le_add_of_nonneg_right (by positivity))
  · exact (Finset.single_le_sum (f := fun m : Fin 3 × Fin 3 × Fin 3 =>
      frameDeriv e m.1 (frameDeriv e m.2.1 fun z => v z m.2.2) y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, j, k))).trans
        (le_add_of_nonneg_left (by positivity))
  · have h3 (m : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Integrable (fun y => frameDeriv e m.1
        (structureFunction he m.2.1 m.2.2.1 m.2.2.2) y ^ 2) (frameVolume e) :=
      integrable_frameVolume he ((h1 _ _ _ _).pow 2)
    have h4 (m : Fin 3 × Fin 3 × Fin 3) : Integrable (fun y => frameDeriv e m.1
        (frameDeriv e m.2.1 fun z => v z m.2.2) y ^ 2) (frameVolume e) :=
      integrable_frameVolume he ((h2 _ _ _).pow 2)
    simp only [Real.sq_sqrt (hS _), S]
    rw [integral_add (integrable_finsetSum _ fun m _ => h3 m)
      (integrable_finsetSum _ fun m _ => h4 m), integral_finsetSum _ fun m _ => h3 m,
      integral_finsetSum _ fun m _ => h4 m]
    refine (add_le_add (Finset.sum_le_sum fun m _ => h.integral_structureFunction_le _ _ _ _)
      (Finset.sum_le_sum fun m _ => h.integral_frameDeriv_le _ _ _)).trans_eq ?_
    simp
    ring

variable [T2Space Y]

/-- **The theorem of the divergence** for the gradient of a function `p`, with a weight that
increases with `p`. -/
theorem integral_comp_mul_laplacian_nonpos
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {p : Y → ℝ}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hm : Monotone χ) :
    ∫ y, χ (p y) * ∑ i, (frameDeriv e i (frameDeriv e i p) y +
      frameDivergence he i y * frameDeriv e i p y) ∂frameVolume e ≤ 0 := by
  have hd {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (i : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e i f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
  have hχp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => χ (p y) := hχ.contMDiff.comp hp
  have hi (i : Fin 3) : Continuous fun y => χ (p y) * (frameDeriv e i (frameDeriv e i p) y +
      frameDivergence he i y * frameDeriv e i p y) :=
    hχp.continuous.mul ((hd (hd hp i) i).continuous.add
      ((contMDiff_frameDivergence he i).continuous.mul (hd hp i).continuous))
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_frameVolume he (hi i)]
  refine Finset.sum_nonpos fun i _ => ?_
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => χ (p y) * frameDeriv e i p y := hχp.mul (hd hp i)
  rw [← integral_frameDeriv_add_frameDivergence_smul he i (hW.of_le (by simp))
    (.of_compactSpace _)]
  refine integral_mono (integrable_frameVolume he (hi i)) (integrable_frameVolume he
    ((hd hW i).continuous.add ((contMDiff_frameDivergence he i).continuous.smul hW.continuous)))
      fun y => ?_
  have h1 := congrFun (congrFun (pathDeriv_comp (e := e) hχ
    (isSmoothFunctionFamily_const (P := ℝ) hp) (some i)) 0) y
  have h2 := frameDeriv_fun_mul e i (hχp.mdifferentiableAt (x := y) (by simp))
    ((hd hp i).mdifferentiableAt (by simp))
  have h3 := mul_nonneg (hm.deriv_nonneg (x := p y)) (sq_nonneg (frameDeriv e i p y))
  simp only [pathDeriv] at h1
  simp only [h2, h1, smul_eq_mul]
  linarith

omit [CompactSpace Y] [T2Space Y] in
/-- The Laplacian of the square of the length of the spinor of a solution. -/
theorem le_sum_frameDeriv_norm_sq (h : HasFrameBounds he u v K) {r : ℝ} (hr : 0 < r)
    {x : MonopoleFloer.Field Y} (hx : IsPath he u v 0 r fun _ => x) {y : Y} (hx2 : ‖x.2 y‖ ^ 2 ≤ 2)
    {Z : ℝ} (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z) :
    gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 +
      r * ((‖x.2 y‖ ^ 2) ^ 2 - ‖x.2 y‖ ^ 2) - (Z ^ 2 + 5000 * (1 + K ^ 2)) ≤
    ∑ i, (frameDeriv e i (frameDeriv e i fun y => ‖x.2 y‖ ^ 2) y +
      frameDivergence he i y * frameDeriv e i (fun y => ‖x.2 y‖ ^ 2) y) := by
  have hs : IsSmoothField x := (isPath_const_iff.1 hx).1
  have hB (i j k : Fin 3) := h.abs_structureFunction_le i j k y
  have hK : 0 ≤ K := (abs_nonneg _).trans (hB 0 0 0)
  have h1 := pathLaplacian_norm_sq h.contMDiff_direction h.dotProduct_direction
    (isSmoothFunctionFamily_const hs.1) (isSmoothFunctionFamily_const hs.2) 0 y
  have h2 := covariantLaplacian_eq h.contMDiff_direction h.dotProduct_direction (hx.isPathAt 0 y)
  have h3 := norm_laplacianRemainder_le (u := u) hB hZ (fun _ => x.1) (fun _ => x.2) 0
  have h4 := abs_sum_frameDivergence_mul_le h.contMDiff_direction h.dotProduct_direction hB hs.2
    (fun _ => x.1) 0
  have h5 : |⟪x.2 y, imQ (v y) * x.2 y * imQ (direction he u y)⟫| ≤ ‖x.2 y‖ * ‖x.2 y‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_imQ (h.dotProduct_self y), norm_imQ (h.dotProduct_direction y),
      one_mul, mul_one]
  have h6 := (abs_real_inner_le_norm (x.2 y) _).trans
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg (x.2 y)))
  rw [Finset.sum_add_distrib, ← pathLaplacian_const _ 0 y]
  rw [← gradientNorm_sq, h2, inner_add_right, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  rw [h1]
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun _ => x.1) (f := fun _ => x.2) 0 y
  set G := gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y
  set s := ‖x.2 y‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 3 / 2 := by nlinarith
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0 0 0 0)
  have h7 : s * (K * G) ≤ 3 / 2 * (K * G) := mul_le_mul_of_nonneg_right hs1 (by positivity)
  have h8 : s ^ 2 * (9 * Z + 27 * K ^ 2) ≤ 2 * (9 * Z + 27 * K ^ 2) :=
    mul_le_mul_of_nonneg_right hx2 (by positivity)
  have h9 := mul_le_mul_of_nonneg_left (abs_le.1 h5).1 hr.le
  have h10 := (abs_le.1 h4).1
  have h11 := (abs_le.1 h6).1
  nlinarith [sq_nonneg (G - 135 / 2 * K), sq_nonneg (Z - 18)]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The square of the length of the gradient of a solution is continuous. -/
theorem continuous_gradientNorm_sq (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    Continuous fun y => gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 :=
  ((isSmoothFunctionFamily_gradientNorm_sq hdir (isSmoothFunctionFamily_const hx.1)
    (isSmoothFunctionFamily_const hx.2)).contMDiff 0).continuous

/-- The gradient of a solution with a weight that increases with the length of the spinor. -/
theorem integral_comp_mul_gradientNorm_le (h : HasFrameBounds he u v K) {r : ℝ} (hr : 0 < r)
    {x : MonopoleFloer.Field Y} (hx : IsPath he u v 0 r fun _ => x) (hx2 : ∀ y, ‖x.2 y‖ ^ 2 ≤ 2)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hm : Monotone χ) (h01 : ∀ s, χ s ∈ Icc 0 1) :
    ∫ y, χ (‖x.2 y‖ ^ 2) * (gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 +
      r * ((‖x.2 y‖ ^ 2) ^ 2 - ‖x.2 y‖ ^ 2)) ∂frameVolume e ≤
        108 * K + 5000 * (1 + K ^ 2) * K := by
  have hs : IsSmoothField x := (isPath_const_iff.1 hx).1
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ‖x.2 y‖ ^ 2 :=
    (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_const (P := ℝ) hs.2)).contMDiff 0
  have hd {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (i : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e i f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
  have hχp : Continuous fun y => χ (‖x.2 y‖ ^ 2) := hχ.continuous.comp hp.continuous
  have hpc := hp.continuous
  have hG := continuous_gradientNorm_sq (he := he) h.contMDiff_direction hs
  obtain ⟨Z, hZc, hZ, -, hZi⟩ := h.exists_secondDeriv_le
  have hi1 : Integrable (fun y => χ (‖x.2 y‖ ^ 2) *
      ∑ i, (frameDeriv e i (frameDeriv e i fun y => ‖x.2 y‖ ^ 2) y +
        frameDivergence he i y * frameDeriv e i (fun y => ‖x.2 y‖ ^ 2) y)) (frameVolume e) :=
    integrable_frameVolume he (hχp.mul (continuous_finsetSum _ fun i _ =>
      (hd (hd hp i) i).continuous.add ((contMDiff_frameDivergence he i).continuous.mul
        (hd hp i).continuous)))
  have hi2 : Integrable (fun y => Z y ^ 2) (frameVolume e) := integrable_frameVolume he (hZc.pow 2)
  have hi3 : Integrable (fun _ : Y => 5000 * (1 + K ^ 2)) (frameVolume e) :=
    integrable_frameVolume he continuous_const
  have h1 := integral_comp_mul_laplacian_nonpos he hp hχ hm
  have hK : 0 ≤ K := measureReal_nonneg.trans h.volume_le
  have h2 := mul_le_mul_of_nonneg_left h.volume_le (by positivity : 0 ≤ 5000 * (1 + K ^ 2))
  refine (integral_mono (integrable_frameVolume he (by fun_prop)) (hi1.add (hi2.add hi3))
    fun y => ?_).trans ?_
  · have h3 := le_sum_frameDeriv_norm_sq h hr hx (hx2 y) (hZ y)
    have h4 := h01 (‖x.2 y‖ ^ 2)
    have h5 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 h3) h4.1
    have h6 := mul_le_of_le_one_left (by positivity : 0 ≤ Z y ^ 2 + 5000 * (1 + K ^ 2)) h4.2
    refine h5.trans ?_
    rw [mul_add]
    exact add_le_add le_rfl h6
  · rw [integral_add' hi1 (hi2.add hi3), integral_add' hi2 hi3, integral_const, smul_eq_mul,
      mul_comm]
    linarith

/-- **The gradient of a solution in the mean.** -/
theorem exists_integral_gradientNorm_le (K : ℝ) :
    ∃ C, ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ), HasFrameBounds he u v K → ∀ r > 0,
        ∀ x, IsPath he u v 0 r (fun _ => x) → (∀ y, ‖x.2 y‖ ^ 2 ≤ 2) →
          ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e ≤
            r * ∫ y, (1 - ‖x.2 y‖ ^ 2) ∂frameVolume e + C ∧
          r * ∫ y, max (‖x.2 y‖ ^ 2 - 1) 0 ∂frameVolume e ≤ C := by
  refine ⟨K + (108 * K + 5000 * (1 + K ^ 2) * K), fun e he u v h r hr x hx hx2 => ?_⟩
  have hK : 0 ≤ K := measureReal_nonneg.trans h.volume_le
  have hs : IsSmoothField x := (isPath_const_iff.1 hx).1
  have hp : Continuous fun y => ‖x.2 y‖ ^ 2 := hs.2.continuous.norm.pow 2
  have hG := continuous_gradientNorm_sq (he := he) h.contMDiff_direction hs
  constructor
  · have h1 := integral_comp_mul_gradientNorm_le h hr hx hx2 (χ := fun _ => 1) contDiff_const
      monotone_const fun _ => ⟨zero_le_one, le_rfl⟩
    have h2 : ∫ y, (gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 -
        r * (1 - ‖x.2 y‖ ^ 2)) ∂frameVolume e ≤ 108 * K + 5000 * (1 + K ^ 2) * K := by
      refine (integral_mono (integrable_frameVolume he (by fun_prop))
        (integrable_frameVolume he (by fun_prop)) fun y => ?_).trans h1
      have h3 := mul_nonneg hr.le (sq_nonneg (‖x.2 y‖ ^ 2 - 1))
      linarith
    rw [integral_sub (integrable_frameVolume he hG) (integrable_frameVolume he (by fun_prop)),
      integral_const_mul] at h2
    linarith
  · have hχ : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (r * (s - 1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h1 := integral_comp_mul_gradientNorm_le h hr hx hx2 hχ
      (fun s t hst => Real.smoothTransition.monotone (by gcongr))
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hχp : Continuous fun y => Real.smoothTransition (r * (‖x.2 y‖ ^ 2 - 1)) :=
      hχ.continuous.comp hp
    have hi1 : Integrable (fun _ : Y => (1 : ℝ)) (frameVolume e) :=
      integrable_frameVolume he continuous_const
    have hi2 : Integrable (fun y => Real.smoothTransition (r * (‖x.2 y‖ ^ 2 - 1)) *
        (gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 +
          r * ((‖x.2 y‖ ^ 2) ^ 2 - ‖x.2 y‖ ^ 2))) (frameVolume e) :=
      integrable_frameVolume he (by fun_prop)
    rw [← integral_const_mul]
    refine (integral_mono (integrable_frameVolume he (by fun_prop)) (hi1.add hi2)
      fun y => ?_).trans ?_
    · have h2 := sq_nonneg (gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y)
      have h3 := Real.smoothTransition.nonneg (r * (‖x.2 y‖ ^ 2 - 1))
      simp only [Pi.add_apply]
      rcases le_total (‖x.2 y‖ ^ 2) 1 with h4 | h4
      · rw [max_eq_right (by linarith), Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith))]
        norm_num
      · have h5 : 0 ≤ r * (‖x.2 y‖ ^ 2 - 1) := mul_nonneg hr.le (by linarith)
        have h6 : r * (‖x.2 y‖ ^ 2 - 1) ≤ r * ((‖x.2 y‖ ^ 2) ^ 2 - ‖x.2 y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hr.le
        rw [max_eq_left (by linarith)]
        rcases le_total (r * (‖x.2 y‖ ^ 2 - 1)) 1 with h7 | h7
        · have := mul_nonneg h3 (add_nonneg h2 (h5.trans h6))
          linarith
        · rw [Real.smoothTransition.one_of_one_le h7]
          linarith
    · rw [integral_add' hi1 hi2, integral_const, smul_eq_mul, mul_one]
      exact add_le_add h.volume_le h1

end SeibergWitten.LargeField
