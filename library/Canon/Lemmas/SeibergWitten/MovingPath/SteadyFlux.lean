/-
The flux of the curvature where the field does not move.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.BoundedPath
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.LargeField.SlabIntegral
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries

/-!
# The flux where the field does not move

Let `η` be a one-form on a closed three-manifold. If a path of spinors has no zeros where `η` is not
closed, is in a line bundle there that does not depend on the time, and has a bounded logarithmic
derivative, then the flux of the curvature against `η` is bounded up to a constant: the connections
change by the derivative of the phase of the spinor, up to the differential of a function.

## Main results

* `SeibergWitten.MovingPath.deriv_phase_sub_frameDeriv`: the derivatives of the phase.
* `SeibergWitten.MovingPath.exists_abs_flux_sub_le`: the bound for the change of the flux.
-/

open EmbeddedContact Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

private theorem cutInverse_mul_self {x : ℝ} (hx : 1 ≤ x) : cutInverse (x ^ 2) * x ^ 2 = 1 := by
  rw [mul_comm, mul_cutInverse, Real.smoothTransition.one_of_one_le]
  nlinarith

/-- The product of a spinor with an element of the complex line of `q`. -/
theorem sq_norm_mul_inner_mul_imQ {v n : Fin 3 → ℝ} {q d : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1) (h0 : q ≠ 0)
    (hq : imQ v * q = q * imQ n) (hd : imQ v * d = d * imQ n) (x : ℍ[ℝ]) :
    ‖q‖ ^ 2 * ⟪x * imQ n, d⟫ = ⟪d, q⟫ * ⟪x * imQ n, q⟫ - ⟪d * imQ n, q⟫ * ⟪x, q⟫ := by
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 := eq_inner_smul_sub hn (q := ‖q‖⁻¹ • q)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq0])
    (by rw [mul_smul_comm, hq, smul_mul_assoc]) hd
  have h2 := congrArg (fun w => ⟪x * imQ n, w⟫) h1
  simp only [inner_sub_right, real_inner_smul_right, smul_mul_assoc,
    inner_mul_imQ_mul_imQ hn x q] at h2
  rw [h2]
  field_simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
  {v η : Y → Fin 3 → ℝ} {K : Set Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir in
private theorem isSmoothFunctionFamily_phase (ha : IsSmoothFunctionFamily a)
    (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) : IsSmoothFunctionFamily fun t y =>
      cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f i t y :=
  isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℝ)
    (contDiff_cutInverse.contMDiff.comp (isSmoothFunctionFamily_norm_sq hf))
    (isSmoothFunctionFamily_phaseDeriv hdir ha hf i)

include hdir hn in
/-- **The derivatives of the phase** of a path of spinors in a line bundle that does not depend on
the time. -/
theorem deriv_phase_sub_frameDeriv (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    {t : ℝ} {y : Y} (h : ∀ᶠ p in 𝓝 (t, y), 1 ≤ ‖f p.1 p.2‖ ∧
      imQ (v p.2) * f p.1 p.2 = f p.1 p.2 * imQ (direction he u p.2)) (k : Fin 3) :
    deriv (fun s => cutInverse (‖f s y‖ ^ 2) * phaseDeriv he u a f (some k) s y) t -
      frameDeriv e k (fun y => cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f none t y) y =
        deriv (fun s => a s y k) t / 2 := by
  have hL := isSmoothFunctionFamily_norm_sq hf
  have hq : IsSmoothFunctionFamily fun t y => cutInverse (‖f t y‖ ^ 2) :=
    contDiff_cutInverse.contMDiff.comp hL
  have h1 (i j : Option (Fin 3)) := congrFun (congrFun (pathDeriv_bilin (e := e)
    (ContinuousLinearMap.mul ℝ ℝ) hq (isSmoothFunctionFamily_phaseDeriv hdir ha hf j) i) t) y
  have h2 (i : Option (Fin 3)) := congrFun (congrFun (pathDeriv_bilin (e := e)
    (ContinuousLinearMap.mul ℝ ℝ) hq hL i) t) y
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2
  have h3 (i : Option (Fin 3)) : pathDeriv e i (fun t y => cutInverse (‖f t y‖ ^ 2)) t y *
      ‖f t y‖ ^ 2 + cutInverse (‖f t y‖ ^ 2) * (2 * ⟪covariantPath he u a i f t y, f t y⟫) = 0 := by
    have h4 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn i hf hf) t) y
    simp only [real_inner_self_eq_norm_sq] at h4
    rw [two_mul]
    nth_rw 2 [real_inner_comm]
    rw [← h4, ← h2, pathDeriv_congr (g := fun _ _ => 1) (h.mono fun p hp =>
      cutInverse_mul_self hp.1), pathDeriv_const]
  have h4 : imQ (v y) * covariantPath he u a none f t y =
      covariantPath he u a none f t y * imQ (direction he u y) := by
    have h5 := (hf.differentiableAt y t).hasDerivAt
    have h6 : (fun s => imQ (v y) * f s y) =ᶠ[𝓝 t] fun s => f s y * imQ (direction he u y) :=
      h.curry_nhds.mono fun s hs => hs.self_of_nhds.2
    rw [covariantPath_none, ← (h5.const_mul _).deriv, h6.deriv_eq, (h5.mul_const _).deriv]
  obtain ⟨h5, h6⟩ := h.self_of_nhds
  have h0 : f t y ≠ 0 := norm_pos_iff.1 (by linarith)
  have h7 := sq_norm_mul_inner_mul_imQ (hn y) h0 h6 h4 (covariantPath he u a (some k) f t y)
  have h8 : ⟪covariantPath he u a none f t y * imQ (direction he u y),
      covariantPath he u a (some k) f t y⟫ = -⟪covariantPath he u a (some k) f t y *
        imQ (direction he u y), covariantPath he u a none f t y⟫ := by
    rw [inner_mul_imQ, real_inner_comm]
  have h9 := (h1 none (some k)).trans (congrArg _ (congrArg _
    (pathDeriv_phaseDeriv hdir hn ha hf none (some k) t y)))
  have h10 := (h1 (some k) none).trans (congrArg _ (congrArg _
    (pathDeriv_phaseDeriv hdir hn ha hf (some k) none t y)))
  rw [covariantPath_sub_comm_time ha k hf, sub_mul, smul_mul_assoc, mul_assoc (f t y),
    imQ_mul_self_of_dotProduct_self (hn y), mul_neg_one, inner_sub_left, real_inner_smul_left,
    inner_neg_left, real_inner_self_eq_norm_sq] at h9
  rw [h8] at h10
  have h11 : pathDeriv e none (fun t y => cutInverse (‖f t y‖ ^ 2) *
      phaseDeriv he u a f (some k) t y) t y - pathDeriv e (some k)
        (fun t y => cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f none t y) t y =
          deriv (fun s => a s y k) t / 2 := by
    rw [h9, h10]
    refine mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) ?_
    simp only [phaseDeriv]
    linear_combination ⟪covariantPath he u a (some k) f t y * imQ (direction he u y), f t y⟫ *
      h3 none - ⟪covariantPath he u a none f t y * imQ (direction he u y), f t y⟫ * h3 (some k) +
      2 * cutInverse (‖f t y‖ ^ 2) * h7 +
      ‖f t y‖ ^ 2 * (deriv (fun s => a s y k) t / 2) * cutInverse_mul_self h5
  exact h11

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir in
/-- **The flux** of the curvature through a one-form changes by an integral over the part where this
is not closed. -/
theorem flux_sub_flux (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {a a' : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (ha' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a') :
    ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u a y ∂frameVolume e -
        ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u a' y ∂frameVolume e =
      ∫ y, ∑ k, a y k * frameCurl he (fun i y => η y i) k y ∂frameVolume e -
        ∫ y, ∑ k, a' y k * frameCurl he (fun i y => η y i) k y ∂frameVolume e := by
  have hB {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      Integrable (fun y => η y ⬝ᵥ MonopoleFloer.starCurvature he u a y) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
      (contMDiff_pi_space.1 hη k).continuous.mul ((isSmoothFunctionFamily_starCurvature (he := he)
        hdir (LargeField.isSmoothFunctionFamily_const ha) k).contMDiff 0).continuous)
  have hC {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      Integrable (fun y => ∑ k, η y k * frameCurl he (fun i y => a y i) k y) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
      (contMDiff_pi_space.1 hη k).continuous.mul
        (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he ha) k).continuous)
  rw [← FrameHodge.integral_sum_mul_frameCurl_comm he hη ha,
    ← FrameHodge.integral_sum_mul_frameCurl_comm he hη ha', ← integral_sub (hB ha) (hB ha'),
    ← integral_sub (hC ha) (hC ha')]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [dotProduct, starCurvature_eq_frameCurl_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

section Form

variable (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
  (hηK : ∀ y ∉ K, ∀ k, frameCurl he (fun i y => η y i) k y = 0)

include hdir hn hη hηK in
/-- The difference of the phase and the connections, against the exterior derivative of `η`, does
not depend on the time. -/
private theorem integral_phase_sub_eq (ha : IsSmoothFunctionFamily a)
    (hf : IsSmoothFunctionFamily f) {s t : ℝ} (hst : s < t) (h : ∀ τ ∈ Icc s t, ∀ y ∈ K,
      1 ≤ ‖f τ y‖ ∧ imQ (v y) * f τ y = f τ y * imQ (direction he u y)) :
    ∫ y, ∑ k, frameCurl he (fun i y => η y i) k y *
      (cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f (some k) t y - a t y k / 2) ∂frameVolume e =
    ∫ y, ∑ k, frameCurl he (fun i y => η y i) k y *
      (cutInverse (‖f s y‖ ^ 2) * phaseDeriv he u a f (some k) s y - a s y k / 2)
        ∂frameVolume e := by
  have hc := contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hη)
  have hθ := isSmoothFunctionFamily_phase hdir ha hf
  have hak (k : Fin 3) : IsSmoothFunctionFamily fun t y => a t y k :=
    ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  let F : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, frameCurl he (fun i y => η y i) k p.2 *
      (cutInverse (‖f p.1 p.2‖ ^ 2) * phaseDeriv he u a f (some k) p.1 p.2 - a p.1 p.2 k / 2),
    continuous_finsetSum _ fun k _ => ((hc k).continuous.comp continuous_snd).mul
      ((hθ (some k)).continuous.sub ((hak k).continuous.div_const 2))⟩
  let F' : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, frameCurl he (fun i y => η y i) k p.2 *
      (deriv (fun s => cutInverse (‖f s p.2‖ ^ 2) * phaseDeriv he u a f (some k) s p.2) p.1 -
        deriv (fun s => a s p.2 k) p.1 / 2),
    continuous_finsetSum _ fun k _ => ((hc k).continuous.comp continuous_snd).mul
      ((hθ (some k)).deriv.continuous.sub ((hak k).deriv.continuous.div_const 2))⟩
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun s => F (s, y)) (F' (t, y)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (((hθ (some k)).differentiableAt y t).hasDerivAt.fun_sub
        (((hak k).differentiableAt y t).hasDerivAt.div_const 2)).const_mul
          (frameCurl he (fun i y => η y i) k y)
  have h2 := hasDerivAt_setIntegral_frameVolume he univ h1
  obtain ⟨τ, hτ, h3⟩ := exists_hasDerivAt_eq_slope _ _ hst
    (fun τ _ => (h2 τ).continuousAt.continuousWithinAt) fun τ _ => h2 τ
  have h4 (y : Y) : F' (τ, y) = ∑ k, frameCurl he (fun i y => η y i) k y *
      frameDeriv e k (fun y => cutInverse (‖f τ y‖ ^ 2) * phaseDeriv he u a f none τ y) y := by
    simp only [F', ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (frameCurl he (fun i y => η y i) k y) 0 with h5 | h5
    · rw [h5, zero_mul, zero_mul]
    · have h6 : y ∈ interior K := mem_interior.2 ⟨{z | frameCurl he (fun i y => η y i) k z ≠ 0},
        fun z hz => by_contra fun h7 => hz (hηK z h7 k),
        isOpen_ne_fun (hc k).continuous continuous_const, h5⟩
      rw [← deriv_phase_sub_frameDeriv (v := v) hdir hn ha hf _ k, sub_sub_cancel]
      filter_upwards [(isOpen_Ioo.prod isOpen_interior).mem_nhds ⟨hτ, h6⟩] with p hp
        using h _ (Ioo_subset_Icc_self hp.1) _ (interior_subset hp.2)
  have hψ := (hθ none).contMDiff τ
  rw [setIntegral_univ, integral_congr_ae (ae_of_all _ h4),
    FrameHodge.integral_sum_frameCurl_mul_eq_zero he hη (FrameHodge.contMDiff_frameDeriv_pi he hψ)
      fun k y => frameCurl_frameDeriv he hψ k y, eq_comm, div_eq_zero_iff,
    or_iff_left (sub_ne_zero.2 hst.ne'), sub_eq_zero, setIntegral_univ, setIntegral_univ] at h3
  exact h3

include hdir hn hη hηK in
/-- The bound for the change of the flux for a spinor of length at least one. -/
private theorem abs_flux_sub_le {D : ℝ} (ha : IsSmoothFunctionFamily a)
    (hf : IsSmoothFunctionFamily f) {s t : ℝ} (hst : s < t) (h : ∀ τ ∈ Icc s t, ∀ y ∈ K,
      1 ≤ ‖f τ y‖ ∧ imQ (v y) * f τ y = f τ y * imQ (direction he u y) ∧
        gradientNorm he u a f τ y ≤ D * ‖f τ y‖) :
    |∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y ∂frameVolume e -
      ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a s) y ∂frameVolume e| ≤
        4 * |D| * ∫ y, ∑ k, |frameCurl he (fun i y => η y i) k y| ∂frameVolume e := by
  have hc := contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hη)
  have hT (t : ℝ) : Integrable (fun y => ∑ k, frameCurl he (fun i y => η y i) k y *
      (cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f (some k) t y)) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (hc k).continuous.mul
      ((isSmoothFunctionFamily_phase hdir ha hf (some k)).contMDiff t).continuous)
  have hA (t : ℝ) : Integrable (fun y => ∑ k, a t y k * frameCurl he (fun i y => η y i) k y)
      (frameVolume e) := integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
    (contMDiff_pi_space.1 (ha.contMDiff t) k).continuous.mul (hc k).continuous)
  have h1 := integral_phase_sub_eq hdir hn hη hηK ha hf hst fun τ hτ y hy =>
    ⟨(h τ hτ y hy).1, (h τ hτ y hy).2.1⟩
  have h2 (t : ℝ) : ∫ y, ∑ k, frameCurl he (fun i y => η y i) k y *
      (cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f (some k) t y - a t y k / 2) ∂frameVolume e =
        ∫ y, ∑ k, frameCurl he (fun i y => η y i) k y *
          (cutInverse (‖f t y‖ ^ 2) * phaseDeriv he u a f (some k) t y) ∂frameVolume e -
        (∫ y, ∑ k, a t y k * frameCurl he (fun i y => η y i) k y ∂frameVolume e) / 2 := by
    rw [← integral_div, ← integral_sub (hT t) ((hA t).div_const 2)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 := flux_sub_flux (he := he) (u := u) hdir hη (ha.contMDiff t) (ha.contMDiff s)
  have h4 : ∀ τ ∈ Icc s t, |∫ y, ∑ k, frameCurl he (fun i y => η y i) k y *
      (cutInverse (‖f τ y‖ ^ 2) * phaseDeriv he u a f (some k) τ y) ∂frameVolume e| ≤
        |D| * ∫ y, ∑ k, |frameCurl he (fun i y => η y i) k y| ∂frameVolume e := by
    intro τ hτ
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_frameVolume he (continuous_finsetSum _
      fun k _ => (hc k).continuous.abs)).const_mul _) (ae_of_all _ fun y => ?_)
    rw [Finset.mul_sum, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hy : y ∈ K
    · obtain ⟨h5, -, h6⟩ := h τ hτ y hy
      have h7 : 0 ≤ cutInverse (‖f τ y‖ ^ 2) :=
        div_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
      have h8 : |phaseDeriv he u a f (some k) τ y| ≤ |D| * ‖f τ y‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_mul, norm_imQ (hn y), mul_one, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((norm_covariantPath_le _ _ _).trans
          (h6.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)))) (norm_nonneg _)
      rw [abs_mul, mul_comm, abs_mul, abs_of_nonneg h7]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h8 h7).trans_eq ?_)
        (abs_nonneg _)
      rw [mul_left_comm, cutInverse_mul_self h5, mul_one]
    · rw [hηK y hy k, zero_mul, abs_zero, mul_zero]
  have h5 := abs_le.1 (h4 s (left_mem_Icc.2 hst.le))
  have h6 := abs_le.1 (h4 t (right_mem_Icc.2 hst.le))
  rw [h2, h2] at h1
  rw [h3, abs_le]
  constructor <;> linarith

end Form

include hdir hn in
/-- **The flux is steady** if the spinor has no zeros where `η` is not closed, and the field does
not move there. -/
theorem exists_abs_flux_sub_le (D : ℝ) (hK : IsCompact K)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hηK : ∀ y ∉ K, ∀ k, frameCurl he (fun i y => η y i) k y = 0) :
    ∃ C, ∀ (a : ℝ → Y → Fin 3 → ℝ) (α : ℝ → Y → ℍ[ℝ]) (v : Y → Fin 3 → ℝ) (I : Set ℝ),
      IsSmoothFunctionFamily a → IsSmoothFunctionFamily α → I.OrdConnected →
      (∀ t ∈ I, ∀ y ∈ K, α t y ≠ 0 ∧ imQ (v y) * α t y = α t y * imQ (direction he u y) ∧
        gradientNorm he u a α t y ≤ D * ‖α t y‖) → ∀ s ∈ I, ∀ t ∈ I,
        |∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y ∂frameVolume e -
          ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a s) y ∂frameVolume e| ≤ C := by
  refine ⟨4 * |D| * ∫ y, ∑ k, |frameCurl he (fun i y => η y i) k y| ∂frameVolume e,
    fun a α v I ha hα hI h => ?_⟩
  have h1 : ∀ s ∈ I, ∀ t ∈ I, s < t →
      |∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y ∂frameVolume e -
        ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a s) y ∂frameVolume e| ≤
          4 * |D| * ∫ y, ∑ k, |frameCurl he (fun i y => η y i) k y| ∂frameVolume e := by
    intro s hs t ht hst
    have hI' := hI.out hs ht
    obtain ⟨m, hm, h2⟩ := (isCompact_Icc.prod hK).exists_forall_le'
      (f := fun p : ℝ × Y => ‖α p.1 p.2‖) hα.continuous.norm.continuousOn (a := 0)
      fun p hp => norm_pos_iff.2 (h _ (hI' hp.1) _ hp.2).1
    refine abs_flux_sub_le hdir hn hη hηK (v := v) (f := fun t y => m⁻¹ • α t y) ha
      (hα.const_smul m⁻¹) hst fun τ hτ y hy => ?_
    obtain ⟨-, h3, h4⟩ := h τ (hI' hτ) y hy
    have h5 : ‖m⁻¹ • α τ y‖ = m⁻¹ * ‖α τ y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le)]
    refine ⟨?_, by rw [mul_smul_comm, h3, smul_mul_assoc], ?_⟩
    · rw [h5, inv_mul_eq_div, one_le_div hm]
      exact h2 (τ, y) ⟨hτ, hy⟩
    · rw [gradientNorm_const_smul hα, h5, abs_of_pos (inv_pos.2 hm), mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hm.le)
  intro s hs t ht
  rcases lt_trichotomy s t with h2 | rfl | h2
  · exact h1 s hs t ht h2
  · rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun y => Finset.sum_nonneg fun k _ => abs_nonneg _)
  · rw [abs_sub_comm]
    exact h1 t ht s hs h2

end SeibergWitten.MovingPath
