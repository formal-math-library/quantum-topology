/-
The energy of solutions near approximate solutions with a moving perturbation.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms

/-!
# The energy of solutions with a moving perturbation

For a fixed perturbation the energy of a solution on the product with the line is the difference of
the values of the Chern-Simons-Dirac functional at its ends. If the perturbation moves, its work
must be added. Near an approximate solution both are of the order of the perturbation, because the
one-form of the approximate solution is known and the functional depends on gauge transformations
through a constant only.

## Main results

* `SeibergWitten.VortexSurface.eventually_integral_norm_starCurvature_le`: curvatures near the ends.
* `SeibergWitten.VortexSurface.exists_integral_norm_timeDeriv_le`: the bound for the energy.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology ComplexConjugate

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The exponential of a smooth function does not change the functional. -/
private theorem chernSimonsDirac_gaugeField_exp {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : chernSimonsDirac he u
      (gaugeField he u (fun y => exp (θ y * I)) x) = chernSimonsDirac he u x := by
  have hdir := contMDiff_direction he u hu hu0
  set G := ∫ y, ∑ k, frameDeriv e k θ y * starCurvature he u 0 y k ∂frameVolume e
  have h1 (s : ℝ) : chernSimonsDirac he u (orbitPath he u x θ s) =
      chernSimonsDirac he u x - 1 / 2 * (s * G) := by
    rw [← gaugeField_exp hθ, chernSimonsDirac_gaugeField he u hu hu0 (exp_mem_gaugeGroup hθ s) hx,
      ← integral_const_mul s]
    congr 3
    funext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ y := hθ.mdifferentiableAt (by simp)
    rw [frameDeriv_expI (f := fun y => s * θ y)
      ((s • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt.comp y hd) k,
      show frameDeriv e k (fun z => s * θ z) y = s * frameDeriv e k θ y from
        frameDeriv_clm_apply e k (s • ContinuousLinearMap.id ℝ ℝ) hd, mul_smul_comm, mul_left_comm,
      mul_comm (conj _), mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    simp [mul_assoc]
  have h2 := (isGradientOf_chernSimonsDirac he u hu hu0).hasDerivAt_comp he
    (isSmoothMap_gradient hdir fun _ _ _ => ⟨contMDiff_const, contMDiff_const⟩)
    (isSmoothFamily_orbitPath hθ hdir hx) 0
  have h0 : orbitPath he u x θ 0 = x := by simp [orbitPath]
  rw [timeDeriv_orbitPath, h0, fieldInner_gradient_zero_orbitDirection hθ hu hu0 hx] at h2
  simp only [h1] at h2
  have h3 := h2.unique (((((hasDerivAt_id (0 : ℝ)).mul_const G).const_mul (1 / 2)).const_sub
    (chernSimonsDirac he u x)))
  have h4 := h1 1
  rw [← gaugeField_exp hθ] at h4
  simp only [one_mul] at h3 h4
  rw [h4]
  linarith

omit hu hu0 in
/-- An exact two-form against a connection. -/
private theorem fieldInner_eq_integral {l c : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hlc : ∀ q k, frameCurl he (fun i q => l q i) k q = c q k) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : fieldInner e (c, 0) x = 1 / 4 *
      ∫ q, l q ⬝ᵥ (starCurvature he u x.1 q - starCurvature he u 0 q) ∂frameVolume e := by
  have h1 := FrameHodge.integral_sum_mul_frameCurl_comm he hl hx.1
  simp only [hlc] at h1
  rw [fieldInner, ← integral_const_mul]
  have h2 : ∀ q k, starCurvature he u x.1 q k - starCurvature he u 0 q k =
      frameCurl he (fun i y => x.1 y i) k q := fun q k => by
    rw [starCurvature_eq_frameCurl_sub, starCurvature_eq_frameCurl_sub, sub_sub_sub_cancel_right]
    simp [frameCurl, frameDeriv_fun_const]
  simp only [dotProduct, Pi.sub_apply, h2, Pi.zero_apply, inner_zero_left, zero_add]
  rw [integral_const_mul, integral_const_mul, h1]
  simp only [mul_comm]

omit [T2Space Y] hu hu0 in
/-- The length of the curvature is integrable. -/
private theorem integrable_norm_starCurvature
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    Integrable (fun q => ‖starCurvature he u a q‖) (frameVolume e) :=
  integrable_frameVolume he (continuous_pi fun k => continuous_starCurvature hdir ha k).norm

omit [T2Space Y] hu hu0 in
/-- The curvatures of connections that converge are bounded in the mean. -/
theorem eventually_integral_norm_starCurvature_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {l : Filter ℝ}
    {a : ℝ → Y → Fin 3 → ℝ} {b : Y → Fin 3 → ℝ} (ha : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a t))
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (h : TendsSmoothly e l a b) :
    ∀ᶠ t in l, ∫ q, ‖starCurvature he u (a t) q‖ ∂frameVolume e ≤
      ∫ q, ‖starCurvature he u b q‖ ∂frameVolume e + 1 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
      (contMDiff_structureFunction he i j k).continuous).continuousOn
  have hB' (i j k : Fin 3) (q : Y) : |structureFunction he i j k q| ≤ |B| :=
    (norm_le_pi_norm (fun k => structureFunction he i j k q) k).trans
      ((norm_le_pi_norm (fun j k => structureFunction he i j k q) j).trans
        ((norm_le_pi_norm (fun i j k => structureFunction he i j k q) i).trans
          ((hB q (mem_univ q)).trans (le_abs_self B))))
  set v := (frameVolume e).real univ
  set ε := ((2 + 3 * |B|) * (v + 1))⁻¹
  have hv : 0 ≤ v := measureReal_nonneg
  have hε : 0 < ε := by positivity
  have hc {a : Y → Fin 3 → ℝ} := integrable_norm_starCurvature (a := a) hdir
  filter_upwards [h [] ε hε, eventually_all.2 fun i : Fin 3 => h [i] ε hε] with t h0 h1
  have h2 (q : Y) : ‖starCurvature he u (a t) q‖ ≤
      ‖starCurvature he u b q‖ + (2 + 3 * |B|) * ε := by
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_) _)
    have h3 (i : Fin 3) : |a t q i - b q i| ≤ ε :=
      (norm_le_pi_norm (a t q - b q) i).trans (h0 q).le
    have h4 (i j : Fin 3) : |frameDeriv e i (fun y => a t y j) q -
        frameDeriv e i (fun y => b y j) q| ≤ ε := by
      have h5 {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
          frameDeriv e i (fun y => a y j) q = frameDeriv e i a q j :=
        frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
          (ha.mdifferentiableAt (by simp))
      rw [h5 (ha t), h5 hb]
      exact (norm_le_pi_norm (frameDeriv e i (a t) q - frameDeriv e i b q) j).trans (h1 i q).le
    have h6 (i : Fin 3) : |structureFunction he (k + 1) (k + 2) i q * (a t q i - b q i)| ≤
        |B| * ε := by
      rw [abs_mul]
      exact mul_le_mul (hB' _ _ _ q) (h3 i) (abs_nonneg _) (abs_nonneg _)
    rw [Pi.sub_apply, starCurvature_eq_frameCurl_sub, starCurvature_eq_frameCurl_sub,
      sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_le]
    have := abs_le.1 (h4 (k + 1) (k + 2))
    have := abs_le.1 (h4 (k + 2) (k + 1))
    have := abs_le.1 (h6 0)
    have := abs_le.1 (h6 1)
    have := abs_le.1 (h6 2)
    simp only [frameCurl, Fin.sum_univ_three]
    constructor <;> linarith
  refine (integral_mono (hc (ha t)) ((hc hb).add (integrable_const _)) h2).trans ?_
  rw [integral_add' (hc hb) (integrable_const _), integral_const, smul_eq_mul]
  refine add_le_add_right ?_ _
  change v * ((2 + 3 * |B|) * ε) ≤ 1
  have h3 : (2 + 3 * |B|) * ε = (v + 1)⁻¹ := by
    simp only [ε]
    field_simp
  rw [h3, ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

omit [T2Space Y] hu hu0 in
/-- Spinors that converge are nearly orthogonal to their velocities, at times arbitrarily near the
end. -/
private theorem eventually_exists_abs_integral_inner_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : Tendsto (fun t : ℝ => t + 1) l l) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
    (h : TendsSmoothly e l (fun t => (z t).2) ψ) : ∀ᶠ t in l, ∃ s ∈ Ioo t (t + 1),
      |∫ y, ⟪(z s).2 y, (timeDeriv 1 z s).2 y⟫ ∂frameVolume e| ≤ 1 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set N : ℝ → ℝ := fun t => fieldInner e (0, (z t).2) (0, (z t).2)
  have hN (t : ℝ) :
      HasDerivAt N (2 * ∫ y, ⟪(z t).2 y, (timeDeriv 1 z t).2 y⟫ ∂frameVolume e) t := by
    have hw : IsSmoothFamily fun t => ((0, (z t).2) : MonopoleFloer.Field Y) :=
      ⟨contMDiff_const, hz.2⟩
    refine (hasDerivAt_fieldInner_path he hw hw t).congr_deriv ?_
    rw [two_mul]
    simp [fieldInner, timeDeriv, real_inner_comm]
  have h1 : Tendsto N l (𝓝 (fieldInner e (0, ψ) (0, ψ))) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hs (t : ℝ) := isSmoothField_slice hz t
    simp only [N, fieldInner, real_inner_self_eq_norm_sq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C + 1) ^ 2)
      (.of_forall fun t => ?_) ?_ (integrable_const _) (ae_of_all _ fun y => ?_)
    · exact (((hs t).2.continuous.norm.pow 2).add (by fun_prop)).aestronglyMeasurable
    · filter_upwards [h [] 1 one_pos] with t ht
      refine ae_of_all _ fun y => ?_
      have h2 : ‖(z t).2 y‖ ≤ C + 1 := (norm_le_norm_add_norm_sub' _ (ψ y)).trans
        (add_le_add (hC y (mem_univ y)) (ht y).le)
      simpa using pow_le_pow_left₀ (norm_nonneg _) h2 2
    · exact ((tendsto_of_tendsSmoothly h y).norm.pow 2).add tendsto_const_nhds
  have h2 := (h1.comp hl).sub h1
  rw [sub_self] at h2
  filter_upwards [h2.abs.eventually_le_const (u := 2) (by simp)] with t ht
  obtain ⟨s, hs, h3⟩ := exists_hasDerivAt_eq_slope N _ (lt_add_one t)
    (fun s _ => (hN s).continuousAt.continuousWithinAt) fun s _ => hN s
  refine ⟨s, hs, ?_⟩
  rw [add_sub_cancel_left, div_one] at h3
  rw [Function.comp_apply, ← h3, abs_mul, abs_two] at ht
  linarith

omit [T2Space Y] hu hu0 in
/-- The functional of a pair without spinor. -/
private theorem abs_chernSimonsDirac_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {A : ℝ} (hA : ∀ q, ‖a q‖ ≤ A) :
    |chernSimonsDirac he u (a, 0)| ≤ 3 / 8 * A * (∫ q, ‖starCurvature he u a q‖ ∂frameVolume e +
      ∫ q, ‖starCurvature he u 0 q‖ ∂frameVolume e) := by
  have hc {a : Y → Fin 3 → ℝ} := integrable_norm_starCurvature (a := a) hdir
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  rw [chernSimonsDirac_eq he u ⟨ha, contMDiff_const⟩, ← integral_add (hc ha) (hc h0),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hc ha).add (hc h0)).const_mul _) (ae_of_all _ fun q => ?_)
  have h1 (k : Fin 3) : |a q k * (starCurvature he u a q k + starCurvature he u 0 q k)| ≤
      A * (‖starCurvature he u a q‖ + ‖starCurvature he u 0 q‖) := by
    rw [abs_mul]
    exact mul_le_mul ((norm_le_pi_norm (a q) k).trans (hA q)) ((abs_add_le _ _).trans
      (add_le_add (norm_le_pi_norm (starCurvature he u a q) k)
        (norm_le_pi_norm (starCurvature he u 0 q) k))) (abs_nonneg _)
      ((norm_nonneg _).trans (hA q))
  have := abs_le.1 (h1 0)
  have := abs_le.1 (h1 1)
  have := abs_le.1 (h1 2)
  simp only [functionalDensity, Pi.zero_apply, inner_zero_left, mul_zero, zero_add,
    Fin.sum_univ_three, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

omit [T2Space Y] hu hu0 in
/-- The part of the functional that contains the spinor. -/
private theorem chernSimonsDirac_eq_add
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : chernSimonsDirac he u x =
      1 / 2 * ∫ y, ⟪x.2 y, diracOperator he u x.1 x.2 y⟫ ∂frameVolume e +
        chernSimonsDirac he u (x.1, 0) := by
  have h0 : IsSmoothField (x.1, (0 : Y → ℍ[ℝ])) := ⟨hx.1, contMDiff_const⟩
  have h1 := integrable_functionalDensity he u hdir hx
  have h2 := integrable_functionalDensity he u hdir h0
  rw [chernSimonsDirac_eq he u hx, chernSimonsDirac_eq he u h0, ← sub_eq_iff_eq_add,
    ← integral_sub h1 h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [functionalDensity]

omit [T2Space Y] hu hu0 in
/-- Functions with bounded support in time are small in the mean, if they are small in mean square
on intervals. -/
private theorem integral_le_of_windowMean_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℝ → Y → ℝ}
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (hf0 : ∀ t y, 0 ≤ f t y) {n : ℕ}
    (h0 : ∀ t y, (n : ℝ) < |t| → f t y = 0) {B : ℝ} (hB : ∀ s, windowMean e f s ≤ B) (S : ℝ) :
    ∫ t in (-S)..S, ∫ y, f t y ∂frameVolume e ≤
      2 * n * √((frameVolume e).real univ) * B := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  set A : Set (ℝ × Y) := Icc (-(n : ℝ)) n ×ˢ univ
  have hA (p : ℝ × Y) (hp : p ∉ A) : f p.1 p.2 = 0 :=
    h0 p.1 p.2 (not_le.1 fun h => hp ⟨abs_le.1 h, trivial⟩)
  have hc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2 :=
    .intro' (isCompact_Icc.prod isCompact_univ) (isClosed_Icc.prod isClosed_univ) hA
  have hi := hf.integrable_of_hasCompactSupport hc (μ := volume.prod (frameVolume e))
  have hg0 (t : ℝ) : 0 ≤ ∫ y, f t y ∂frameVolume e := integral_nonneg (hf0 t)
  have h1 : ∫ t in (-S)..S, ∫ y, f t y ∂frameVolume e ≤
      ∫ p : ℝ × Y, f p.1 p.2 ∂(volume.prod (frameVolume e)) := by
    rw [integral_prod _ hi]
    rcases le_total 0 S with hS | hS
    · rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hi.integral_prod_left (.of_forall hg0)
    · rw [intervalIntegral.integral_of_ge (by linarith)]
      exact (neg_nonpos.2 (integral_nonneg hg0)).trans (integral_nonneg hg0)
  refine h1.trans ?_
  have h2 : IsFiniteMeasure ((volume.prod (frameVolume e)).restrict A) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  have h3 := integral_mul_le_sqrt_mul_sqrt (μ := (volume.prod (frameVolume e)).restrict A)
    (f := fun _ => 1) (g := fun p => f p.1 p.2) (memLp_const 1)
    ((hf.memLp_of_hasCompactSupport hc).restrict A)
  have h4 := pathMean_le_of_windowMean_le he hf h0 hB
  have h5 : √(∫ p in A, f p.1 p.2 ^ 2 ∂(volume.prod (frameVolume e))) = pathMean e f := by
    rw [pathMean, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp [hA p hp]]
    simp
  have h6 : ((volume : Measure ℝ).prod (frameVolume e)).real A =
      2 * n * (frameVolume e).real univ := by
    rw [measureReal_prod_prod]
    simp [two_mul]
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, h5,
    measureReal_restrict_apply_univ, h6] at h3
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hA] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity)]
  linear_combination √((frameVolume e).real univ) * B * Real.mul_self_sqrt
    (show (0 : ℝ) ≤ 2 * n by positivity)

/-- **The energy identity** for solutions with a moving perturbation. -/
private theorem integral_fieldInner_timeDeriv {w : ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hflow : ∀ t, timeDeriv 1 z t = -gradient he u (fun _ => (w t, 0)) (z t)) (a b : ℝ) :
    ∫ t in a..b, fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) =
      (chernSimonsDirac he u (z a) + fieldInner e (w a, 0) (z a)) -
        (chernSimonsDirac he u (z b) + fieldInner e (w b, 0) (z b)) +
          ∫ t in a..b, fieldInner e (timeDeriv 1 (fun t => (w t, 0)) t) (z t) := by
  have hdir := contMDiff_direction he u hu hu0
  have hW : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field Y) := ⟨hw, contMDiff_const⟩
  have hz' := isSmoothFamily_timeDeriv hz 1
  have h1 (t : ℝ) : HasDerivAt (fun t => chernSimonsDirac he u (z t) + fieldInner e (w t, 0) (z t))
      (fieldInner e (timeDeriv 1 (fun t => (w t, 0)) t) (z t) -
        fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t)) t := by
    refine (((isGradientOf_chernSimonsDirac he u hu hu0).hasDerivAt_comp he
      (isSmoothMap_gradient hdir fun _ _ _ => ⟨contMDiff_const, contMDiff_const⟩) hz t).add
        (hasDerivAt_fieldInner_path he hW hz t)).congr_deriv ?_
    have h2 := fieldInner_add_left he (isSmoothField_gradient he hdir (isSmoothField_slice hz t))
      (isSmoothField_slice hW t) (isSmoothField_slice hz' t)
    rw [← gradient_eq_add he u fun _ => (w t, 0)] at h2
    have h3 : gradient he u (fun _ => (w t, 0)) (z t) = -timeDeriv 1 z t := by
      rw [hflow, neg_neg]
    rw [h3] at h2
    have h4 : fieldInner e (-timeDeriv 1 z t) (timeDeriv 1 z t) =
        -fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) := by
      rw [fieldInner, fieldInner, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp
      ring
    linarith
  have h2 := (contDiff_fieldInner he (isSmoothFamily_timeDeriv hW 1) hz).continuous
  have h3 := (contDiff_fieldInner he hz' hz').continuous
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => h1 t)
    ((h2.sub h3).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (h2.intervalIntegrable a b) (h3.intervalIntegrable a b)] at h4
  linarith

/-- The curvature and the functional of solutions near approximate solutions, through the form
before the gauge transformation. -/
private theorem IsNearbyLine.exists_chernSimonsDirac_eq {v m w : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
    (h : IsNearbyLine he u v m τ ρ χ w A φ V z)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
    ∃ a : ℝ → Y → Fin 3 → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => a p.1 p.2) ∧
      (∀ t y, ‖a t y‖ ≤ ‖A t y‖ + 2 * ‖V t y‖) ∧
      (∀ t, starCurvature he u (z t).1 = starCurvature he u (a t)) ∧
      ∃ κ, ∀ t, chernSimonsDirac he u ((z t).1, 0) = chernSimonsDirac he u (a t, 0) + κ := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
      direction_sq_add_sq_add_sq he u (hu0 y)
  obtain ⟨θ, g, hg, hθ, -, hz⟩ := h.exists_gauge
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × Y => imPart (A p.1 p.2 - 2 * star (V p.1 p.2).fst) :=
    imVecCLM.contMDiff.comp (contMDiff_sub_two_mul_star_fst hA h.contMDiff)
  have hx (t : ℝ) : IsSmoothField (fun y => imPart (A t y - 2 * star (V t y).fst),
      fun y => φ t y + (V t y).snd) :=
    isSmoothField_slice (z := fun t => (fun y => imPart (A t y - 2 * star (V t y).fst),
      fun y => φ t y + (V t y).snd)) ⟨ha, contMDiff_add_snd hφ h.contMDiff⟩ t
  have hθ1 (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) :=
    hθ.comp (contMDiff_const.prodMk contMDiff_id)
  have hθ2 (t : ℝ) : (fun y => exp (θ t y * I)) ∈ gaugeGroup Y := by
    simpa using exp_mem_gaugeGroup (hθ1 t) 1
  refine ⟨fun t y => imPart (A t y - 2 * star (V t y).fst), ha, fun t y => ?_, fun t => ?_,
    -(1 / 2 * ∫ y, ∑ k, (conj (g y) * frameDeriv e k g y).im * starCurvature he u 0 y k
      ∂frameVolume e), fun t => ?_⟩
  · refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => (abs_imPart_le _ k).1).trans
      ((norm_sub_le _ _).trans (add_le_add_right ?_ _))
    rw [two_mul, two_mul]
    refine norm_add_le_of_le ?_ ?_ <;>
    · rw [norm_star]
      exact WithLp.norm_fst_le ℍ[ℝ] (V t y)
  · rw [hz, starCurvature_gaugeField hdir hn hg (isSmoothField_gaugeField hdir (hθ2 t) (hx t)),
      starCurvature_gaugeField hdir hn (hθ2 t) (hx t)]
  · have h1 : (((z t).1, 0) : MonopoleFloer.Field Y) = MonopoleFloer.gaugeField he u g
        (MonopoleFloer.gaugeField he u (fun y => exp (θ t y * I))
          (fun y => imPart (A t y - 2 * star (V t y).fst), 0)) := by
      rw [hz]
      exact Prod.ext rfl (funext fun y => by simp [MonopoleFloer.gaugeField, spinorSMul])
    have h2 : IsSmoothField (fun y => imPart (A t y - 2 * star (V t y).fst), (0 : Y → ℍ[ℝ])) :=
      ⟨(hx t).1, contMDiff_const⟩
    rw [h1, chernSimonsDirac_gaugeField he u hu hu0 hg (isSmoothField_gaugeField hdir (hθ2 t) h2),
      chernSimonsDirac_gaugeField_exp hu hu0 (hθ1 t) h2, sub_eq_add_neg]

omit hu hu0 in
/-- The perturbed functional at a pair with bounded curvature. -/
private theorem abs_value_sub_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {w l a : Y → Fin 3 → ℝ}
    {κ M r R : ℝ} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hlw : ∀ q k, frameCurl he (fun i q => l q i) k q = w q k) (hr0 : 0 ≤ r) (hlr : ∀ q, ‖l q‖ ≤ r)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hR0 : 0 ≤ R) (haR : ∀ q, ‖a q‖ ≤ R)
    (hF : starCurvature he u x.1 = starCurvature he u a)
    (hκ : chernSimonsDirac he u (x.1, 0) = chernSimonsDirac he u (a, 0) + κ)
    (hD : |∫ y, ⟪x.2 y, diracOperator he u x.1 x.2 y⟫ ∂frameVolume e| ≤ 1)
    (hM : ∫ q, ‖starCurvature he u x.1 q‖ ∂frameVolume e +
      ∫ q, ‖starCurvature he u 0 q‖ ∂frameVolume e ≤ M) :
    |chernSimonsDirac he u x + fieldInner e (w, 0) x - κ| ≤
      1 / 2 + 3 / 8 * R * M + 3 / 4 * r * M := by
  have hc {a : Y → Fin 3 → ℝ} := integrable_norm_starCurvature (a := a) hdir
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  have h1 := abs_chernSimonsDirac_le hdir ha haR
  rw [← hF] at h1
  have h2 : |fieldInner e (w, 0) x| ≤ 3 / 4 * r * M := by
    rw [fieldInner_eq_integral (u := u) hl hlw hx, abs_mul, abs_of_pos (by norm_num)]
    have h3 : |∫ q, l q ⬝ᵥ (starCurvature he u x.1 q - starCurvature he u 0 q) ∂frameVolume e| ≤
        ∫ q, 3 * r * (‖starCurvature he u x.1 q‖ + ‖starCurvature he u 0 q‖) ∂frameVolume e := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (((hc hx.1).add (hc h0)).const_mul _)
        (ae_of_all _ fun q => ?_)
      have h1 (k : Fin 3) : |l q k * (starCurvature he u x.1 q k - starCurvature he u 0 q k)| ≤
          r * (‖starCurvature he u x.1 q‖ + ‖starCurvature he u 0 q‖) := by
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm (l q) k).trans (hlr q)) ((abs_sub _ _).trans
          (add_le_add (norm_le_pi_norm (starCurvature he u x.1 q) k)
            (norm_le_pi_norm (starCurvature he u 0 q) k))) (abs_nonneg _) hr0
      have := abs_le.1 (h1 0)
      have := abs_le.1 (h1 1)
      have := abs_le.1 (h1 2)
      simp only [dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, abs_le, Pi.sub_apply]
      constructor <;> linarith
    rw [integral_const_mul, integral_add (hc hx.1) (hc h0)] at h3
    linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ 3 * r by positivity)]
  rw [chernSimonsDirac_eq_add hdir hx, hκ]
  have h4 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 3 / 8 * R by positivity)
  have := abs_le.1 h1
  have := abs_le.1 h2
  have := abs_le.1 hD
  rw [abs_le]
  constructor <;> linarith

/-- **The energy of solutions near an approximate solution** is of the order of their perturbation
`w`, if the curvatures of the ends are bounded in the mean. The one-forms `l` have the exterior
derivative `w`. -/
theorem exists_integral_norm_timeDeriv_le (K : ℝ) {τ τ' : ℝ}
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') (hττ' : τ + τ' ≤ 1) :
    ∃ C : ℝ, ∀ (ρ : ℝ) (v m w l : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (V : ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ])
      (x y : MonopoleFloer.Field Y) (z : ℝ → MonopoleFloer.Field Y), 1 ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ → IsNearbyLine he u v m τ' ρ χ w A φ V z →
      HasMonopoleEnds he u w x y → IsMovingLine he u w x y z →
      (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (l t) ∧ ∀ q, ‖l t q‖ ≤ K * ρ ^ 2 ∧
        ∀ k, frameCurl he (fun i q => l t q i) k q = w t q k) →
      (∀ p ∈ ({x, y} : Set (MonopoleFloer.Field Y)),
        ∫ q, ‖starCurvature he u p.1 q‖ ∂frameVolume e ≤ K) →
      (∀ S, ∫ t in (-S)..S, ∫ q, ‖deriv (fun s => w s q) t‖ * ‖A t q‖ ∂frameVolume e ≤
        K * ρ ^ 2) → ∀ S, ∫ t in (-S)..S,
          ∫ q, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) q‖ ^ 2 ∂frameVolume e ≤
            C * ρ ^ 2 := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
      direction_sq_add_sq_add_sq he u (hu0 y)
  have := isFiniteMeasure_frameVolume he
  set ν := (frameVolume e).real univ
  set M := |K| + 1 + ∫ q, ‖starCurvature he u 0 q‖ ∂frameVolume e
  have hM : 0 ≤ M := by positivity
  refine ⟨2 * (1 / 2 + 3 / 8 * 3 * M + 3 / 4 * |K| * M) + 3 / 4 * (|K| + 2 * (4 * √ν * |K|)),
    fun ρ v m w l χ k W V A φ x y z hρ hs hV hxy hz hl hK hA S => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have hpow {s : ℝ} (hs : s ≤ 2) : ρ ^ s ≤ ρ ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hρ hs
  obtain ⟨a, ha, haA, haF, κ, hκ⟩ := hV.exists_chernSimonsDirac_eq hu hu0 hs.contMDiff_form
    hs.contMDiff_spinor
  have hzs := isSmoothField_slice hz.smooth
  have has (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a t) :=
    ha.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨hw, -, w₀, w₁, -, -, hends⟩ := hxy
  have hx : IsSmoothField x := (hends (w₀, x) (by simp)).2.1.smooth
  have hy : IsSmoothField y := (hends (w₁, y) (by simp)).2.1.smooth
  set f : ℝ → ℝ := fun t => chernSimonsDirac he u (z t) + fieldInner e (w t, 0) (z t)
  set D := 1 / 2 + 3 / 8 * 3 * M + 3 / 4 * |K| * M
  -- the value of the functional near the ends
  have hend {l' : Filter ℝ} [l'.IsCountablyGenerated] [TendstoIxxClass Icc l' l']
      (hl' : Tendsto (fun t : ℝ => t + 1) l' l') {p : MonopoleFloer.Field Y} (hp : IsSmoothField p)
      (hpK : ∫ q, ‖starCurvature he u p.1 q‖ ∂frameVolume e ≤ K) (hzp : TendsToField e l' z p) :
      ∀ᶠ t in l', ∃ s ∈ Ioo t (t + 1), |f s - κ| ≤ D * ρ ^ 2 := by
    filter_upwards [eventually_exists_abs_integral_inner_le he hl' hz.smooth hp.2 hzp.2,
      (tendsto_id.Icc hl').eventually (eventually_smallSets_forall.2
        (eventually_integral_norm_starCurvature_le hdir (fun t => (hzs t).1) hp.1 hzp.1))]
      with t ⟨s, hs', h1⟩ h2
    refine ⟨s, hs', (abs_value_sub_le (M := M) (r := |K| * ρ ^ 2) (R := 3 * ρ ^ 2) hdir (hzs s)
      (hl s).1 (fun q => ((hl s).2 q).2) (by positivity) (fun q => ((hl s).2 q).1.trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))) (has s) (by positivity)
      (fun q => ?_) (haF s) (hκ s) ?_ ?_).trans ?_⟩
    · have h3 := (hs.norm_le s q).1.trans (hpow (by linarith))
      have h4 := (hV.norm_le s q).trans (hpow (by linarith))
      linarith [haA s q]
    · simpa [hz.flow s, MonopoleFloer.gradient, inner_neg_right, integral_neg] using h1
    · exact add_le_add_left ((h2 s (Ioo_subset_Icc_self hs')).trans
        (add_le_add_left (hpK.trans (le_abs_self K)) 1)) _
    · linarith [show D * ρ ^ 2 = 1 / 2 * ρ ^ 2 + 3 / 8 * (3 * ρ ^ 2) * M +
        3 / 4 * (|K| * ρ ^ 2) * M by simp only [D]; ring]
  -- the energy
  have hE (t : ℝ) : ∫ q, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) q‖ ^ 2
      ∂frameVolume e = fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) :=
    integral_congr_ae (ae_of_all _ fun q => by
      beta_reduce
      rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
      simp)
  have hE0 (t : ℝ) : 0 ≤ fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) := by
    rw [← hE]
    positivity
  simp only [hE]
  have hz' := isSmoothFamily_timeDeriv hz.smooth 1
  have hEc := (contDiff_fieldInner he hz' hz').continuous
  rcases lt_or_ge S 0 with hS | hS
  · rw [intervalIntegral.integral_of_ge (by linarith)]
    exact (neg_nonpos.2 (integral_nonneg hE0)).trans (by positivity)
  obtain ⟨g, hg, hgy⟩ := hz.exists_tendsto_atTop
  obtain ⟨t₁, ⟨s₁, hs₁, h₁⟩, ht₁⟩ := ((hend (tendsto_atBot_add_const_right _ 1 tendsto_id) hx
    (hK x (by simp)) hz.tendsto_atBot).and (eventually_le_atBot (-S - 1))).exists
  obtain ⟨t₂, ⟨s₂, hs₂, h₂⟩, ht₂⟩ := ((hend (tendsto_atTop_add_const_right _ 1 tendsto_id)
    (isSmoothField_gaugeField hdir hg hy) (by
      rw [starCurvature_gaugeField hdir hn hg hy]
      exact hK y (by simp)) hgy).and (eventually_ge_atTop S)).exists
  refine (intervalIntegral.integral_mono_interval (c := s₁) (d := s₂) (by linarith [hs₁.2])
    (by linarith) (by linarith [hs₂.1]) (ae_of_all _ hE0) (hEc.intervalIntegrable _ _)).trans ?_
  rw [integral_fieldInner_timeDeriv hu hu0 hw hz.smooth hz.flow]
  -- the work of the perturbation
  have hW : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field Y) := ⟨hw, contMDiff_const⟩
  have hdw : Continuous fun p : ℝ × Y => ‖deriv (fun s => w s p.2) p.1‖ := by
    simpa [timeDeriv_one] using (isSmoothFamily_timeDeriv hW 1).1.continuous.norm
  have hcont {F : ℝ → Y → ℝ} (hF : Continuous fun p : ℝ × Y => F p.1 p.2) :
      Continuous fun t => ∫ q, F t q ∂frameVolume e := by
    simpa using continuous_parametric_integral_of_continuous (μ := frameVolume e) hF isCompact_univ
  have hc₁ := hdw.mul hs.contMDiff_form.continuous.norm
  have hc₂ := hdw.mul hV.contMDiff.continuous.norm
  set g₁ : ℝ → ℝ := fun t => ∫ q, ‖deriv (fun s => w s q) t‖ * ‖A t q‖ ∂frameVolume e
  set g₂ : ℝ → ℝ := fun t => ∫ q, ‖deriv (fun s => w s q) t‖ * ‖V t q‖ ∂frameVolume e
  have hg₁ : Continuous g₁ := hcont hc₁
  have hg₂ : Continuous g₂ := hcont hc₂
  have hP (t : ℝ) : fieldInner e (timeDeriv 1 (fun t => (w t, 0)) t) (z t) ≤
      3 / 4 * (g₁ t + 2 * g₂ t) := by
    have has' : IsSmoothField (a t, (0 : Y → ℍ[ℝ])) := ⟨has t, contMDiff_const⟩
    have h4 (s : ℝ) : fieldInner e (w s, 0) (z t) = fieldInner e (w s, 0) (a t, 0) := by
      have h5 (q : Y) := ((hl s).2 q).2
      rw [fieldInner_eq_integral (u := u) (hl s).1 h5 (hzs t),
        fieldInner_eq_integral (u := u) (hl s).1 h5 has', haF]
    have h5 := hasDerivAt_fieldInner_left he hW (hzs t) t
    simp only [h4] at h5
    rw [h5.unique (hasDerivAt_fieldInner_left he hW has' t), fieldInner]
    have hq : Continuous fun q : Y => (t, q) := by fun_prop
    have hi₁ := integrable_frameVolume he (hc₁.comp hq)
    have hi₂ := integrable_frameVolume he (hc₂.comp hq)
    have h6 : 3 / 4 * (g₁ t + 2 * g₂ t) = ∫ q, 3 / 4 * (‖deriv (fun s => w s q) t‖ * ‖A t q‖ +
        2 * (‖deriv (fun s => w s q) t‖ * ‖V t q‖)) ∂frameVolume e := by
      rw [integral_const_mul]
      congr 1
      refine Eq.symm ((integral_add hi₁ (hi₂.const_mul 2)).trans ?_)
      rw [integral_const_mul]
      rfl
    rw [h6]
    refine integral_mono (integrable_frameVolume he (continuous_fieldInner
      (isSmoothField_slice (isSmoothFamily_timeDeriv hW 1) t) has'))
      ((hi₁.add (hi₂.const_mul 2)).const_mul _) fun q => ?_
    have h7 (k : Fin 3) : deriv (fun s => w s q) t k * a t q k ≤
        ‖deriv (fun s => w s q) t‖ * (‖A t q‖ + 2 * ‖V t q‖) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul (norm_le_pi_norm (deriv (fun s => w s q) t) k)
          ((norm_le_pi_norm (a t q) k).trans (haA t q)) (abs_nonneg _) (norm_nonneg _)))
    simp only [timeDeriv_one, Pi.zero_apply, inner_zero_right, zero_add, Fin.sum_univ_three]
    linarith [h7 0, h7 1, h7 2]
  have hV₂ (S : ℝ) : ∫ t in (-S)..S, g₂ t ≤ 4 * √ν * |K| * ρ ^ 2 := by
    have h4 (t : ℝ) (y : Y) (ht : (⌈ρ ^ τ⌉₊ : ℝ) < |t|) :
        ‖deriv (fun s => w s y) t‖ * ‖V t y‖ = 0 := by
      have h5 : ρ ^ τ < |t| := (Nat.le_ceil _).trans_lt ht
      obtain ⟨s, hs1, hst⟩ : ∃ s ∈ ({-1, 1} : Set ℝ), |t| = s * t := by
        rcases abs_cases t with h | h
        · exact ⟨1, by simp, by rw [h.1, one_mul]⟩
        · exact ⟨-1, by simp, by rw [h.1, neg_one_mul]⟩
      have hss : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      rw [hst] at h5
      have h6 : (fun r => w r y) =ᶠ[𝓝 t] fun _ => w (s * ρ ^ τ) y := by
        filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
          (lt_mem_nhds h5)] with r hr
        have h7 := congrFun (hs.eq_end s hs1 (s * r) hr.le).1 y
        rwa [← mul_assoc, hss, one_mul] at h7
      rw [h6.deriv_eq, deriv_const, norm_zero, zero_mul]
    have h5 (t : ℝ) (y : Y) : ‖deriv (fun s => w s y) t‖ ≤ |K| * ρ ^ 2 := by
      have h6 : ‖deriv (fun s => w s y) t‖ ≤ K * ρ ^ 2 := by
        simpa [pathDeriv, unit] using hs.norm_pathDeriv_le t y 0
      exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    refine (integral_le_of_windowMean_le he hc₂ (fun t y => by positivity) h4
      (B := |K| * ρ ^ 2 * ρ ^ (τ' - 1)) (fun s => ?_) S).trans ?_
    · refine (windowMean_le_add he hV.contMDiff.continuous hV.contMDiff.continuous hc₂
        (b := |K| * ρ ^ 2) (c := 0) (by positivity) le_rfl (fun t y => ?_) s).trans ?_
      · rw [norm_mul, norm_norm, norm_norm, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (h5 t y) (norm_nonneg _)
      · rw [zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (hV.windowMean_le s) (by positivity)
    · have h6 : (⌈ρ ^ τ⌉₊ : ℝ) ≤ 2 * ρ ^ τ := by
        linarith [Nat.ceil_lt_add_one (show 0 ≤ ρ ^ τ by positivity), Real.one_le_rpow hρ hτ]
      have h7 : ρ ^ τ * ρ ^ (τ' - 1) ≤ 1 := by
        rw [← Real.rpow_add hρ0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith)
      calc 2 * ⌈ρ ^ τ⌉₊ * √ν * (|K| * ρ ^ 2 * ρ ^ (τ' - 1))
          ≤ 2 * (2 * ρ ^ τ) * √ν * (|K| * ρ ^ 2 * ρ ^ (τ' - 1)) := by gcongr
        _ = 4 * √ν * |K| * ρ ^ 2 * (ρ ^ τ * ρ ^ (τ' - 1)) := by ring
        _ ≤ 4 * √ν * |K| * ρ ^ 2 := mul_le_of_le_one_right (by positivity) h7
  have h3 : ∫ t in s₁..s₂, fieldInner e (timeDeriv 1 (fun t => (w t, 0)) t) (z t) ≤
      3 / 4 * (|K| + 2 * (4 * √ν * |K|)) * ρ ^ 2 := by
    have h4 : Continuous fun t => 3 / 4 * (g₁ t + 2 * g₂ t) :=
      continuous_const.mul (hg₁.add (continuous_const.mul hg₂))
    have h5 := (contDiff_fieldInner he (isSmoothFamily_timeDeriv hW 1) hz.smooth).continuous
    refine (intervalIntegral.integral_mono_on (by linarith [hs₁.2, hs₂.1])
      (h5.intervalIntegrable _ _) (h4.intervalIntegrable _ _) fun t _ => hP t).trans ?_
    refine (intervalIntegral.integral_mono_interval (c := -max |s₁| |s₂|) (d := max |s₁| |s₂|)
      (by linarith [neg_abs_le s₁, le_max_left |s₁| |s₂|]) (by linarith [hs₁.2, hs₂.1])
      ((le_abs_self s₂).trans (le_max_right _ _)) (ae_of_all _ fun t => ?_)
      (h4.intervalIntegrable _ _)).trans ?_
    · exact mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun q => by positivity)
        (mul_nonneg zero_le_two (integral_nonneg fun q => by positivity)))
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hg₁.intervalIntegrable _ _) ((hg₂.const_mul 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      linarith [hA (max |s₁| |s₂|), hV₂ (max |s₁| |s₂|),
        mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg ρ)]
  have := abs_le.1 h₁
  have := abs_le.1 h₂
  linarith

end SeibergWitten.VortexSurface
