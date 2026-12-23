/-
The energy of solutions of the Seiberg-Witten equations for a large moving field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelUnit
import Canon.Lemmas.SeibergWitten.Compactness.APriori
import Canon.Lemmas.SeibergWitten.Cylinder.SmoothDensity
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent

/-!
# The energy of solutions for a large moving field

On a closed three-manifold let `z` solve the Seiberg-Witten equations with the perturbation `r F`
over a unit interval of time. The integrated Weitzenböck formula at each time compares the energy
with that of the velocity. The mixed term is the flux of the curvature through `F`.

## Main results

* `SeibergWitten.MovingPath.exists_integral_energyDensity_slice_le`: the energy at one time.
* `SeibergWitten.MovingPath.exists_integral_energyDensity_le`: if the energy of the velocity is at
  most a multiple of `r`, and the flux is bounded from below, then the energy is at most a multiple
  of `r`.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- A bound of the square of the length `p` of a spinor with the vector `σ`, by the distance of `σ`
from `w`. -/
private theorem mul_sq_le {σ w : Fin 3 → ℝ} {p L M : ℝ} (hL : 0 ≤ L)
    (hσ : ∑ k, σ k ^ 2 = p ^ 4) (hw : ∑ k, w k ^ 2 ≤ M ^ 2) (hM : 0 ≤ M) :
    L * p ^ 2 ≤ 1 / 8 * ∑ k, (σ k - w k) ^ 2 + 8 * L ^ 2 + 2 * L * M := by
  have h0 : 0 ≤ ∑ k, (σ k - w k) ^ 2 := by positivity
  rcases le_total (p ^ 2) (2 * M) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hL, sq_nonneg L]
  · have h1 : ∑ k, σ k ^ 2 ≤ 2 * ∑ k, (σ k - w k) ^ 2 + 2 * ∑ k, w k ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (σ k - 2 * w k)]
    have h2 : 4 * M ^ 2 ≤ p ^ 4 := by nlinarith
    nlinarith [sq_nonneg (p ^ 2 - 16 * L), mul_nonneg hL hM]

/-- The squares in the Weitzenböck formula, where `R` is the remainder and `B - σ + w` is the
gradient. -/
private theorem add_sum_sq_le {B σ w V : Fin 3 → ℝ} {p K d M R W : ℝ} (hK : 0 ≤ K)
    (hσ : ∑ k, σ k ^ 2 = p ^ 4) (hw : ∑ k, w k ^ 2 ≤ M ^ 2) (hM : 0 ≤ M)
    (hR : -R ≤ 3 * K * p * (p + ∑ i, V i))
    (hW : W = d - ∑ i, V i ^ 2 + 1 / 2 * ∑ k, B k * -σ k - R) :
    4 * ∑ i, V i ^ 2 + ∑ k, (B k ^ 2 + (σ k - w k) ^ 2) ≤ 8 * d + 2 * ∑ k, (B k - σ k + w k) ^ 2 -
      4 * ∑ k, w k * B k + (64 * (3 * K + 14 * K ^ 2) ^ 2 + 16 * (3 * K + 14 * K ^ 2) * M) -
        8 * W := by
  have h1 := mul_sq_le (L := 3 * K + 14 * K ^ 2) (by positivity) hσ hw hM
  have h2 (i : Fin 3) : 3 * K * p * V i ≤ 1 / 2 * V i ^ 2 + 9 / 2 * K ^ 2 * p ^ 2 := by
    nlinarith [sq_nonneg (V i - 3 * K * p)]
  have h3 : 27 / 2 * K ^ 2 * p ^ 2 ≤ 14 * K ^ 2 * p ^ 2 := by nlinarith [sq_nonneg (K * p)]
  simp only [Fin.sum_univ_three] at *
  nlinarith [h2 0, h2 1, h2 2, sq_nonneg (B 0), sq_nonneg (B 1), sq_nonneg (B 2)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The function in the integrated Weitzenböck formula of a pair. -/
private def density (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (x : MonopoleFloer.Field Y) (y : Y) : ℝ :=
  weitzenbockDensity he u y ((x.2 y, x.1 y), fun i => frameDeriv e i (fun y => (x.2 y, x.1 y)) y)

/-- The energy of a solution at a point, by its velocity, the flux and the function in the
integrated Weitzenböck formula. -/
private theorem energyDensity_le (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ k y, ‖spinorRemainder he u k y‖ ≤ K) {F : ℝ → Y → Fin 3 → ℝ} {r D t : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {y : Y} (hr : 0 ≤ r) (hD : ‖F t y‖ ≤ D)
    (hz : IsSmoothFamily z) (h : timeDeriv 1 z t = -gradient he u (fun _ => (r • F t, 0)) (z t)) :
    energyDensity he u (fun t => r • F t) z t y ≤
      9 * (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 + ‖deriv (fun s => (z s).2 y) t‖ ^ 2) -
        4 * r * (F t y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y) +
        (64 * (3 * K + 14 * K ^ 2) ^ 2 + 32 * (3 * K + 14 * K ^ 2) * D * r) -
          8 * density he u (z t) y := by
  have hs := isSmoothField_slice hz t
  have hd := contDiff_of_isSmoothFamily hz y
  rw [timeDeriv_one] at h
  set B := MonopoleFloer.starCurvature he u (z t).1 y with hB
  set σ := spinorVector (direction he u y) ((z t).2 y) with hσ
  set V := fun i : Fin 3 => spinorDeriv he u y ((z t).1 y) ((z t).2 y)
    (fun j => frameDeriv e j (z t).2 y) i with hV
  have h1 (k : Fin 3) : deriv (fun s => (z s).1 y k) t = -(B k - σ k + r * F t y k) := by
    have h1 : deriv (fun s => (z s).1 y) t k = deriv (fun s => (z s).1 y k) t :=
      (hasDerivAt_pi.1 ((hd.1.differentiable (by simp)) t).hasDerivAt k).deriv.symm
    refine h1.symm.trans ((congrFun (congrFun (congrArg Prod.fst h) y) k).trans ?_)
    change -(MonopoleFloer.starCurvature he u (z t).1 y k - 2 * (quadratic (direction he u y)
      ((z t).2 y) (Pi.single k 1)).im + r * F t y k) = _
    rw [two_mul_quadratic_im]
  have h2 : deriv (fun s => (z s).2 y) t = dirac he u y ((z t).1 y) ((z t).2 y)
      fun i => frameDeriv e i (z t).2 y := by
    have h2 : deriv (fun s => (z s).2 y) t = -(diracOperator he u (z t).1 (z t).2 y + 0) :=
      congrFun (congrArg Prod.snd h) y
    rw [h2, add_zero, diracOperator, neg_neg]
  have h3 (i : Fin 3) : frameDeriv e i (fun y => ((z t).2 y, (z t).1 y)) y =
      (frameDeriv e i (z t).2 y, frameDeriv e i (z t).1 y) :=
    frameDeriv_pair (hs.2.mdifferentiableAt (by simp)) (hs.1.mdifferentiableAt (by simp)) i
  have h4 (k : Fin 3) : cliffordCLM k ((z t).2 y) ((z t).2 y * imQ (direction he u y)) = -σ k := by
    have h := im_quadratic_eq_cliffordCLM (direction he u y) ((z t).2 y) k
    rw [hσ, ← two_mul_quadratic_im, h]
    ring
  have h5 : (fun i => frameDeriv e i (z t).1 y) =
      fun i j => frameDeriv e i (fun y => (z t).1 y j) y := funext fun i => funext fun j =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
      (hs.1.mdifferentiableAt (by simp))).symm
  have h6 : density he u (z t) y = ‖deriv (fun s => (z s).2 y) t‖ ^ 2 - ∑ i, ‖V i‖ ^ 2 +
      1 / 2 * ∑ k, B k * -σ k - ∑ k, ⟪(z t).2 y, spinorRemainder he u k y ((z t).2 y, V)⟫ := by
    rw [density, weitzenbockDensity]
    simp only [h3, h4, h5, h2]
    rfl
  have h7 : -∑ k, ⟪(z t).2 y, spinorRemainder he u k y ((z t).2 y, V)⟫ ≤
      3 * K * ‖(z t).2 y‖ * (‖(z t).2 y‖ + ∑ i, ‖V i‖) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_card_nsmul Finset.univ _
      (K * ‖(z t).2 y‖ * (‖(z t).2 y‖ + ∑ i, ‖V i‖)) fun k _ => ?_).trans_eq ?_
    · refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [mul_comm K, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((spinorRemainder he u k y).le_opNorm _).trans
        (mul_le_mul (hK k y) ?_ (norm_nonneg _) hK0)) (norm_nonneg _)
      refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        norm_nonneg _), (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      exact (Finset.single_le_sum (fun i _ => norm_nonneg (V i)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    · simp
      ring
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have h8 : ∑ k, σ k ^ 2 = ‖(z t).2 y‖ ^ 4 := by
    rw [← sum_cliffordCLM_sq (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y) ((z t).2 y)]
    exact Finset.sum_congr rfl fun k _ => by rw [h4, neg_sq]
  have h9 : ∑ k, (r * F t y k) ^ 2 ≤ (2 * D * r) ^ 2 := by
    have h (k : Fin 3) : (r * F t y k) ^ 2 ≤ (D * r) ^ 2 := by
      rw [mul_comm D]
      exact sq_le_sq' (by nlinarith [neg_le_of_abs_le ((norm_le_pi_norm (F t y) k).trans hD)])
        (mul_le_mul_of_nonneg_left (le_of_abs_le ((norm_le_pi_norm (F t y) k).trans hD)) hr)
    rw [Fin.sum_univ_three]
    nlinarith [h 0, h 1, h 2, sq_nonneg (D * r)]
  have h10 := add_sum_sq_le hK0 h8 h9 (by positivity) h7 h6
  have h11 : energyDensity he u (fun t => r • F t) z t y = ‖deriv (fun s => (z s).2 y) t‖ ^ 2 +
      ∑ i, ‖V i‖ ^ 2 + ∑ k, (B k - σ k + r * F t y k) ^ 2 +
        ∑ k, (B k ^ 2 + (σ k - r * F t y k) ^ 2) := by
    rw [energyDensity, gradientNorm_sq, Fintype.sum_option, covariantPath_none]
    simp only [covariantPath_some, h1, neg_sq, Finset.sum_add_distrib]
    simp only [hV, hσ, hB, Pi.smul_apply, smul_eq_mul]
    ring
  have h12 : ∑ k, r * F t y k * B k = r * (F t y ⬝ᵥ B) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  have h13 : ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 = ∑ k, (B k - σ k + r * F t y k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [h1, neg_sq]
  rw [h12] at h10
  rw [h11, h13]
  have h14 : 0 ≤ ∑ k, (B k - σ k + r * F t y k) ^ 2 := by positivity
  have h15 : 0 ≤ ∑ i, ‖V i‖ ^ 2 := by positivity
  linarith

/-- The density of the energy is continuous. -/
theorem continuous_energyDensity (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) : Continuous fun p : ℝ × Y => energyDensity he u w z p.1 p.2 := by
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hk (k : Fin 3) : IsSmoothFunctionFamily fun t y => (z t).1 y k :=
    ha.clm_comp (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) k)
  have hn : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    continuous_imQ.comp (hdir.continuous.comp continuous_snd)
  refine (isSmoothFunctionFamily_gradientNorm_sq hdir ha hφ).continuous.add
    (continuous_finsetSum _ fun k _ => ((((hk k).pathDeriv he none).continuous.pow 2).add
      ((isSmoothFunctionFamily_starCurvature hdir ha k).continuous.pow 2)).add (.pow (.sub ?_
        ((continuous_apply k).comp hw.continuous)) 2))
  exact (continuous_const.mul hφ.continuous).inner (hφ.continuous.mul hn)

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **The energy at one time** is at most that of the velocity and a multiple of `r`, up to the flux
of the curvature through `F`. -/
theorem exists_integral_energyDensity_slice_le (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ F r z S t, 1 ≤ r →
    IsSmoothFunctionFamily F → (∀ y, ‖F t y‖ ≤ D) →
    IsFlowOn he u (fun t _ => (r • F t, 0)) S z → t ∈ S →
    ∫ y, energyDensity he u (fun t => r • F t) z t y ∂frameVolume e ≤ C * r +
      9 * ∫ y, (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 + ‖deriv (fun s => (z s).2 y) t‖ ^ 2)
        ∂frameVolume e -
      4 * r * ∫ y, F t y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder (he := he) hdir
  set L := 3 * K + 14 * K ^ 2 with hL
  refine ⟨(64 * L ^ 2 + 32 * L * |D|) * (frameVolume e).real univ, by positivity,
    fun F r z S t hr hF hD hz ht => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.1.2
  have hk (k : Fin 3) : IsSmoothFunctionFamily fun t y => (z t).1 y k :=
    ha.clm_comp (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) k)
  have h1 : Continuous fun y : Y => (t, y) := by fun_prop
  have hi {k : Y → ℝ} (hk : Continuous k) : Integrable k (frameVolume e) :=
    integrable_frameVolume he hk
  have hi₁ := hi ((continuous_energyDensity hdir (hF.const_smul r) hz.1).comp h1)
  have hi₂ : Integrable (fun y => ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 +
      ‖deriv (fun s => (z s).2 y) t‖ ^ 2) (frameVolume e) :=
    hi (((continuous_finsetSum _ fun k _ => ((hk k).pathDeriv he none).continuous.pow 2).add
      ((hφ.pathDeriv he none).continuous.norm.pow 2)).comp h1)
  have hi₃ : Integrable (fun y => F t y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y)
      (frameVolume e) :=
    hi ((continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hF.continuous).mul
      (isSmoothFunctionFamily_starCurvature hdir ha k).continuous).comp h1)
  have hx := isSmoothField_slice hz.1 t
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun y => ((z t).2 y, (z t).1 y) :=
    hx.2.prodMk_space hx.1
  have h2 : ∫ y, density he u (z t) y ∂frameVolume e = 0 :=
    integral_weitzenbockDensity_of_contMDiff hdir
      (fun y => by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y) hw
  have hi₄ : Integrable (density he u (z t)) (frameVolume e) :=
    hi (continuous_weitzenbockDensity_of_contMDiff hdir hw)
  have h3 := integral_mono hi₁ ((((hi₂.const_mul 9).sub (hi₃.const_mul (4 * r))).add
    (integrable_const (64 * L ^ 2 + 32 * L * |D| * r))).sub (hi₄.const_mul 8)) fun y =>
      energyDensity_le hn hK0 hK (by linarith) ((hD y).trans (le_abs_self D)) hz.1 (hz.2 t ht)
  rw [integral_sub' (((hi₂.const_mul 9).sub (hi₃.const_mul (4 * r))).add (integrable_const _))
    (hi₄.const_mul 8), integral_add' ((hi₂.const_mul 9).sub (hi₃.const_mul (4 * r)))
      (integrable_const _), integral_sub' (hi₂.const_mul 9) (hi₃.const_mul (4 * r)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, h2,
    smul_eq_mul] at h3
  have h4 : (frameVolume e).real univ * (L ^ 2 * 1) ≤ (frameVolume e).real univ * (L ^ 2 * r) := by
    gcongr
  exact h3.trans (by linarith)

/-- **The energy of solutions** for the perturbation `r F`. Over a unit interval of time it is at
most a multiple of `r`, if that of the velocity is, and if the flux of the curvature through `F` is
bounded from below. -/
theorem exists_integral_energyDensity_le (D E : ℝ) : ∃ C, ∀ F r z s, 1 ≤ r →
    IsSmoothFunctionFamily F → (∀ t ∈ Icc s (s + 1), ∀ y, ‖F t y‖ ≤ D) →
    IsFlowOn he u (fun t _ => (r • F t, 0)) (Icc s (s + 1)) z →
    ∫ p in Icc s (s + 1) ×ˢ univ, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
      ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r →
    -E ≤ ∫ p in Icc s (s + 1) ×ˢ univ, F p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2
      ∂(volume.prod (frameVolume e)) →
    ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u (fun t => r • F t) z p.1 p.2
      ∂(volume.prod (frameVolume e)) ≤ C * r := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, -, h⟩ := exists_integral_energyDensity_slice_le hdir hn D
  refine ⟨C + 13 * E, fun F r z s hr hF hD hz h1 h2 => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.1.2
  have hk (k : Fin 3) : IsSmoothFunctionFamily fun t y => (z t).1 y k :=
    ha.clm_comp (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) k)
  have hi {k : ℝ × Y → ℝ} (hk : Continuous k) :
      Integrable k ((volume.restrict (Icc s (s + 1))).prod (frameVolume e)) := by
    have h := hk.continuousOn.integrableOn_compact (μ := volume.prod (frameVolume e))
      ((isCompact_Icc (a := s) (b := s + 1)).prod (isCompact_univ (X := Y)))
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have hi₁ : Integrable (fun p : ℝ × Y => energyDensity he u (fun t => r • F t) z p.1 p.2)
      ((volume.restrict (Icc s (s + 1))).prod (frameVolume e)) :=
    hi (continuous_energyDensity hdir (hF.const_smul r) hz.1)
  have hi₂ : Integrable (fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
      ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2)
      ((volume.restrict (Icc s (s + 1))).prod (frameVolume e)) :=
    hi ((continuous_finsetSum _ fun k _ => ((hk k).pathDeriv he none).continuous.pow 2).add
      ((hφ.pathDeriv he none).continuous.norm.pow 2))
  have hi₃ : Integrable (fun p : ℝ × Y =>
      F p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2)
      ((volume.restrict (Icc s (s + 1))).prod (frameVolume e)) :=
    hi (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hF.continuous).mul
      (isSmoothFunctionFamily_starCurvature hdir ha k).continuous)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h1 h2 ⊢
  rw [integral_prod _ hi₁]
  rw [integral_prod _ hi₂] at h1
  rw [integral_prod _ hi₃] at h2
  have hi₄ := hi₂.integral_prod_left.const_mul 9
  have hi₅ := hi₃.integral_prod_left.const_mul (4 * r)
  have h3 := setIntegral_mono_on hi₁.integral_prod_left
    (((integrable_const (C * r)).add hi₄).sub hi₅) measurableSet_Icc
      fun t ht => h F r z _ t hr hF (hD t ht) hz ht
  refine h3.trans ?_
  rw [integral_sub' ((integrable_const (C * r)).add hi₄) hi₅,
    integral_add' (integrable_const (C * r)) hi₄, integral_const_mul 9, integral_const_mul (4 * r),
    setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left zero_le_one, one_smul]
  linarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ r)]

end SeibergWitten.MovingPath
