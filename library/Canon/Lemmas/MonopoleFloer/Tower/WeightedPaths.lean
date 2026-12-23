/-
Operations on paths of smooth vectors with exponential weights.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SmoothTerm

/-!
# Operations on weighted paths

Paths of smooth vectors with exponential weights can be multiplied by exponential functions of the
time.  Operators which are bounded in every order keep the weights, and so does the derivative of a
term which depends smoothly on a vector.

## Main results

* `MonopoleFloer.exp_smul_mem_weightedPaths`, `MonopoleFloer.exp_mul_smul_mem_weightedPaths`:
  exponential factors.
* `MonopoleFloer.exists_mem_weightedPaths_hasDerivAt`: the derivative of a smooth term.
-/

open Module
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SpectralFlow (SolvableOperator)
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {K : S → End ℝ S}

/-- Paths after an exponential factor. -/
theorem exp_smul_mem_weightedPaths {a b c d : ℝ} {p : ℝ → S} :
    (fun t => Real.exp (weightExponent a b t) • p t) ∈ weightedPaths hT c d ↔
      p ∈ weightedPaths hT (a + c) (b + d) := by
  simp only [mem_weightedPaths, smul_smul, ← Real.exp_add, weightExponent_add,
    add_comm (weightExponent c d _)]

/-- Paths after an exponential function of the time. -/
theorem exp_mul_smul_mem_weightedPaths {a b : ℝ} {p : ℝ → S} (hp : p ∈ weightedPaths hT a b)
    (μ : ℝ) : (fun t => Real.exp (μ * t) • p t) ∈ weightedPaths hT (a - μ) (b - μ) := fun n j => by
  have h1 : IsBddSmooth j fun t => Real.exp (μ * t - weightExponent μ μ t) := by
    refine isBddSmooth_of_eventually_const (p := 1) (q := 1)
      ((contDiff_const.mul contDiff_id).sub (contDiff_weightExponent μ μ)).exp (fun t ht => ?_)
        (fun t ht => ?_) j
    · rw [(weightExponent_eventuallyEq_atBot μ μ t ht).eq_of_nhds, id, sub_self, Real.exp_zero]
    · rw [(weightExponent_eventuallyEq_atTop μ μ t ht).eq_of_nhds, id, sub_self, Real.exp_zero]
  have h2 := h1.bilinear (hp n j) (ContinuousLinearMap.lsmul ℝ ℝ)
  refine Eq.mp (congrArg _ (funext fun t => ?_)) h2
  have h3 := weightExponent_add (a - μ) (b - μ) μ μ t
  rw [sub_add_cancel, sub_add_cancel] at h3
  simp only [ContinuousLinearMap.lsmul_apply, ← map_smul, smul_smul, ← Real.exp_add, h3]
  ring_nf

/-- Operators which are bounded in every order keep the weights. -/
theorem apply_mem_weightedPaths_of_isScaleBounded {Q : End ℝ S} (hQ : ∀ n, hT.IsScaleBounded n n Q)
    {a b : ℝ} {p : ℝ → S} (hp : p ∈ weightedPaths hT a b) :
    (fun t => Q (p t)) ∈ weightedPaths hT a b := fun n j => by
  have h := (hp n j).map (SolvableOperator.scaleMap (hQ n))
  simpa only [SolvableOperator.scaleMap_embed, map_smul] using h

/-- **The derivative of a smooth term** in a fixed direction takes weighted paths to paths with the
same weights. -/
theorem exists_mem_weightedPaths_hasDerivAt (hc : HasSmoothCore hT) (hK : IsSmoothTerm hT K)
    (x w : S) {a b : ℝ} {p : ℝ → S} (hp : p ∈ weightedPaths hT a b) :
    ∃ v ∈ weightedPaths hT a b, ∀ n t,
      HasDerivAt (fun s : ℝ => hT.embed n (K (x + s • w) (p t))) (hT.embed n (v t)) 0 := by
  choose! Λ hΛc hΛ using hK.exists_lift
  have h1 (n : ℕ) (t : ℝ) : ContDiff ℝ ∞ fun s : ℝ => hT.embed n (K (x + s • w) (p t)) := by
    have h2 : ContDiff ℝ ∞ fun s : ℝ => hT.embed (n + 2) (x + s • w) := by
      simp only [map_add, map_smul]
      fun_prop
    have h3 := (hT.inclusion ^ 2).contDiff.comp
      (((hΛc (n + 2) (by omega)).comp h2).clm_apply (contDiff_const (c := hT.embed (n + 2) (p t))))
    refine Eq.mp (congrArg (ContDiff ℝ ∞) (funext fun s => ?_)) h3
    simp only [Function.comp_apply, hΛ (n + 2) (by omega), hT.inclusion_pow_embed]
  choose v hv using fun t => exists_derivative_of_contDiff hc fun n => h1 n t
  have h4 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : hT.embed n (v t 0) =
      fderiv ℝ (Λ n) (hT.embed n x) (hT.embed n w) (hT.embed n (p t)) := by
    have h5 : HasDerivAt (fun s : ℝ => hT.embed n (x + s • w)) (hT.embed n w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed n w)).const_add (hT.embed n x)
    have h6 : HasDerivAt (fun s : ℝ => Λ n (hT.embed n (x + s • w)))
        (fderiv ℝ (Λ n) (hT.embed n x) (hT.embed n w)) 0 := by
      have h7 := (hΛc n hn).differentiable (by simp) (hT.embed n (x + (0 : ℝ) • w))
      have h8 := h7.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5
      rwa [zero_smul, add_zero] at h8
    have h7 := ((ContinuousLinearMap.apply ℝ _ (hT.embed n (p t))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h6)
    refine (hv t n 0).unique (h7.congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact (hΛ n hn _ _).symm
  refine ⟨fun t => v t 0, fun n j => ?_, fun n t => hv t n 0⟩
  have h5 := ((hp (n + 2) j).map (fderiv ℝ (Λ (n + 2)) (hT.embed (n + 2) x)
    (hT.embed (n + 2) w))).map (hT.inclusion ^ 2)
  simpa only [map_smul, ← h4 (n + 2) (by omega), hT.inclusion_pow_embed] using h5

end MonopoleFloer
