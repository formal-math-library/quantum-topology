/-
Derivatives of functions that are small near the zeros of a field.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Functions that are small near the zeros of a field

A smooth function that is at most the square of a field has a derivative that is at most the field.
For the sums and differences of the function and the square are not negative, and the square of the
derivative of such a function is at most the function.

## Main results

* `SeibergWitten.MovingPath.exists_sq_frameDeriv_le` and
  `SeibergWitten.MovingPath.exists_abs_frameDeriv_le`
-/

open Manifold Set
open scoped ContDiff

namespace SeibergWitten.MovingPath

/-- The square of the derivative of a function that is not negative is at most the function. -/
private theorem sq_le_of_nonneg {g g' g'' : ℝ → ℝ} {K : ℝ} (h : ∀ t, HasDerivAt g (g' t) t)
    (h' : ∀ t, HasDerivAt g' (g'' t) t) (hK : 0 < K) (hg : ∀ t, |g'' t| ≤ K) (h0 : ∀ t, 0 ≤ g t) :
    g' 0 ^ 2 ≤ 4 * K * g 0 := by
  set r := -g' 0 / (2 * K) with hr
  have h1 (t : ℝ) (ht : t ∈ uIcc 0 r) : ‖g' t - g' 0‖ ≤ K * |r| := by
    refine (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (h' t).hasDerivWithinAt) (fun t _ => hg t) (mem_univ 0) (mem_univ t)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    simpa using abs_sub_left_of_mem_uIcc ht
  have h2 := (convex_uIcc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => g t - g' 0 * t) (fun t _ => ((h t).sub ((hasDerivAt_id t).const_mul
      (g' 0))).hasDerivWithinAt) (fun t ht => by simpa using h1 t ht) left_mem_uIcc right_mem_uIcc
  have h3 : g r - g' 0 * r - g 0 ≤ K * r ^ 2 := by
    refine (le_abs_self _).trans ((by simpa using h2 : _ ≤ K * |r| * |r|).trans_eq ?_)
    rw [mul_assoc, abs_mul_abs_self, sq]
  have h4 : g' 0 = -(2 * K * r) := by
    rw [hr]
    field_simp
  rw [h4] at h3 ⊢
  nlinarith [h0 r, mul_le_mul_of_nonneg_left h3 hK.le, mul_nonneg hK.le (h0 r)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The square of the derivative of a function that is not negative is at most a multiple of the
function. -/
private theorem exists_sq_frameDeriv_le_of_nonneg [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (h0 : ∀ y, 0 ≤ f y) :
    ∃ K ≥ 0, ∀ y k, frameDeriv e k f y ^ 2 ≤ K * f y := by
  have he' (k : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he k
  have h1 (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e k f) :=
    contMDiff_frameDeriv (he' k) hf
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y k => frameDeriv e k (frameDeriv e k f) y) (continuous_pi fun k =>
      (contMDiff_frameDeriv (he' k) (h1 k)).continuous).continuousOn
  refine ⟨4 * max K 1, by positivity, fun y k => ?_⟩
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurve_of_compactSpace ((he' k).of_le (by simp)) y
  have hd {u : Y → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (t : ℝ) :
      HasDerivAt (fun t => u (γ t)) (frameDeriv e k u (γ t)) t := by
    have h2 : HasFDerivAt (u ∘ γ) ((mvfderiv (𝓡 3) u (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e k (γ t)))) t := hasMFDerivAt_iff_hasFDerivAt.1
      ((hu.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hγ t))
    have h3 : HasDerivAt (u ∘ γ) (mvfderiv (𝓡 3) u (γ t) (e k (γ t))) t := by
      simpa using h2.hasDerivAt
    exact h3
  exact sq_le_of_nonneg (hd hf) (hd (h1 k)) (by positivity) (fun t =>
    ((norm_le_pi_norm _ k).trans (hK (γ t) trivial)).trans (le_max_left K 1)) fun t => h0 (γ t)

/-- The square of the derivative of a function that is at most `q` is at most a multiple of `q`. -/
theorem exists_sq_frameDeriv_le [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f q : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (h : ∀ y, |f y| ≤ q y) : ∃ K ≥ 0, ∀ y k, frameDeriv e k f y ^ 2 ≤ K * q y := by
  obtain ⟨K, hK0, hK⟩ := exists_sq_frameDeriv_le_of_nonneg he (hq.add hf) fun y => by
    change 0 ≤ q y + f y
    linarith [neg_abs_le (f y), h y]
  obtain ⟨K', hK'0, hK'⟩ := exists_sq_frameDeriv_le_of_nonneg he (hq.sub hf) fun y => by
    change 0 ≤ q y - f y
    linarith [le_abs_self (f y), h y]
  refine ⟨K + K', by positivity, fun y k => ?_⟩
  have hd {u : Y → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :=
    hu.mdifferentiableAt (x := y) (by simp)
  have h1 : frameDeriv e k (fun y => q y + f y) y = frameDeriv e k q y + frameDeriv e k f y :=
    frameDeriv_fun_add e k (hd hq) (hd hf)
  have h2 : frameDeriv e k (fun y => q y - f y + f y) y =
      frameDeriv e k (fun y => q y - f y) y + frameDeriv e k f y :=
    frameDeriv_fun_add e k (hd (hq.sub hf)) (hd hf)
  simp only [sub_add_cancel] at h2
  have h3 : frameDeriv e k (fun y => q y + f y) y ^ 2 ≤ K * (2 * q y) :=
    (hK y k).trans (mul_le_mul_of_nonneg_left (by
      change q y + f y ≤ _
      linarith [le_abs_self (f y), h y]) hK0)
  have h4 : frameDeriv e k (fun y => q y - f y) y ^ 2 ≤ K' * (2 * q y) :=
    (hK' y k).trans (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (f y), h y]) hK'0)
  set a := frameDeriv e k (fun y => q y + f y) y
  set b := frameDeriv e k (fun y => q y - f y) y
  rw [show frameDeriv e k f y = (a - b) / 2 by linarith]
  linarith [sq_nonneg (a + b)]

/-- A function that is at most the square of a field has a derivative that is at most the field. -/
theorem exists_abs_frameDeriv_le [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {w : Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {C : ℝ} (h : ∀ y, |f y| ≤ C * (w y ⬝ᵥ w y)) :
    ∃ C', ∀ y k, |frameDeriv e k f y| ≤ C' * √(w y ⬝ᵥ w y) := by
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => |C| * (w y ⬝ᵥ w y) := by
    have h1 : ContDiff ℝ ∞ fun v : Fin 3 → ℝ => |C| * (v ⬝ᵥ v) := by
      unfold dotProduct
      fun_prop
    exact h1.contMDiff.comp hw
  obtain ⟨K, hK0, hK⟩ := exists_sq_frameDeriv_le he hf hq fun y => (h y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  refine ⟨√(K * |C|), fun y k => ?_⟩
  rw [← Real.sqrt_mul (by positivity), mul_assoc]
  exact Real.abs_le_sqrt (hK y k)

end SeibergWitten.MovingPath
