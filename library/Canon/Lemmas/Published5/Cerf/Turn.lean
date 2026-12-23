/-
Solid tori with other framings.
-/
import Canon.Published5.Cerf.AttachingLink
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Turned solid tori

If the parametrisation of a solid torus is turned about the core, then the framing changes.

## Main definitions

* `Published5.Cerf.turn k`: the solid torus turned `k` times about its core.

## Main results

* `Published5.Cerf.IsTubeFamily.turn`: disjoint solid tori with other framings.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf

/-- The solid torus `ℝ / 2π × D²` turned `k` times about its core. -/
def turn (k : ℤ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, Complex.exp ((k * p.1 : ℝ) * Complex.I) * p.2)

/-- Turning a solid torus back. -/
theorem turn_neg_turn (k : ℤ) (p : ℝ × ℂ) : turn (-k) (turn k p) = p := by
  refine Prod.ext rfl ?_
  show Complex.exp _ * (Complex.exp _ * p.2) = p.2
  rw [← mul_assoc, ← Complex.exp_add]
  simp [turn]

/-- Turning a solid torus is smooth. -/
theorem contMDiff_turn (k : ℤ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (turn k) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((k * t : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  exact contMDiff_fst.prodMk ((contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun p : ℂ × ℂ =>
    p.1 * p.2).contMDiff.comp ((h.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd))

/-- Turning a solid torus is immersive. -/
theorem mfderiv_turn_injective (k : ℤ) (p : ℝ × ℂ) : Function.Injective
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (turn k) p) := by
  have h := mfderiv_comp p ((contMDiff_turn (-k)).mdifferentiableAt (by simp))
    ((contMDiff_turn k).mdifferentiableAt (by simp))
  rw [show turn (-k) ∘ turn k = id from funext (turn_neg_turn k), mfderiv_id] at h
  exact Function.LeftInverse.injective fun v => (congrArg (fun φ => φ v) h).symm

/-- Disjoint solid tori stay so if their parametrisations are turned. -/
theorem IsTubeFamily.turn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {h : M → ℝ} {n : ℕ} {T : Fin n → ℝ × ℂ → M}
    (hT : IsTubeFamily h T) (k : Fin n → ℤ) :
    IsTubeFamily h fun i p => T i (Cerf.turn (k i) p) := by
  have hn (k : ℤ) (t : ℝ) (w : ℂ) : ‖(Cerf.turn k (t, w)).2‖ = ‖w‖ := by
    show ‖Complex.exp _ * w‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨fun i => (hT.contMDiff i).comp (contMDiff_turn _), fun i t w => ?_,
    fun i p => hT.apply_eq_zero i _, fun i t w hw => ?_, fun i j s t w w' hw hw' h => ?_⟩
  · have h1 : Cerf.turn (k i) (t + 2 * Real.pi, w) =
        ((Cerf.turn (k i) (t, w)).1 + 2 * Real.pi, (Cerf.turn (k i) (t, w)).2) := by
      refine Prod.ext rfl (congrArg (· * w) ?_)
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k i, ?_⟩
      push_cast
      ring
    show T i (Cerf.turn (k i) (t + 2 * Real.pi, w)) = _
    rw [h1, hT.periodic]
  · have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun p => T i (Cerf.turn (k i) p)) (t, w) = _ :=
      mfderiv_comp (t, w) (g := T i) ((hT.contMDiff i).mdifferentiableAt (by simp))
        ((contMDiff_turn _).mdifferentiableAt (by simp))
    rw [h1]
    exact (hT.mfderiv_injective i _ _ ((hn _ _ _).trans_le hw)).comp (mfderiv_turn_injective _ _)
  · obtain ⟨rfl, h2, m, hm⟩ := hT.injective i j _ _ _ _ ((hn _ _ _).trans_le hw)
      ((hn _ _ _).trans_le hw') h
    refine ⟨rfl, ?_, m, hm⟩
    have h3 : Complex.exp ((k i * s : ℝ) * Complex.I) =
        Complex.exp ((k i * t : ℝ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k i * m, ?_⟩
      have : s = t + m * (2 * Real.pi) := by linarith
      rw [this]
      push_cast
      ring
    have h4 : Complex.exp ((k i * s : ℝ) * Complex.I) * w = _ := h2
    rw [h3] at h4
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h4

end Published5.Cerf
