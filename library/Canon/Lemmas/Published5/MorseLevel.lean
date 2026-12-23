/-
Levels of Morse functions without critical points.
-/
import Canon.Export.Manifold.PseudoGradient
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Manifold.FiberwiseCritical
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Levels of Morse functions

A level of a Morse function is the zero level of the function less a constant, which has the same
critical points.  It is regular if it contains none of them.
-/

open Export.Manifold Manifold
open scoped Manifold ContDiff

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {f : M → ℝ}
  {p : M} (c : ℝ)

theorem isCriticalPoint_sub_const :
    IsCriticalPoint (𝓡 4) (fun x => f x - c) p ↔ IsCriticalPoint (𝓡 4) f p := by
  simpa only [sub_eq_add_neg] using isCriticalPoint_add_const_iff (-c)

theorem morseIndexB_sub_const :
    morseIndexB (𝓡 4) (fun x => f x - c) p = morseIndexB (𝓡 4) f p := by
  simp only [morseIndexB, sub_eq_add_neg, chartHessian_add_const]

theorem isNondegenerateCriticalPointB_sub_const [IsManifold (𝓡 4) ∞ M] :
    IsNondegenerateCriticalPointB (𝓡 4) (fun x => f x - c) p ↔
      IsNondegenerateCriticalPointB (𝓡 4) f p := by
  simpa only [sub_eq_add_neg] using isNondegenerateCriticalPoint_add_const_iff (-c)

/-- The zero level of a smooth function is regular if a field is transverse to it. -/
theorem isRegularValue_of_ne_zero {h : M → ℝ} (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    {X : ∀ x : M, TangentSpace (𝓡 4) x}
    (hX : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x (X x) ≠ (0 : ℝ)) :
    IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) h 0 := by
  refine fun x hx => ⟨hh.mdifferentiableAt (by simp), fun r => ?_⟩
  refine ⟨((show ℝ from r) / (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x (X x))) • X x, ?_⟩
  rw [map_smul]
  exact div_mul_cancel₀ (show ℝ from r) (hX x hx)

/-- A pseudo-gradient crosses every level without critical points upwards. -/
theorem mfderiv_sub_const_pos [IsManifold (𝓡 4) ∞ M] {X : ∀ x : M, TangentSpace (𝓡 4) x}
    (hpg : IsPseudoGradient 4 f X) {c : ℝ} (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c) {x : M}
    (hx : f x - c = 0) : (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun x => f x - c) x (X x) := by
  have hf := (hpg.isMorseFunction.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun x => f x - c) x (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x) :=
    (hf.sub (hasMFDerivAt_const c x)).congr_mfderiv (sub_zero _)
  exact lt_of_lt_of_eq (hpg.pos x fun hx' => hc x hx' (sub_eq_zero.1 hx))
    (DFunLike.congr_fun h.mfderiv (X x)).symm

/-- A level of a Morse function with a pseudo-gradient is regular if it contains no critical
point. -/
theorem isRegularValue_sub_const [IsManifold (𝓡 4) ∞ M] {X : ∀ x : M, TangentSpace (𝓡 4) x}
    (hpg : IsPseudoGradient 4 f X) {c : ℝ} (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c) :
    IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => f x - c) 0 :=
  isRegularValue_of_ne_zero (hpg.isMorseFunction.contMDiff.sub contMDiff_const)
    fun _ hx => (mfderiv_sub_const_pos hpg hc hx).ne'

end Published5
