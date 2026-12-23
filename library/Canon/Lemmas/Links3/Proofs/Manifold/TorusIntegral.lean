/-
The integral over a period square is the integral over a parametrised torus.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.TorusIntegral
import Canon.Published3.Manifold.TorusIntegral

/-!
# Integrals over tori

The proof of the extension of a diagram invariant integrates a two-form over a torus one variable
after the other; the official integral is over the unit square.  By Fubini's theorem they agree.

## Main results

* `Published3.Links.TorusIntegral.torusIntegral_eq`: for an integrable function.
* `Published3.Links.TorusIntegral.torusIntegral_eq_of_contMDiff`: for smooth forms and maps.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Published3.Links.TorusIntegral

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : ℝ × ℝ → M} {ν : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The iterated integral of a two-form over a torus is its integral over the torus, when the
function on the unit square is integrable. -/
theorem torusIntegral_eq
    (h : IntegrableOn (fun p => Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I T ν p ![(1, 0), (0, 1)])
      (Icc (0 : ℝ × ℝ) 1)) :
    Manifold.torusIntegral I T ν = Published3.torusIntegral I T ν := by
  have hs : Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := (Icc_prod_Icc 0 1 0 1).symm
  rw [hs] at h
  rw [Manifold.torusIntegral, Published3.torusIntegral, hs]
  refine Eq.trans ?_ (setIntegral_prod _ h).symm
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rfl

/-- The iterated integral of a two-form over a smooth torus in a set on which the form is smooth
is its integral over the torus. -/
theorem torusIntegral_eq_of_contMDiff [IsManifold I ∞ M] {W : Set M}
    (hν : Manifold.IsSmoothFormOn I W ν) (hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ T)
    (hTW : ∀ p, T p ∈ W) : Manifold.torusIntegral I T ν = Published3.torusIntegral I T ν :=
  torusIntegral_eq (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).continuous.comp
    (hν.contDiff_pullback hT hTW).continuous).continuousOn.integrableOn_compact isCompact_Icc)

end Published3.Links.TorusIntegral
