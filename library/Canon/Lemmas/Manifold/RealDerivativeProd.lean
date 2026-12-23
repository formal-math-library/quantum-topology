/-
The real derivative of a holomorphic map of a product of complex manifolds.
-/
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Holomorphic maps of products, over the reals

The derivative over the reals of a holomorphic map of a product of two complex manifolds is its
complex derivative, so it commutes with multiplication by `i`.

## Main results

* `Manifold.mfderiv_prod_real_smul_I`.
-/

open scoped Manifold

namespace Manifold

variable {Fa Fb Fc : Type*} [NormedAddCommGroup Fa] [NormedSpace ℂ Fa] [NormedAddCommGroup Fb]
  [NormedSpace ℂ Fb] [NormedAddCommGroup Fc] [NormedSpace ℂ Fc]
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace Fa M] [TopologicalSpace N] [ChartedSpace Fb N]
  [TopologicalSpace P] [ChartedSpace Fc P]

/-- The derivative over the reals of a holomorphic map of a product commutes with `i`. -/
theorem mfderiv_prod_real_smul_I {f : M × N → P} {p : M × N}
    (hf : MDifferentiableAt ((𝓘(ℂ, Fa)).prod 𝓘(ℂ, Fb)) 𝓘(ℂ, Fc) f p) (v : Fa × Fb) :
    mfderiv ((𝓘(ℝ, Fa)).prod 𝓘(ℝ, Fb)) 𝓘(ℝ, Fc) f p (Complex.I • v : Fa × Fb) =
      Complex.I • (show Fc from mfderiv ((𝓘(ℝ, Fa)).prod 𝓘(ℝ, Fb)) 𝓘(ℝ, Fc) f p v) := by
  set D : Fa × Fb →L[ℂ] Fc := mfderiv ((𝓘(ℂ, Fa)).prod 𝓘(ℂ, Fb)) 𝓘(ℂ, Fc) f p with hD
  have h2 : HasFDerivWithinAt (writtenInExtChartAt ((𝓘(ℂ, Fa)).prod 𝓘(ℂ, Fb)) 𝓘(ℂ, Fc) p f) D
      (Set.range ((𝓘(ℂ, Fa)).prod 𝓘(ℂ, Fb))) (extChartAt ((𝓘(ℂ, Fa)).prod 𝓘(ℂ, Fb)) p p) :=
    hf.hasMFDerivAt.2
  have h : HasMFDerivAt ((𝓘(ℝ, Fa)).prod 𝓘(ℝ, Fb)) 𝓘(ℝ, Fc) f p (D.restrictScalars ℝ) :=
    ⟨hf.hasMFDerivAt.1, h2.restrictScalars ℝ⟩
  rw [h.mfderiv]
  exact D.map_smul Complex.I v

end Manifold
