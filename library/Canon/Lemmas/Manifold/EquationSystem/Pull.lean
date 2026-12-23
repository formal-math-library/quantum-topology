/-
Local equations of submanifolds pulled back along transverse maps.
-/
import Canon.Lemmas.Manifold.EquationTime
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Preimages of submanifolds with local equations

A map which is transverse to a submanifold with local equations pulls them back to local equations
of the preimage.

## Main results

* `Manifold.IsEquationSystem.comp`
* `Manifold.IsEquationSystem.comp_of_surjective`
* `Manifold.IsEquationSystem.comp_isLocalDiffeomorph`
-/

open Function Set
open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {S : Set M} {ι : Type*} {U : ι → Set M} {f : ι → M → ℂ} {φ : M' → M}

/-- **Local equations can be pulled back** along transverse maps. -/
theorem IsEquationSystem.comp (h : IsEquationSystem I S U f) (hφ : ContMDiff I' I ∞ φ)
    (ht : ∀ i x, φ x ∈ U i → φ x ∈ S → Surjective (mfderiv I' 𝓘(ℝ, ℂ) (f i ∘ φ) x)) :
    IsEquationSystem I' (φ ⁻¹' S) (fun i => φ ⁻¹' U i) fun i => f i ∘ φ where
  isOpen i := (h.isOpen i).preimage hφ.continuous
  contMDiffOn i := (h.contMDiffOn i).comp hφ.contMDiffOn subset_rfl
  eq_zero_iff hx := h.eq_zero_iff hx
  surjective hx hs := ht _ _ hx hs
  isConformalAt hi hj := (h.isConformalAt hi hj).comp hφ

/-- Submersions are transverse. -/
theorem IsEquationSystem.comp_of_surjective (h : IsEquationSystem I S U f)
    (hφ : ContMDiff I' I ∞ φ) (hs : ∀ x, Surjective (mfderiv I' I φ x)) :
    IsEquationSystem I' (φ ⁻¹' S) (fun i => φ ⁻¹' U i) fun i => f i ∘ φ :=
  h.comp hφ fun i x hx hxS => by
    rw [mfderiv_comp x (((h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hx)).mdifferentiableAt
      (by simp)) ((hφ x).mdifferentiableAt (by simp))]
    exact (h.surjective hx hxS).comp (hs x)

/-- Local diffeomorphisms are transverse. -/
theorem IsEquationSystem.comp_isLocalDiffeomorph (h : IsEquationSystem I S U f)
    (hφ : IsLocalDiffeomorph I' I ∞ φ) :
    IsEquationSystem I' (φ ⁻¹' S) (fun i => φ ⁻¹' U i) fun i => f i ∘ φ :=
  h.comp_of_surjective hφ.contMDiff fun x =>
    ((hφ x).mfderivToContinuousLinearEquiv (by simp)).surjective

end Manifold
