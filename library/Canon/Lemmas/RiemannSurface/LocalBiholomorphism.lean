/-
Holomorphic local homeomorphisms of Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Holomorphic local homeomorphisms

A holomorphic local homeomorphism of Riemann surfaces is a local biholomorphism, as the inverses
of its restrictions are holomorphic.

## Main results

* `RiemannSurfaceInverse.isLocalDiffeomorph_of_mdifferentiable`
-/

open Set
open scoped Manifold ContDiff

namespace RiemannSurfaceInverse

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [RiemannSurface N]

/-- **A holomorphic local homeomorphism is a local biholomorphism.** -/
theorem isLocalDiffeomorph_of_mdifferentiable {g : M → N} (hg : IsLocalHomeomorph g)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω g := by
  intro x
  obtain ⟨e, hx, rfl⟩ := hg x
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := e.open_source
           open_target := e.open_target
           contMDiffOn_toFun := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
             e.open_source hd.mdifferentiableOn
           contMDiffOn_invFun := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
             e.open_target (mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target
               hd.mdifferentiableOn e.bijOn e.invOn e.continuousOn_symm) }, hx,
    fun _ _ => rfl⟩

end RiemannSurfaceInverse
