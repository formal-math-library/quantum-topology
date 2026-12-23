/-
Injective holomorphic maps are local diffeomorphisms.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Injective holomorphic maps are local diffeomorphisms

* `StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- An injective holomorphic map of an open set is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_injOn {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [RiemannSurface M] [TopologicalSpace N] [ChartedSpace ℂ N] [RiemannSurface N] {f : M → N}
    {S : Set M} (hS : IsOpen S) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S) (hinj : InjOn f S) {x : M}
    (hx : x ∈ S) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x := by
  have : Nonempty M := ⟨x⟩
  have hopen : IsOpenMap (S.domRestrict f) := fun T hT => by
    obtain ⟨T', hT', rfl⟩ := isOpen_induced_iff.1 hT
    rw [image_domRestrict]
    exact RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
      (hT'.inter hS) (hf.mono inter_subset_right) (hinj.mono inter_subset_right)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hf.continuousOn
    hopen hS
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := contMDiffOn_omega_of_mdifferentiableOn hS hf
            contMDiffOn_invFun := contMDiffOn_omega_of_mdifferentiableOn e.open_target
              (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn hS e.open_target hf
                hinj.bijOn_image (InjOn.bijOn_image hinj).invOn_invFunOn e.continuousOn_symm) },
    hx, fun _ _ => rfl⟩

end StableMappingClass.Moduli
