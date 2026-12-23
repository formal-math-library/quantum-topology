/-
The fibre of the universal bundle of closed surfaces.
-/
import Canon.Lemmas.StableMappingClass.Capping.SurfaceChange
import Canon.Lemmas.StableMappingClass.Examples.CappedPushLifts
import Canon.Lemmas.StableMappingClass.FibreIntegral.SurfaceFibre

/-!
# The fibre of the universal bundle of closed surfaces

The kernel of forgetting a point of a closed surface of genus at least two is the surface group, and
the class of the extension by the boundary twist of a surface capped at the point takes the value
`2 - 2g` on its fundamental cycle.

## Main results

* `StableMappingClass.IsExtensionClass.exists_closedFibre`.
-/

open Set Function
open scoped Manifold ContDiff

namespace StableMappingClass

/-- **The fibre of the universal bundle**: the kernel of forgetting the point is the group of the
surface, and the class of the extension takes the value `2 - 2g` on its fundamental cycle. -/
theorem IsExtensionClass.exists_closedFibre {S₁ : Type} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡 2) S} {f : S₁ → S} {x : S}
    {cap : Surface.Mod o₁ (∅ : Set S₁) →* Surface.Mod o ({x} : Set S)}
    {t : Surface.Mod o₁ (∅ : Set S₁)} {g : ℕ} {k : Type} [CommRing k]
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsExtensionClass cap t e) (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hf : IsGluingOn o₁ o f 0 1) (hx : x ∉ range f) (hcap : IsPointedExtensionHom o₁ o x cap f)
    (ht : IsLeftBoundaryTwist o₁ t) :
    ∃ ρ : Surface.surfaceGroup g ≃* (forgetMarked o ({x} : Set S)).ker,
      IsFibreValue (forgetMarked o {x}) e
        (surfaceChain k _ ((forgetMarked o {x}).ker.subtype.comp ρ.toMonoidHom))
        (2 - 2 * (g : k)) := by
  have := hS.t2Space
  have := hS.compactSpace
  have h₁ := hf.isOfType_of_disc hS
  have := h₁.t2Space
  have := h₁.compactSpace
  obtain ⟨-, -, -, -, ρ, y, y', -, -, -, -, -, hy, hy', hm, hrange, hinj⟩ :=
    CappedPushes.exists_pushes h₁ hS (by omega) hf hx hcap ht he.1 he.2.2.2.1
  refine ⟨(MonoidHom.ofInjective (hinj hg)).trans (MulEquiv.subgroupCongr hrange), ?_⟩
  have h := he.isFibreValue_surfaceChain (p := forgetMarked o {x}) (ι := ρ)
    (fun v => (hrange ▸ mem_range_self v : ρ v ∈ (forgetMarked o {x}).ker)) hy hy' hm
  push_cast at h
  exact h

end StableMappingClass
