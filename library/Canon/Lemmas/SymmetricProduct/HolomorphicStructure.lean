/-
The complex structure of a symmetric product is specified by the holomorphy of the quotient map.
-/
import Canon.Lemmas.SymmetricProduct.StructureUnique

/-!
# The holomorphic structure of a symmetric product exists and is unique

The symmetric product `Sym^d(S)` of a Riemann surface has exactly one complex structure for which
the quotient map from the `d`-fold product of `S` is holomorphic.

## Main results

* `SymmetricProductSpace.existsUnique_maximalAtlas_holomorphicStructure`
* `SymmetricProductSpace.mem_maximalAtlas_holomorphicStructure_iff`: its charts.
-/

open scoped Manifold ContDiff

namespace SymmetricProductSpace

/-- The charts of the holomorphic structure of `Sym^d(S)` are the homeomorphisms between open sets
of the symmetric product and of `ℂ^d` whose composites with the quotient map are holomorphic. -/
theorem mem_maximalAtlas_holomorphicStructure_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    (e : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)) :
    e ∈ @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _
        (holomorphicStructure S d).toChartedSpace (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) ↔
      MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (e ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e.source) :=
  (holomorphicStructure S d).mem_maximalAtlas_iff e

/-- The symmetric product of a Riemann surface has exactly one complex structure for which the
quotient map from the product is holomorphic: all such structures have the same maximal atlas. -/
theorem existsUnique_maximalAtlas_holomorphicStructure (S : Type*) [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ) :
    ∃! A : Set (OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)),
      ∃ c : HolomorphicStructure S d,
        @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _ c.toChartedSpace
          (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) = A := by
  refine ⟨_, ⟨holomorphicStructure S d, rfl⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact c.maximalAtlas_eq (holomorphicStructure S d)

end SymmetricProductSpace
