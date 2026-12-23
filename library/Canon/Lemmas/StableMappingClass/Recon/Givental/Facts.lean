/-
The facts about forgetting a point used for Givental's conjecture.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa

/-!
# Facts for Givental's conjecture

Push-forwards by forgetting exist, classes pushed forward from outside an open set vanish on it,
and of the boundary strata of `M(g, 3)` those over smooth curves of `M(g, 2)` lie in a section.

## Main definitions

* `StableMappingClass.Recon.StrataFacts M`: these facts.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

/-- **The facts**: push-forwards by forgetting exist, the smooth curves are open, push-forwards
vanish on open sets missed by the map, and a stratum of `M(g, 3)` lies either over the boundary
of `M(g, 2)` or in one of the two sections. -/
structure StrataFacts (M : ModuliIntersectionData.{1}) : Prop where
  /-- Push-forwards by forgetting exist. -/
  exists_pushforward : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β
  /-- The smooth curves form an open set. -/
  isOpen_smooth : ∀ g n, IsOpen ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n))
  /-- Classes pushed forward from outside an open set vanish on it. -/
  restrict_eq_zero : ∀ g n, 2 < 2 * g + n → ∀ (X : Type 1) [TopologicalSpace X]
    (f : C(X, M.space g n)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X)
    (β : ComplexCohomology (M.space g n)) (U : Set (M.space g n)), IsOpen U → (∀ x, f x ∉ U) →
      IsPushforward f I (M.integral g n) α β →
      ComplexCohomology.pullback ((ContinuousMap.id (M.space g n)).restrict U) β = 0
  /-- A stratum of curves with three points lies over the boundary or in a section. -/
  strata : ∀ (g : ℕ) (h : 2 < 2 * g + 2) (pt : M.space 0 3) (Γ : StableGraph g 3),
    Γ.numEdges ≠ 0 →
      (∀ x, M.forget h (M.glueGraph Γ x) ∈ M.toModularGluingData.boundary g 2) ∨
      ∃ i : Fin 2, ∀ x, M.glueGraph Γ x ∈ Set.range (sectionMap M (g := g) (m := 1) i pt)

end StableMappingClass.Recon
