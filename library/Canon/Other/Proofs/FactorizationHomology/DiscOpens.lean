import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Open subsets that are unions of discs

The open subsets of a space homeomorphic to finitely many copies of `ℝⁿ`, ordered by inclusion,
and the functoriality of their sets of components.
-/

open CategoryTheory TopologicalSpace

namespace Canon

universe u

/-- An open subset of `M` is a union of discs if it is homeomorphic to a disjoint union of finitely
many, possibly no, copies of `ℝⁿ`: it is then an object of the category of discs over `M` without
topology on its morphisms.


-/
def IsDiscUnion (n : ℕ) {M : Type u} [TopologicalSpace M] (U : Opens M) : Prop :=
  ∃ r : ℕ, Nonempty ((U : Set M) ≃ₜ Fin r × EuclideanSpace ℝ (Fin n))

/-- The open unions of discs in `M`, ordered by inclusion. -/
abbrev DiscOpens (n : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  {U : Opens M // IsDiscUnion n U}

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The underlying open subset of a union of discs. -/
abbrev DiscOpens.toOpens (U : DiscOpens n M) : Opens M :=
  U.1

/-- The map of components given by an inclusion of unions of discs. -/
def DiscOpens.componentsMap {U V : DiscOpens n M} (h : U ≤ V) :
    ConnectedComponents (U.toOpens : Set M) → ConnectedComponents (V.toOpens : Set M) :=
  (continuous_inclusion h).connectedComponentsMap

@[simp]
theorem DiscOpens.componentsMap_mk {U V : DiscOpens n M} (h : U ≤ V) (x : (U.toOpens : Set M)) :
    componentsMap h (ConnectedComponents.mk x) = ConnectedComponents.mk ⟨x.1, h x.2⟩ :=
  rfl

@[simp]
theorem DiscOpens.componentsMap_id (U : DiscOpens n M) : componentsMap (le_refl U) = id := by
  funext c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

theorem DiscOpens.componentsMap_comp {U V W : DiscOpens n M} (h : U ≤ V) (h' : V ≤ W) :
    componentsMap (h.trans h') = componentsMap h' ∘ componentsMap h := by
  funext c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

end Canon
