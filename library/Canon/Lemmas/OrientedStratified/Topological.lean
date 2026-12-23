/-
The topological manifolds underlying the strata of a stratified manifold.
-/
import Canon.Lemmas.OrientedStratified.Interior
import Canon.Lemmas.Topology.ProductIsotopy

/-!
# Stratified manifolds up to homeomorphism

The strata of a stratified manifold are smooth oriented manifolds.  Forgetting the smooth structures
leaves oriented topological manifolds, and the homeomorphisms of stratified manifolds that keep the
strata with their orientations.

## Main definitions

* `MaximalAtlas.topological`: the topological manifold underlying a smooth one.
* `OrientedStratified.Stratification.IsTopIsoAt`: maps that keep the strata and their orientations.
* `OrientedStratified.Stratification.IsProductAt`: points about which the space is a product along
  the stratum.
-/

open Set Filter Topology SignedModel DecompositionSpace OrientedStratified

universe u

namespace MaximalAtlas

variable {j : ℕ} {C : Set (Fin j → ℝ)} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The oriented topological manifold underlying an oriented smooth manifold. -/
def topological (a : MaximalAtlas (smoothGroupoid C) X) : MaximalAtlas (degreeGroupoid C) X :=
  generate a.charts a.exists_mem_source fun e he e' he' =>
    smoothGroupoid_le_degreeGroupoid (a.compatible e he e' he')

theorem subset_topological (a : MaximalAtlas (smoothGroupoid C) X) :
    a.charts ⊆ a.topological.charts :=
  subset_generate _ _

/-- Isomorphisms of smooth manifolds are isomorphisms of the topological manifolds. -/
theorem IsIsoAt.topological {a : MaximalAtlas (smoothGroupoid C) X}
    {b : MaximalAtlas (smoothGroupoid C) Y} {f : X → Y} {x : X} (h : a.IsIsoAt b f x) :
    a.topological.IsIsoAt b.topological f x := by
  obtain ⟨e, he, e', he', h⟩ := h
  exact ⟨e, a.subset_topological he, e', b.subset_topological he', h⟩

/-- The smooth and the topological manifold have the same interior points. -/
theorem mem_interiorPoints_topological (a : MaximalAtlas (smoothGroupoid C) X) (x : X) :
    x ∈ interiorPoints a.topological ↔ x ∈ interiorPoints a := by
  obtain ⟨c, hc, hx⟩ := a.exists_mem_source x
  rw [mem_interiorPoints_iff keepsInterior_smoothGroupoid hc hx,
    mem_interiorPoints_iff keepsInterior_degreeGroupoid (a.subset_topological hc) hx]

end MaximalAtlas

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {S : Stratification C n X} {S' : Stratification C n Y} {f : X → Y} {x : X}

/-- Near `x` the map `f` respects the filtrations and, on the stratum of `x`, is a homeomorphism
onto an open piece of a stratum, preserving the orientations of the strata. -/
def IsTopIsoAt (S : Stratification C n X) (S' : Stratification C n Y) (f : X → Y) (x : X) : Prop :=
  (∀ᶠ y in 𝓝 x, ∀ j, f y ∈ S'.skeleton j ↔ y ∈ S.skeleton j) ∧
    ∀ j (hx : x ∈ S.stratum j), ∃ φ : S.stratum j → S'.stratum j,
      (∀ᶠ y in 𝓝 ⟨x, hx⟩, (φ y : Y) = f y) ∧
        (S.strataAtlas j).topological.IsIsoAt (S'.strataAtlas j).topological φ ⟨x, hx⟩

/-- Isomorphisms of stratified manifolds keep the strata and their orientations. -/
theorem IsIsoAt.isTopIsoAt (h : S.IsIsoAt S' f x) : S.IsTopIsoAt S' f x :=
  ⟨h.1, fun j hx =>
    let ⟨φ, hφ, hφi⟩ := h.2 j hx
    ⟨φ, hφ, hφi.topological⟩⟩

/-- About `x` the manifold is the product of the stratum of `x` with a space in which only the point
of `x` lies in the stratum, and `x` is interior in its stratum. -/
def IsProductAt (S : Stratification C n X) (x : X) : Prop :=
  ∀ j (hx : x ∈ S.stratum j), ⟨x, hx⟩ ∈ interiorPoints (S.strataAtlas j) ∧
    (∀ᶠ y in 𝓝 x, ∀ i < j, y ∉ S.skeleton i) ∧ IsProductAlong (S.stratum j) S.skeleton x

end OrientedStratified.Stratification
