/-
Covers of the cube flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Canon.Lemmas.StatementNotions.ResolutionFlow.Components
import Canon.Lemmas.StatementNotions.ResolutionFlow.Correspondence
import Canon.Lemmas.StatementNotions.ResolutionFlow.Sections
import Canon.StatementNotions.FlowCategory
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Covers of the cube flow category

The spaces of morphisms of the cube flow category are permutohedra, hence simply connected.  So the
spaces of morphisms of a topological category that covers it fall apart into copies of permutohedra,
which are their components.

## Main definitions

* `StatementNotions.ResolutionFlow.IsCubicalCover 𝓕`: the functor `𝓕` is a cover of the cube flow
  category along which factorisations lift.

## Main results

* `StatementNotions.ResolutionFlow.IsCubicalCover.exists_section`: the section through a morphism.
* `StatementNotions.ResolutionFlow.IsCubicalCover.eq_of_joined`: a morphism is determined by its
  component and its image.
-/

universe u

open CategoryTheory Burnside StatementNotions.FlowCategory

namespace StatementNotions.ResolutionFlow

variable {n : ℕ}

section Cube

variable {X Y Z : CubeFlowCategory.{u} n}

/-- The morphism of the cube flow category at a point of a permutohedron. -/
def cubeHom (f : X.vertex ⟶ Y.vertex) (p : permutohedron (dropped X.vertex Y.vertex)) : X ⟶ Y :=
  (pointSheet f, p)

/-- A morphism of the cube flow category is determined by its point. -/
theorem cubeHom_ext {f g : X ⟶ Y} (h : f.2.1 = g.2.1) : f = g :=
  Prod.ext (Subsingleton.elim _ _) (Subtype.ext h)

/-- The space of morphisms from an object of the cube flow category to another is a permutohedron if
it is not empty. -/
def homeomorphPermutohedron (f : X.vertex ⟶ Y.vertex) :
    (X ⟶ Y) ≃ₜ permutohedron (dropped X.vertex Y.vertex) where
  toFun g := g.2
  invFun p := cubeHom f p
  left_inv _ := cubeHom_ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := Continuous.prodMk_right _

/-- The nonempty spaces of morphisms of the cube flow category are simply connected. -/
theorem simplyConnectedSpace_hom (f : X.vertex ⟶ Y.vertex) : SimplyConnectedSpace (X ⟶ Y) := by
  have := (convex_permutohedron (dropped X.vertex Y.vertex)).contractibleSpace
    ⟨_, KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩
  have := (homeomorphPermutohedron f).contractibleSpace
  infer_instance

/-- The nonempty spaces of morphisms of the cube flow category are locally path-connected. -/
theorem locallyPathConnectedSpace_hom (f : X.vertex ⟶ Y.vertex) :
    LocallyPathConnectedSpace (X ⟶ Y) :=
  have := (convex_permutohedron (dropped X.vertex Y.vertex)).locallyPathConnectedSpace
  (homeomorphPermutohedron f).isOpenEmbedding.locallyPathConnectedSpace

/-- The morphism of the cube flow category at the centre of a permutohedron. -/
noncomputable def cubeCenter (f : X.vertex ⟶ Y.vertex) : X ⟶ Y :=
  cubeHom f ⟨_, KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩

/-- Objects of the cube flow category over the same vertex are equal. -/
theorem cube_ext (h : X.vertex = Y.vertex) : X = Y := by
  obtain ⟨v, a⟩ := X
  obtain ⟨w, b⟩ := Y
  obtain rfl : v = w := h
  rfl

end Cube

variable {C : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)]

/-- A functor from a topological category to the cube flow category is a cubical cover if it covers
the spaces of morphisms and if factorisations lift: a morphism is in exactly one way a composite
through an object over a vertex of the cube if its image is a composite through this vertex. -/
structure IsCubicalCover (𝓕 : C ⥤ CubeFlowCategory.{u} n) : Prop where
  /-- The spaces of morphisms are covered. -/
  isCoveringMap : ∀ x y : C, IsCoveringMap fun f : x ⟶ y => 𝓕.map f
  /-- Factorisations lift. -/
  exists_comp : ∀ {x y : C} (f : x ⟶ y) {w : CubeFlowCategory.{u} n} (g : 𝓕.obj x ⟶ w)
    (h : w ⟶ 𝓕.obj y), g ≫ h = 𝓕.map f →
      ∃ (z : C) (k : x ⟶ z) (l : z ⟶ y), 𝓕.obj z = w ∧ k ≫ l = f
  /-- The lifts are unique. -/
  comp_inj : ∀ {x y z w : C} (k : x ⟶ z) (l : z ⟶ y) (k' : x ⟶ w) (l' : w ⟶ y),
    𝓕.obj z = 𝓕.obj w → k ≫ l = k' ≫ l' →
      (⟨z, k, l⟩ : Σ z : C, (x ⟶ z) × (z ⟶ y)) = ⟨w, k', l'⟩

namespace IsCubicalCover

variable {𝓕 : C ⥤ CubeFlowCategory.{u} n} (h : IsCubicalCover 𝓕) {x y : C}

include h

/-- Through every morphism goes a section of the cover, and its image is the component of the
morphism. -/
theorem exists_section (f : x ⟶ y) : ∃ σ : C(𝓕.obj x ⟶ 𝓕.obj y, x ⟶ y), σ (𝓕.map f) = f ∧
    (∀ g, 𝓕.map (σ g) = g) ∧ Set.range σ = connectedComponent f ∧ IsOpen (connectedComponent f) :=
  have := simplyConnectedSpace_hom (𝓕.map f).1.1
  have := locallyPathConnectedSpace_hom (𝓕.map f).1.1
  ResolutionFlow.exists_section (h.isCoveringMap x y) f

/-- Every component of a space of morphisms has a point over every point below. -/
theorem exists_joined (f : x ⟶ y) (g : 𝓕.obj x ⟶ 𝓕.obj y) :
    ∃ f' : x ⟶ y, joined C f f' ∧ 𝓕.map f' = g := by
  obtain ⟨σ, -, hσ, hr, -⟩ := h.exists_section f
  exact ⟨σ g, hr.subset ⟨g, rfl⟩, hσ g⟩

/-- Two morphisms of one component are equal if their images are. -/
theorem eq_of_joined {f f' : x ⟶ y} (hf : joined C f f') (e : 𝓕.map f = 𝓕.map f') : f = f' := by
  obtain ⟨σ, h₁, hσ, hr, -⟩ := h.exists_section f
  obtain ⟨g, rfl⟩ : f' ∈ Set.range σ := hr ▸ hf
  rw [← h₁, e, hσ]

end IsCubicalCover

end StatementNotions.ResolutionFlow
