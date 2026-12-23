/-
The bordisms of a class of spacetimes as spaces: their ends and the pieces of a gluing.
-/
import Canon.FurtherNotions.LocalFields.SpacetimeClass
import Canon.Bordism.Unoriented.Ends

/-!
# The spaces of a class of spacetimes

The boundaries of a bordism in a class of spacetimes lie in its spacetime, and when a bordism is
glued from two others their spacetimes are closed subspaces of its own, which meet in the closed
manifold between them.

## Main definitions

In the namespace `FurtherNotions.SpacetimeClass`:

* `inEnd X` and `outEnd X`: the inclusions of the two boundaries into the spacetime of a bordism.
* `leftMap g` and `rightMap g`: the inclusions of the spacetimes of the two pieces of a gluing.
-/

open Topology
open scoped Manifold ContDiff

universe w

noncomputable section

namespace FurtherNotions.SpacetimeClass

variable {m : ℕ} (𝒢 : SpacetimeClass.{w} m)

instance (X : 𝒢.Spacetime) : TopologicalSpace (𝒢.carrier X) := 𝒢.topologicalSpace X

instance (X : 𝒢.Spacetime) : T2Space (𝒢.carrier X) := 𝒢.t2Space X

instance (X : 𝒢.Spacetime) : ChartedSpace (EuclideanHalfSpace (m + 1)) (𝒢.carrier X) :=
  𝒢.chartedSpace X

variable {𝒢} {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
  {Z : 𝒢.Bordism Y₀ Y₂}

/-- The manifold under a bordism and the manifold of its spacetime are homeomorphic. -/
def homeomorph (X : 𝒢.Bordism Y₀ Y₁) : (𝒢.bordism X).carrier ≃ₜ 𝒢.carrier (𝒢.spacetime X) :=
  (𝒢.diffeomorph X).toHomeomorph

instance (X : 𝒢.Bordism Y₀ Y₁) : CompactSpace (𝒢.carrier (𝒢.spacetime X)) :=
  (homeomorph X).compactSpace

/-- The inclusion of the incoming boundary into the spacetime of a bordism. -/
def inEnd (X : 𝒢.Bordism Y₀ Y₁) : C((𝒢.manifold Y₀).carrier, 𝒢.carrier (𝒢.spacetime X)) :=
  (homeomorph X : C(_, _)).comp (𝒢.bordism X).inEnd

/-- The inclusion of the outgoing boundary into the spacetime of a bordism. -/
def outEnd (X : 𝒢.Bordism Y₀ Y₁) : C((𝒢.manifold Y₁).carrier, 𝒢.carrier (𝒢.spacetime X)) :=
  (homeomorph X : C(_, _)).comp (𝒢.bordism X).outEnd

/-- The inclusion of the first piece of a gluing, between the spacetimes. -/
def leftMap (g : 𝒢.Gluing X X' Z) : C(𝒢.carrier (𝒢.spacetime X), 𝒢.carrier (𝒢.spacetime Z)) :=
  ((homeomorph Z : C(_, _)).comp ⟨𝒢.left g, (𝒢.isGluing g).continuous_left⟩).comp
    ((homeomorph X).symm : C(_, _))

/-- The inclusion of the second piece of a gluing, between the spacetimes. -/
def rightMap (g : 𝒢.Gluing X X' Z) : C(𝒢.carrier (𝒢.spacetime X'), 𝒢.carrier (𝒢.spacetime Z)) :=
  ((homeomorph Z : C(_, _)).comp ⟨𝒢.right g, (𝒢.isGluing g).continuous_right⟩).comp
    ((homeomorph X').symm : C(_, _))

/-- The first piece of a gluing is a closed subspace. -/
theorem isClosedEmbedding_leftMap (g : 𝒢.Gluing X X' Z) : IsClosedEmbedding (leftMap g) :=
  (leftMap g).continuous.isClosedEmbedding ((homeomorph Z).injective.comp
    ((𝒢.isGluing g).injective_left.comp (homeomorph X).symm.injective))

/-- The second piece of a gluing is a closed subspace. -/
theorem isClosedEmbedding_rightMap (g : 𝒢.Gluing X X' Z) : IsClosedEmbedding (rightMap g) :=
  (rightMap g).continuous.isClosedEmbedding ((homeomorph Z).injective.comp
    ((𝒢.isGluing g).injective_right.comp (homeomorph X').symm.injective))

/-- The two pieces of a gluing cover it. -/
theorem range_leftMap_union (g : 𝒢.Gluing X X' Z) :
    Set.range (leftMap g) ∪ Set.range (rightMap g) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  have h : (homeomorph Z).symm z ∈ Set.range (𝒢.left g) ∪ Set.range (𝒢.right g) :=
    (𝒢.isGluing g).range_union ▸ Set.mem_univ _
  rcases h with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨homeomorph X w, by simp [leftMap, hw]⟩
  · exact Or.inr ⟨homeomorph X' w, by simp [rightMap, hw]⟩

/-- The two pieces of a gluing meet in the closed manifold between them. -/
theorem leftMap_eq_rightMap_iff (g : 𝒢.Gluing X X' Z) {w₁ : 𝒢.carrier (𝒢.spacetime X)}
    {w₂ : 𝒢.carrier (𝒢.spacetime X')} :
    leftMap g w₁ = rightMap g w₂ ↔ ∃ y, w₁ = outEnd X y ∧ w₂ = inEnd X' y := by
  refine (homeomorph Z).injective.eq_iff.trans (((𝒢.isGluing g).eq_iff _ _).trans ?_)
  exact exists_congr fun y => and_congr (homeomorph X).symm_apply_eq (homeomorph X').symm_apply_eq

/-- The incoming boundary of a gluing is that of its first piece. -/
theorem leftMap_comp_inEnd (g : 𝒢.Gluing X X' Z) : (leftMap g).comp (inEnd X) = inEnd Z := by
  refine ContinuousMap.ext fun y => ?_
  obtain ⟨ε, hε, h⟩ := (𝒢.isGluing g).exists_inCollar
  have e := h (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)
  exact congrArg (homeomorph Z) ((congrArg (𝒢.left g) ((homeomorph X).symm_apply_apply _)).trans e)

/-- The outgoing boundary of a gluing is that of its second piece. -/
theorem rightMap_comp_outEnd (g : 𝒢.Gluing X X' Z) : (rightMap g).comp (outEnd X') = outEnd Z := by
  refine ContinuousMap.ext fun y => ?_
  obtain ⟨ε, hε, h⟩ := (𝒢.isGluing g).exists_outCollar
  have e := h (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)
  exact congrArg (homeomorph Z)
    ((congrArg (𝒢.right g) ((homeomorph X').symm_apply_apply _)).trans e)

end FurtherNotions.SpacetimeClass
