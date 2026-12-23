import Canon.Lemmas.Port.Manifold.ConnectedComponents
import Canon.Lemmas.Port.Manifold.Pants.Morse
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Canon.Lemmas.Port.TQFT.Surface.EulerChar
import Canon.Lemmas.Port.TQFT.Surface.PantsEuler
import Canon.Lemmas.Port.TQFT.Surface.PieceOperator
import Canon.Lemmas.Port.Notions.TQFT.LabelledTensor

/-!
# The components of a surface bordism with their ends and genera

Each component of a bordism of closed one-manifolds has its incoming and outgoing circles and a
genus, read off its Euler characteristic. Gluing merges the components joined by circles of the
middle manifold and adds to the genus the number of those circles less that of the components,
plus one.

## Main definitions

* `Bordism.inComponent`, `Bordism.outComponent`: the component of an end.
* `Bordism.IsComponentGenus W g`: `g` gives the genera of the components.

## Main results

* `Bordism.exists_equiv_cylinder`, `Bordism.isComponentGenus_models`: the elementary bordisms.
* `Bordism.exists_equiv_of_isEquivalent`, `Bordism.exists_equiv_sum`,
  `Bordism.exists_isComponentGenus_comp`: equivalence, disjoint union and gluing.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Port.Bordism

variable {X Y Z X' Y' : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- The collared surface model is locally connected. -/
theorem locallyConnectedSpace_collarModel :
    LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :=
  have : LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.isLinear
      0).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 1) :=
    inferInstanceAs (LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0})
  inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1))

instance surfaceLocallyConnectedSpace : LocallyConnectedSpace W.carrier :=
  have := locallyConnectedSpace_collarModel
  ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) W.carrier

instance surfaceFiniteComponents : Finite (ConnectedComponents W.carrier) :=
  finite_connectedComponents W.carrier

/-- The incoming zero section. -/
def inSection : C(X.carrier, W.carrier) :=
  ⟨fun x ↦ W.inCollar (x, 0),
    W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The outgoing zero section. -/
def outSection : C(Y.carrier, W.carrier) :=
  ⟨fun y ↦ W.outCollar (y, 0),
    W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The component of the bordism at a component of the incoming end. -/
def inComponent : ConnectedComponents X.carrier → ConnectedComponents W.carrier :=
  W.inSection.continuous.connectedComponentsMap

/-- The component of the bordism at a component of the outgoing end. -/
def outComponent : ConnectedComponents Y.carrier → ConnectedComponents W.carrier :=
  W.outSection.continuous.connectedComponentsMap

section Spaces

variable {M : Type} [TopologicalSpace M]

/-- A set of components is clopen. -/
theorem isClopen_components [LocallyConnectedSpace M] (s : Set (ConnectedComponents M)) :
    IsClopen (ConnectedComponents.mk ⁻¹' s : Set M) :=
  have : DiscreteTopology (ConnectedComponents M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ ↦ isOpen_connectedComponent
  (isClopen_discrete s).preimage ConnectedComponents.continuous_coe

end Spaces

/-! ### Gluing -/

/-- The component of a glued bordism that holds a component of one of the two parts. -/
def compComponent (V : Bordism Y Z) :
    ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier →
      ConnectedComponents (W.comp V).carrier :=
  Sum.elim (W.gluing V).continuous_inl.connectedComponentsMap
    (W.gluing V).continuous_inr.connectedComponentsMap

/-- The points of a glued bordism in components of the parts with a property. -/
def componentsSet (V : Bordism Y Z)
    (S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop) :
    Set (W.gluing V).Space :=
  (W.gluing V).inl '' (ConnectedComponents.mk ⁻¹' {c | S (.inl c)}) ∪
    (W.gluing V).inr '' (ConnectedComponents.mk ⁻¹' {c | S (.inr c)})

/-- These points form a closed set. -/
theorem isClosed_componentsSet (V : Bordism Y Z)
    (S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop) :
    IsClosed (W.componentsSet V S) :=
  have : T2Space (W.gluing V).Space := inferInstanceAs (T2Space (W.comp V).carrier)
  (((isClopen_components _).isClosed.isCompact.image (W.gluing V).continuous_inl).isClosed).union
    (((isClopen_components _).isClosed.isCompact.image (W.gluing V).continuous_inr).isClosed)

/-- A property which agrees across the middle circles is that of a point. -/
theorem mem_componentsSet_iff (V : Bordism Y Z)
    {S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop}
    (hS : ∀ s, S (.inl (W.outComponent s)) ↔ S (.inr (V.inComponent s))) :
    (∀ w : W.carrier, (W.gluing V).inl w ∈ W.componentsSet V S ↔
      S (.inl (ConnectedComponents.mk w))) ∧
    ∀ v : V.carrier, (W.gluing V).inr v ∈ W.componentsSet V S ↔
      S (.inr (ConnectedComponents.mk v)) := by
  have hcompat : ∀ w v, (W.gluing V).inl w = (W.gluing V).inr v →
      (S (.inl (ConnectedComponents.mk w)) ↔ S (.inr (ConnectedComponents.mk v))) := fun w v h ↦ by
    obtain ⟨y, rfl, rfl⟩ := (W.gluing V).inl_eq_inr_iff.1 h
    exact hS (ConnectedComponents.mk y)
  refine ⟨fun w ↦ ⟨?_, fun h ↦ .inl ⟨w, h, rfl⟩⟩, fun v ↦ ⟨?_, fun h ↦ .inr ⟨v, h, rfl⟩⟩⟩
  · rintro (⟨w', h, he⟩ | ⟨v, h, he⟩)
    · exact (W.gluing V).inl_injective he ▸ h
    · exact (hcompat w v he.symm).2 h
  · rintro (⟨w, h, he⟩ | ⟨v', h, he⟩)
    · exact (hcompat w v he).1 h
    · exact (W.gluing V).inr_injective he ▸ h

/-- Components of the parts in one component of the glued bordism are chained by middle circles. -/
theorem compComponent_minimal (V : Bordism Y Z)
    (S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop)
    (hS : ∀ s, S (.inl (W.outComponent s)) ↔ S (.inr (V.inComponent s))) ⦃z z'⦄
    (hzz : W.compComponent V z = W.compComponent V z') (hz : S z) : S z' := by
  obtain ⟨hl, hr⟩ := W.mem_componentsSet_iff V hS
  obtain ⟨hl', hr'⟩ := W.mem_componentsSet_iff V (S := fun z ↦ ¬ S z) fun s ↦ not_congr (hS s)
  have hclopen : IsClopen (W.componentsSet V S) := by
    refine ⟨W.isClosed_componentsSet V S, ?_⟩
    rw [show W.componentsSet V S = (W.componentsSet V fun z ↦ ¬ S z)ᶜ from Set.ext fun p ↦ ?_]
    · exact (W.isClosed_componentsSet V _).isOpen_compl
    rcases (W.gluing V).exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · rw [mem_compl_iff, hl', hl, not_not]
    · rw [mem_compl_iff, hr', hr, not_not]
  have hiff : ∀ z, ∃ p, W.compComponent V z = ConnectedComponents.mk p ∧
      (p ∈ W.componentsSet V S ↔ S z) := fun z ↦ by
    rcases z with z | z <;> obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe z
    exacts [⟨_, rfl, hl w⟩, ⟨_, rfl, hr w⟩]
  obtain ⟨p, hp, hpS⟩ := hiff z
  obtain ⟨p', hp', hpS'⟩ := hiff z'
  exact hpS'.1 (hclopen.connectedComponent_subset (hpS.2 hz)
    (ConnectedComponents.coe_eq_coe'.1 ((hp.symm.trans hzz).trans hp').symm))

end Port.Bordism

end
