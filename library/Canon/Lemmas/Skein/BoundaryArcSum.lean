/-
Boundary arcs of a disjoint union of surfaces.
-/
import Canon.Skein.BoundaryArcSurface
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Boundary arcs of a disjoint union of surfaces

The disjoint union `S ⊕ S'` of two oriented surfaces carries the orientation
`Manifold.Orientation.sum`.  A boundary arc of a summand (`Skein.IsBoundaryArc`), followed by
the inclusion of the summand, is a boundary arc of the union, and the disjoint union
`Sum.map f g` of two maps sends an arc of a summand into an arc of the corresponding summand
(`Skein.SendsInto`) exactly when the map of this summand does.

## Main statements

* `Skein.IsBoundaryArc.inl`, `Skein.IsBoundaryArc.inr`: a boundary arc of a summand is a
  boundary arc of the disjoint union.
* `Skein.sendsInto_sumMap_inl_iff`, `Skein.sendsInto_sumMap_inr_iff`: `Sum.map f g` sends an arc
  of the left summand into an arc of the left summand exactly when `f` does, and likewise on
  the right.
* `Skein.not_sendsInto_sumMap_inl_inr`, `Skein.not_sendsInto_sumMap_inr_inl`: `Sum.map f g`
  sends no arc of a summand into an arc of the other summand.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein

section Arc

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']

/-- An orientation-preserving chart of the left summand at a boundary point is one of the
disjoint union. -/
theorem IsOrientedHalfDisc.inl {o : Manifold.Orientation (𝓡∂ 2) S}
    (o' : Manifold.Orientation (𝓡∂ 2) S') {ψ : EuclideanHalfSpace 2 → S}
    (h : IsOrientedHalfDisc o ψ) : IsOrientedHalfDisc (o.sum o') (Sum.inl ∘ ψ) := by
  refine ⟨ContMDiff.inl.comp h.1, (Manifold.Orientation.preserves_inl_comp_iff o o' _ ψ).2 h.2.1,
    Sum.inl_injective.comp_injOn h.2.2.1, fun x => ?_⟩
  rw [← h.2.2.2 x, ModelWithCorners.boundary_disjointUnion]
  simp

/-- An orientation-preserving chart of the right summand at a boundary point is one of the
disjoint union. -/
theorem IsOrientedHalfDisc.inr (o : Manifold.Orientation (𝓡∂ 2) S)
    {o' : Manifold.Orientation (𝓡∂ 2) S'} {ψ : EuclideanHalfSpace 2 → S'}
    (h : IsOrientedHalfDisc o' ψ) : IsOrientedHalfDisc (o.sum o') (Sum.inr ∘ ψ) := by
  refine ⟨ContMDiff.inr.comp h.1, (Manifold.Orientation.preserves_inr_comp_iff o o' _ ψ).2 h.2.1,
    Sum.inr_injective.comp_injOn h.2.2.1, fun x => ?_⟩
  rw [← h.2.2.2 x, ModelWithCorners.boundary_disjointUnion]
  simp

/-- A boundary arc of the left summand is a boundary arc of the disjoint union. -/
theorem IsBoundaryArc.inl {o : Manifold.Orientation (𝓡∂ 2) S}
    (o' : Manifold.Orientation (𝓡∂ 2) S') {a : unitInterval → S} (h : IsBoundaryArc o a) :
    IsBoundaryArc (o.sum o') (Sum.inl ∘ a) := by
  refine ⟨fun t₀ => ?_, Topology.IsEmbedding.inl.comp h.2⟩
  obtain ⟨ψ, g, hψ, hg, hg', e⟩ := h.1 t₀
  exact ⟨Sum.inl ∘ ψ, g, hψ.inl o', hg, hg', e.mono fun t ht => congrArg Sum.inl ht⟩

/-- A boundary arc of the right summand is a boundary arc of the disjoint union. -/
theorem IsBoundaryArc.inr (o : Manifold.Orientation (𝓡∂ 2) S)
    {o' : Manifold.Orientation (𝓡∂ 2) S'} {a : unitInterval → S'} (h : IsBoundaryArc o' a) :
    IsBoundaryArc (o.sum o') (Sum.inr ∘ a) := by
  refine ⟨fun t₀ => ?_, Topology.IsEmbedding.inr.comp h.2⟩
  obtain ⟨ψ, g, hψ, hg, hg', e⟩ := h.1 t₀
  exact ⟨Sum.inr ∘ ψ, g, hψ.inr o, hg, hg', e.mono fun t ht => congrArg Sum.inr ht⟩

end Arc

section SendsInto

variable {S S' T T' : Type*} {f : S → S'} {g : T → T'}

/-- The disjoint union of two maps sends an arc of the left summand into an arc of the left
summand exactly when the first map sends the one into the other. -/
theorem sendsInto_sumMap_inl_iff {a : unitInterval → S} {b : unitInterval → S'} :
    SendsInto (Sum.map f g) (Sum.inl ∘ a) (Sum.inl ∘ b) ↔ SendsInto f a b := by
  simp only [SendsInto, Function.comp_apply, Sum.map_inl, Sum.inl.injEq]

/-- The disjoint union of two maps sends an arc of the right summand into an arc of the right
summand exactly when the second map sends the one into the other. -/
theorem sendsInto_sumMap_inr_iff {a : unitInterval → T} {b : unitInterval → T'} :
    SendsInto (Sum.map f g) (Sum.inr ∘ a) (Sum.inr ∘ b) ↔ SendsInto g a b := by
  simp only [SendsInto, Function.comp_apply, Sum.map_inr, Sum.inr.injEq]

/-- The disjoint union of two maps sends no arc of the left summand into an arc of the right
summand. -/
theorem not_sendsInto_sumMap_inl_inr {a : unitInterval → S} {b : unitInterval → T'} :
    ¬ SendsInto (Sum.map f g) (Sum.inl ∘ a) (Sum.inr ∘ b) := by
  rintro ⟨φ, -, -, h⟩
  obtain ⟨t', -, e⟩ := h 0
  exact Sum.inl_ne_inr e

/-- The disjoint union of two maps sends no arc of the right summand into an arc of the left
summand. -/
theorem not_sendsInto_sumMap_inr_inl {a : unitInterval → T} {b : unitInterval → S'} :
    ¬ SendsInto (Sum.map f g) (Sum.inr ∘ a) (Sum.inl ∘ b) := by
  rintro ⟨φ, -, -, h⟩
  obtain ⟨t', -, e⟩ := h 0
  exact Sum.inr_ne_inl e

/-- An arc of the left summand of a disjoint union is not an arc of the right summand. -/
theorem inl_comp_ne_inr_comp {a : unitInterval → S} {b : unitInterval → T} :
    (Sum.inl ∘ a : unitInterval → S ⊕ T) ≠ Sum.inr ∘ b :=
  fun e => Sum.inl_ne_inr (congrFun e 0)

/-- Two arcs of the left summand are equal if they are equal in the disjoint union. -/
theorem inl_comp_inj {a b : unitInterval → S} :
    (Sum.inl ∘ a : unitInterval → S ⊕ T) = Sum.inl ∘ b ↔ a = b :=
  Sum.inl_injective.comp_left.eq_iff

/-- Two arcs of the right summand are equal if they are equal in the disjoint union. -/
theorem inr_comp_inj {a b : unitInterval → T} :
    (Sum.inr ∘ a : unitInterval → S ⊕ T) = Sum.inr ∘ b ↔ a = b :=
  Sum.inr_injective.comp_left.eq_iff

end SendsInto

end Skein
