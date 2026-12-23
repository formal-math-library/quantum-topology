/-
Families of stable maps at a wall.
-/
import Canon.Lemmas.SkeinCount.Invariance.Nodal
import Canon.Lemmas.SkeinCount.StableMaps
import Canon.Lemmas.SkeinCount.Walls.Family

/-!
# Families of stable maps at a wall

Let there be a map for each parameter on a line, and one more from the parameter zero on, which
begins with a node.

## Main definitions and results

* `SkeinsOnBranes.WallFamily`: such maps.
* `SkeinsOnBranes.WallFamily.family`: the family of curves.
* `SkeinsOnBranes.WallFamily.coherence`: its coherence.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Wall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- Stable maps **at a wall**: a family over a line, and one over a half-line whose first member is
the member `0` of the former with a node. The others are embeddings transverse to the brane. -/
structure WallFamily (B : RadialBraneFamily σ IM M) (A : B.RelativeClass) where
  /-- The maps. -/
  curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap E X
  eq_of_isomorphic : ∀ q q', (curve q).Isomorphic (curve q') → q = q'
  hasCurveTopology : HasCurveTopology curve
  isCurveAt : ∀ q, (curve q).IsCurveAt B.toBraneFamily A 0
  nodes_eq_empty_iff : ∀ q, (curve q).nodes = ∅ ↔ q ≠ half 0
  isEmbedded : ∀ q ≠ Sum.inl 0, q ≠ half 0 →
    (curve q).IsEmbedded ∧ (curve q).IsTransverse B.toBraneFamily 0
  isomorphic_normalisation : (curve (Sum.inl 0)).Isomorphic (curve (half 0)).normalisation
  exists_isomorphic : ∀ (u : Curve (σ 0) (range (B.map 0))) (q : ℝ ⊕ Ici (0 : ℝ)),
    (curve q).Isomorphic u.toNodalMap.normalisation → (curve q).Isomorphic u.toNodalMap ∨
      q = Sum.inl 0 ∧ (curve (half 0)).Isomorphic u.toNodalMap
  topologicalType_inl : ∀ t,
    (curve (Sum.inl t)).topologicalType = (curve (Sum.inl 0)).topologicalType
  topologicalType_half : ∀ g,
    (curve (half g)).topologicalType = (curve (half 0)).topologicalType

namespace WallFamily

variable {B : RadialBraneFamily σ IM M} {A : B.RelativeClass} (W : WallFamily B A)

/-- The maps at a wall as a family of curves. -/
@[reducible]
def family : CurveFamily B A where
  Label := ℝ ⊕ Ici (0 : ℝ)
  curve := W.curve
  eq_of_isomorphic := W.eq_of_isomorphic
  hasCurveTopology := W.hasCurveTopology
  Param := ℝ
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli := moduli 1
  isCurveAt q := ⟨0, W.isCurveAt q⟩
  isCurveAt_time _ q _ := W.isCurveAt q

theorem map_point (q : ℝ ⊕ Ici (0 : ℝ)) : W.family.map (W.family.point q) = W.curve q :=
  W.family.map_point q

/-- **Coherence**: the map with a node is there if and only if that without it is. -/
theorem coherence (l : ℝ) (c : W.family.Point)
    (hc : (W.family.map c).IsCurveAt B.toBraneFamily A 0) :
    c ∈ W.family.point '' moduli 1 l ↔ ∃ c' ∈ W.family.point '' moduli 1 l,
      (W.family.map c').Isomorphic (W.family.map c).normalisation := by
  have h0 : half 0 ∈ moduli 1 l ↔ Sum.inl 0 ∈ moduli 1 l := by
    show 1 * max (0 : ℝ) 0 = l ↔ 0 = l
    simp
  constructor
  · rintro ⟨q, hq, rfl⟩
    by_cases hq0 : q = half 0
    · subst hq0
      refine ⟨W.family.point (Sum.inl 0), mem_image_of_mem _ (h0.1 hq), ?_⟩
      rw [map_point, map_point]
      exact W.isomorphic_normalisation
    · refine ⟨W.family.point q, mem_image_of_mem _ hq, ?_⟩
      rw [map_point]
      exact NodalMap.isomorphic_normalisation ((W.nodes_eq_empty_iff q).2 hq0)
  · rintro ⟨_, ⟨q, hq, rfl⟩, hq'⟩
    obtain ⟨s, hs⟩ := W.family.isCurveAt_map c
    have key {q : ℝ ⊕ Ici (0 : ℝ)} (h : (W.curve q).Isomorphic (W.family.map c)) :
        W.family.point q = c :=
      (W.family.existsUnique_map _ s hs).unique (W.map_point q ▸ h) (.refl _)
    obtain ⟨⟨u, hu⟩, -⟩ := hc
    rw [map_point, ← hu] at hq'
    rcases W.exists_isomorphic u q hq' with h1 | ⟨rfl, h1⟩
    · exact key (hu ▸ h1) ▸ mem_image_of_mem _ hq
    · exact key (hu ▸ h1) ▸ mem_image_of_mem _ (h0.2 hq)

end WallFamily

end SkeinsOnBranes
