/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Ends
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Exists
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Maps
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Morphisms
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Points

/-!
# Composites of coloured cobordisms exist

The glued ribbon graph of two coloured cobordisms is that of a composite: it has base points, a
class of maps and a colouring that restrict to those of both.

## Main results

* `Supplements.GraphHQFT.exists_colouredComposite`: composites exist.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}

namespace GluedStrata

variable (D : GluedStrata P R)

/-- The glued graph ends in the incoming surface where the first graph does. -/
theorem mem_support_source (m : L.M) :
    D.gluing.j₀ (P.source.toFun m) ∈ D.graph.support ↔ P.source.toFun m ∈ P.graph.support := by
  refine ⟨fun h => ?_, fun h => D.image_support_subset₀ ⟨_, h, rfl⟩⟩
  rw [D.support_eq] at h
  rcases h with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | h
  · exact D.gluing.isClosedEmbedding₀.injective e ▸ hv
  · obtain ⟨m', e', -⟩ := exists_target_eq D.gluing e.symm
    exact (P.disjoint_range.ne_of_mem ⟨m, rfl⟩ ⟨m', rfl⟩ e'.symm).elim
  · obtain ⟨a, q, hq, e⟩ := mem_iUnion.1 h
    refine (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      ((D.graph.isThick_coupon (D.inserted a)).mem_interior (RibbonGraph.square_subset hq)) ?_).elim
    exact e ▸ D.bare.range_union.subset (.inl ⟨_, (D.gluing.incl₀_comp _).symm⟩)

/-- The glued graph ends in the outgoing surface where the second graph does. -/
theorem mem_support_target (m : N.M) :
    D.gluing.j₁ (R.target.toFun m) ∈ D.graph.support ↔ R.target.toFun m ∈ R.graph.support := by
  refine ⟨fun h => ?_, fun h => D.image_support_subset₁ ⟨_, h, rfl⟩⟩
  rw [D.support_eq] at h
  rcases h with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | h
  · obtain ⟨m', -, e'⟩ := exists_target_eq D.gluing e
    exact (R.disjoint_range.ne_of_mem ⟨m', rfl⟩ ⟨m, rfl⟩ e').elim
  · exact D.gluing.isClosedEmbedding₁.injective e ▸ hv
  · obtain ⟨a, q, hq, e⟩ := mem_iUnion.1 h
    refine (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      ((D.graph.isThick_coupon (D.inserted a)).mem_interior (RibbonGraph.square_subset hq)) ?_).elim
    exact e ▸ D.bare.range_union.subset (.inr ⟨_, (D.gluing.incl₁_comp _).symm⟩)

end GluedStrata

/-- **Glued graphs are composites.** -/
theorem GluedGraph.exists_composite (D : GluedGraph P R) :
    ∃ (Q : ColouredCobordism L N) (K : P.Composite R Q), K.strata = D.toGluedStrata := by
  obtain ⟨g₀, g₁, hg⟩ := exists_matchingReps P R
  obtain ⟨h, h₀, h₁⟩ := D.exists_map hg
  obtain ⟨p, hp, hp₁, hp₂⟩ := D.exists_points
  have hb : ∀ q : ↥D.graph.supportᶜ, q.1 ∈ boundaryPoints D.bare.toCobordism ∪
      (D.gluing.j₀ '' P.points ∪ D.gluing.j₁ '' R.points ∪ p) → h q = x := by
    have key₀ : ∀ v ∈ boundaryPoints P.space ∪ P.points, ∀ q : ↥D.graph.supportᶜ,
        D.gluing.j₀ v = q.1 → h q = x := fun v hv q e =>
      have hv' : v ∉ P.graph.support := fun h => q.2 (e ▸ D.image_support_subset₀ ⟨v, h, rfl⟩)
      (h₀ ⟨v, hv'⟩ q e.symm).trans (g₀.1.2 ⟨v, hv'⟩ hv)
    have key₁ : ∀ v ∈ boundaryPoints R.space ∪ R.points, ∀ q : ↥D.graph.supportᶜ,
        D.gluing.j₁ v = q.1 → h q = x := fun v hv q e =>
      have hv' : v ∉ R.graph.support := fun h => q.2 (e ▸ D.image_support_subset₁ ⟨v, h, rfl⟩)
      (h₁ ⟨v, hv'⟩ q e.symm).trans (g₁.1.2 ⟨v, hv'⟩ hv)
    rintro q (hq | (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | hq)
    · rcases ColouredXGraph.boundaryPoints_subset_of_gluing D.gluing hq with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      exacts [key₀ v (.inl hv) q e, key₁ v (.inl hv) q e]
    · exact key₀ v (.inr hv) q e
    · exact key₁ v (.inr hv) q e
    · obtain ⟨m, hm, e⟩ := hp hq
      exact key₀ _ (.inl (P.target.toFun_mem_boundaryPoints hm)) q e
  let Q : GGraph X x :=
    { space := D.bare.toCobordism
      graph := D.graph
      points := D.gluing.j₀ '' P.points ∪ D.gluing.j₁ '' R.points ∪ p
      point_mem := hp₁
      existsUnique_point := hp₂
      mapClass := .mk ⟨h, hb⟩ }
  let g : Q.mapClass.Rep := ⟨⟨h, hb⟩, rfl⟩
  have F₀ : GGraph.IsPart (Q := Q) g₀ g D.gluing.j₀ D.arc₀ D.coupon₀ :=
    ⟨D.isCarried₀.1, D.isCarried₀.2.1, D.isCarried₀.2.2, h₀⟩
  have F₁ : GGraph.IsPart (Q := Q) g₁ g D.gluing.j₁ D.arc₁ D.coupon₁ :=
    ⟨D.isCarried₁.1, D.isCarried₁.2.1, D.isCarried₁.2.2, h₁⟩
  obtain ⟨u, E₀, E₁, H⟩ := exists_colouring P.target R.source F₀ F₁
    (fun a => (D.isInserted a).legs_bottom) (fun a => (D.isInserted a).legs_top) D.bijective_arc
    D.bijective_coupon
  let Q' : ColouredXGraph S φ := { Q with colouring := u }
  let part₀ : P.toColouredXGraph.Part Q' g D.gluing.j₀ :=
    { isClosedEmbedding := D.gluing.isClosedEmbedding₀
      contMDiff := D.gluing.contMDiff₀
      isPreserving := D.gluing.isPreserving₀
      keepsBoundary := keepsBoundary_gluing₀ D.gluing
      mapsTo_points := fun p hp => .inl (.inl ⟨p, hp, rfl⟩)
      map := g₀
      arc := D.arc₀
      coupon := D.coupon₀
      isPart := F₀
      colourIso := E₀.iso
      colourIso_detour := E₀.iso_detour
      colourIso_detour' := E₀.iso_detour'
      hom_eq := E₀.hom_comp }
  let part₁ : R.toColouredXGraph.Part Q' g D.gluing.j₁ :=
    { isClosedEmbedding := D.gluing.isClosedEmbedding₁
      contMDiff := D.gluing.contMDiff₁
      isPreserving := D.gluing.isPreserving₁
      keepsBoundary := keepsBoundary_gluing₁ D.gluing
      mapsTo_points := fun p hp => .inl (.inr ⟨p, hp, rfl⟩)
      map := g₁
      arc := D.arc₁
      coupon := D.coupon₁
      isPart := F₁
      colourIso := E₁.iso
      colourIso_detour := E₁.iso_detour
      colourIso_detour' := E₁.iso_detour'
      hom_eq := E₁.hom_comp }
  obtain ⟨s, -, hs⟩ := exists_endIso_of_part part₀ P.source D.gluing.base₀.toDiffeomorph
    D.gluing.base₀.isPreserving D.gluing.base₀.image_basepoints
    (fun m => (D.gluing.incl₀_comp m).symm) D.mem_support_source
  obtain ⟨t, -, ht⟩ := exists_endIso_of_part part₁ R.target D.gluing.base₁.toDiffeomorph
    D.gluing.base₁.isPreserving D.gluing.base₁.image_basepoints
    (fun m => (D.gluing.incl₁_comp m).symm) D.mem_support_target
  exact ⟨⟨Q', s, t⟩, {
    toManifoldGluing := D.gluing
    gluedMap := g
    part₀ := part₀
    part₁ := part₁
    map_eq := D.map_eq hg
    junction := fun a =>
      { coupon := D.inserted a
        coupon_mid := (D.isInserted a).coupon_mid
        legs_bottom := (D.isInserted a).legs_bottom
        legs_top := (D.isInserted a).legs_top
        bottom_eq := (D.isInserted a).bottom_eq
        top_eq := (D.isInserted a).top_eq
        hom_eq := fun γ _ γ₀ h₀ _ γ₁ h₁ _ ρ b hb₀ hb₁ => H a ρ γ γ₀ h₀ γ₁ h₁ b hb₀ hb₁ }
    bijective_arc := D.bijective_arc
    bijective_coupon := D.bijective_coupon
    points_eq := ⟨p, hp, rfl⟩
    source_eq := hs
    target_eq := ht }, rfl⟩

/-- **Composites exist**: two coloured cobordisms `P` from `L` to `M` and `R` from `M` to `N` have a
composite, in which no inserted coupon contains a base point of `M`. -/
theorem exists_colouredComposite (P : ColouredCobordism L M) (R : ColouredCobordism M N) :
    ∃ (Q : ColouredCobordism L N) (K : P.Composite R Q),
      ∀ m ∈ M.basepoints, K.j₀ (P.target.toFun m) ∉ Q.graph.support := by
  obtain ⟨D⟩ := nonempty_gluedGraph (P := P) (R := R)
  obtain ⟨Q, K, h⟩ := D.exists_composite
  have hD := D.notMem_basepoints
  rw [← h] at hD
  exact ⟨Q, K, hD⟩

end Supplements.GraphHQFT

end
