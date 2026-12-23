/-
Collapses of oriented manifolds which are diffeomorphisms off the collapsed pieces.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.Collapse
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Smooth collapses

A stabilisation of an oriented manifold `M` is used only through a map `c : X → M` which collapses
finitely many compact pieces of the interior to points and is an orientation-preserving
diffeomorphism elsewhere.  For the stabilisations by surgery on circles, and for blow-ups, the
pieces are the cores of plumbed pairs of spheres and exceptional spheres.

## Main definition

* `TopologicalFour.HCobordism.IsSmoothCollapse o o' C c`: such a map.

## Main results

* `TopologicalFour.HCobordism.IsCollapse.comp`: a collapse followed by a collapse.
* `TopologicalFour.HCobordism.IsSmoothCollapse.image_boundary`: boundary goes onto boundary.
-/

open Function Set Topology
open scoped Manifold ContDiff

namespace TopologicalFour.HCobordism

section Topology

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {ι κ : Type*}

/-- A collapse followed by a collapse collapses the preimages of the pieces of the second and the
pieces of the first. -/
theorem IsCollapse.comp {D : κ → Set W} {d : W → X} {C : ι → Set X} {c : X → Y}
    (hd : IsCollapse D d) (hc : IsCollapse C c) :
    IsCollapse (Sum.elim (fun i => d ⁻¹' C i) D) (c ∘ d) where
  continuous := hc.continuous.comp hd.continuous
  surjective := hc.surjective.comp hd.surjective
  eq_iff w w' := by
    rw [comp_apply, comp_apply, hc.eq_iff, hd.eq_iff]
    constructor
    · rintro ((rfl | ⟨j, hj, hj'⟩) | ⟨i, hi, hi'⟩)
      exacts [Or.inl rfl, Or.inr ⟨.inr j, hj, hj'⟩, Or.inr ⟨.inl i, hi, hi'⟩]
    · rintro (rfl | ⟨i | j, hi, hi'⟩)
      exacts [Or.inl (Or.inl rfl), Or.inr ⟨i, hi, hi'⟩, Or.inl (Or.inr ⟨j, hi, hi'⟩)]

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M] {ι : Type*}

/-- The map `c : X → M` collapses the pieces `C i`, compact subsets of the interior, to interior
points and is an orientation-preserving local diffeomorphism off them. -/
structure IsSmoothCollapse (o : Manifold.Orientation I X) (o' : Manifold.Orientation J M)
    (C : ι → Set X) (c : X → M) : Prop extends IsCollapse C c where
  /-- The pieces are compact. -/
  isCompact : ∀ i, IsCompact (C i)
  /-- The pieces lie in the interior. -/
  isInteriorPoint : ∀ i, ∀ x ∈ C i, I.IsInteriorPoint x
  /-- The pieces go to interior points. -/
  isInteriorPoint_apply : ∀ i, ∀ x ∈ C i, J.IsInteriorPoint (c x)
  /-- Off the pieces the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∉ ⋃ i, C i, IsLocalDiffeomorphAt I J ∞ c x
  /-- Off the pieces the map preserves the orientations. -/
  preservesAt : ∀ x ∉ ⋃ i, C i, o.PreservesAt o' c x

variable {o : Manifold.Orientation I X} {o' : Manifold.Orientation J M} {C : ι → Set X} {c : X → M}

/-- Boundary points go to boundary points and interior points to interior points. -/
theorem IsSmoothCollapse.isInteriorPoint_iff (h : IsSmoothCollapse o o' C c) (x : X) :
    J.IsInteriorPoint (c x) ↔ I.IsInteriorPoint x := by
  by_cases hx : x ∈ ⋃ i, C i
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact iff_of_true (h.isInteriorPoint_apply i x hi) (h.isInteriorPoint i x hi)
  · exact ((h.isLocalDiffeomorphAt x hx).isInteriorPoint_iff (by simp)).symm

/-- The boundary of the collapsed manifold is the image of the boundary. -/
theorem IsSmoothCollapse.image_boundary (h : IsSmoothCollapse o o' C c) :
    c '' I.boundary X = J.boundary M := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  refine ⟨?_, fun hy => ⟨x, ?_, rfl⟩⟩
  · rintro ⟨x', hx', e⟩
    refine (J.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_
    exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx' ((h.isInteriorPoint_iff x').1 (e ▸ hi))
  · exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi =>
      (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hy ((h.isInteriorPoint_iff x).2 hi)

end TopologicalFour.HCobordism
