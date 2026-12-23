/-
Incompressibility component by component.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Manifold3.Incompressible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Basic

/-!
# Incompressibility of surfaces with several components

`Manifold3.IsIncompressible` allows a surface with several components: the loop condition is that
of the whole surface, and the three excluded surfaces are excluded as components.  This file
gives the criterion for a surface all of whose components are tori, and the slices
`(X ⊕ Y) × {u}` of `(X ⊕ Y) × S¹` as models: two tori are incompressible, a torus together with a
sphere is not.

## Main statements

* `Manifold3.isIncompressible_of_forall_component_torus`: a surface whose components are tori is
  incompressible as soon as it satisfies the loop condition.
* `Manifold3.Slice.not_isConnected_sum_prod_singleton`: the slice `(X ⊕ Y) × {u}` of
  `(X ⊕ Y) × S¹` is not connected.
* `Manifold3.Slice.isLoopIncompressible_sum_prod_singleton`: it satisfies the loop condition, for
  surfaces `X` and `Y` in which contractible simple closed curves bound discs.
* `Manifold3.Slice.isIncompressible_torus_sum_torus`,
  `Manifold3.Slice.not_isIncompressible_torus_sum_sphere`: the two models.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A surface in a 3-manifold, not empty, all of whose components are tori, is incompressible as
soon as it satisfies the loop condition: a torus is none of the excluded surfaces. -/
theorem isIncompressible_of_forall_component_torus (hR : IsSurfaceIn S) (hne : S.Nonempty)
    (h : ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ Circle × Circle))
    (hl : IsLoopIncompressible S) : IsIncompressible S := by
  refine isIncompressible_iff.2 ⟨hR, hne, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hl⟩ <;>
    obtain ⟨e⟩ := h x hx
  · exact not_nonempty_torus_homeomorph_sphere e
  · exact not_exists_antipodal_quotient_of_homeomorph_prod_circle e
  · refine fun hd => not_nonempty_homeomorph_closedBall_of_not_log
      (F := fun a => ((e a).2 : ℂ)) ?_ (fun a => Circle.coe_ne_zero _)
      (not_exists_log_of_circle (c := fun z => e.symm (1, z)) ?_ fun z => ?_) hd.1
    · exact continuous_subtype_val.comp (continuous_snd.comp e.continuous)
    · exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)
    · rw [e.apply_symm_apply]

section Slice

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (u : Circle)

/-- The slice `(X ⊕ Y) × {u}` over a disjoint sum of two nonempty spaces is not connected. -/
theorem Slice.not_isConnected_sum_prod_singleton [Nonempty X] [Nonempty Y] :
    ¬ IsConnected ((univ : Set (X ⊕ Y)) ×ˢ ({u} : Set Circle)) := by
  intro hc
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hinl : IsClopen (range (Sum.inl : X → X ⊕ Y)) := ⟨isClosed_range_inl, isOpen_range_inl⟩
  have hclopen : IsClopen (Prod.fst ⁻¹' range (Sum.inl : X → X ⊕ Y) : Set ((X ⊕ Y) × Circle)) :=
    hinl.preimage continuous_fst
  have hsub := hc.isPreconnected.subset_isClopen hclopen
    ⟨(Sum.inl x, u), ⟨mem_univ _, rfl⟩, ⟨x, rfl⟩⟩
  have hy : ((Sum.inr y, u) : (X ⊕ Y) × Circle) ∈ (univ : Set (X ⊕ Y)) ×ˢ ({u} : Set Circle) :=
    ⟨mem_univ _, rfl⟩
  obtain ⟨a, ha⟩ := hsub hy
  exact absurd ha (by simp)

/-- The slice `(X ⊕ Y) × {u}` over a disjoint sum of two spaces in which contractible simple
closed curves bound discs satisfies the loop condition in `(X ⊕ Y) × S¹`. -/
theorem Slice.isLoopIncompressible_sum_prod_singleton
    (hX : ∀ C : Set X, Surface.IsContractibleCurve C → Surface.BoundsDisk C)
    (hY : ∀ C : Set Y, Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    IsLoopIncompressible ((univ : Set (X ⊕ Y)) ×ˢ ({u} : Set Circle)) :=
  (Slice.isLoopContractible_univ_prod_singleton (X ⊕ Y) u).isLoopIncompressible
    fun _ hC => hC.boundsDisk_of_homeomorph
      ((Slice.prodSingletonHomeomorph (X ⊕ Y) u univ).trans (Homeomorph.Set.univ _))
      fun _ hD => hD.boundsDisk_sum hX hY

/-- Two tori, one in each of two copies of the 3-torus, form an incompressible surface. -/
theorem Slice.isIncompressible_torus_sum_torus :
    IsIncompressible
      ((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({u} : Set Circle)) := by
  have hX := exists_chart_sum exists_chart_torus_plane exists_chart_torus_plane
  refine isIncompressible_of_forall_component_torus
    (IsSurfaceIn.of_isProperSubmanifold (TopManifold.isTopologicalManifold_prod_circle hX)
      (isProperSubmanifold_slice hX u)) ⟨(Sum.inl (1, 1), u), mem_univ _, rfl⟩ ?_
    (Slice.isLoopIncompressible_sum_prod_singleton _ _ u (fun _ h => h.boundsDisk_torus)
      fun _ h => h.boundsDisk_torus)
  rintro ⟨x, w⟩ ⟨-, rfl : w = u⟩
  rw [Slice.connectedComponentIn_univ_prod_singleton]
  refine ⟨(Slice.prodSingletonHomeomorph _ w (connectedComponent x)).trans ?_⟩
  rcases x with a | b
  · rw [connectedComponent_inl]
    exact rangeInlHomeomorph
  · rw [connectedComponent_inr]
    exact rangeInrHomeomorph

/-- A torus in a copy of the 3-torus together with a sphere slice of `S² × S¹` is not an
incompressible surface, although it satisfies the loop condition and is none of the excluded
surfaces itself: one of its components is a sphere. -/
theorem Slice.not_isIncompressible_torus_sum_sphere :
    ¬ IsIncompressible
      ((univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
        ({u} : Set Circle)) := by
  intro h
  have := connectedSpace_sphere_two
  obtain ⟨v⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  have h2 := h.2.2.2.2.2.1 (Sum.inr v, u) ⟨mem_univ _, rfl⟩
  rw [Slice.connectedComponentIn_univ_prod_singleton, connectedComponent_inr] at h2
  exact h2 ⟨(Slice.prodSingletonHomeomorph _ u _).trans rangeInrHomeomorph⟩

end Slice

end Manifold3
