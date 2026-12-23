/-
The region between a surface and the boundary of a 3-manifold lies on one side of the surface.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HalfSpaceInvariance
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.DomainImage

/-!
# The sides of a boundary-parallel surface

The product region between a surface and a part of the boundary of a 3-manifold is open in the
3-manifold, but for the surface itself, and it lies on one side of the surface: every point of the
surface is a limit of points of the region off the surface, and of points outside the region.

## Main results

* `TopManifold.mem_boundary_of_apply_mem_boundary`: an injective continuous map of manifolds of the
  same dimension carries interior points to interior points.
* `Manifold3.region_sides`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace TopManifold

variable {n : ℕ} [NeZero n] {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- A point which an injective continuous map of manifolds of the same dimension carries to the
boundary lies on the boundary. -/
theorem mem_boundary_of_apply_mem_boundary (hX : IsTopologicalManifold n X)
    (hM : IsTopologicalManifold n M) {f : X → M} (hf : Continuous f) (hinj : Injective f) {x : X}
    (hx : f x ∈ boundary n M) : x ∈ boundary n X := by
  rw [hX.mem_boundary_iff]
  rintro ⟨c, hc⟩
  obtain ⟨ψ, hψ⟩ := (isOpen_image_and_exists_chart_of_injOn hM c.open_target (f := f ∘ c.symm)
    (hf.comp_continuousOn c.continuousOn_symm)
    (hinj.injOn.comp c.symm.injOn (mapsTo_univ _ _))).2 (f x)
      ⟨c x, c.map_source hc, congrArg f (c.left_inv hc)⟩
  exact notMem_boundary_of_mem_source ψ hψ hx

end TopManifold

namespace Manifold3

open TopManifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [CompactSpace M] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **A boundary-parallel surface is the frontier of the region.**  Let `h` embed the product of a
compact surface and an interval in a 3-manifold, so that the bottom meets the boundary of the
3-manifold only in its own boundary, while the top and the sides lie in the boundary.  Then the
region without its bottom is open, each point of the bottom is a limit of such points and of points
outside the region, and only the top and the sides lie in the boundary. -/
theorem region_sides {i : S → M} (hi : ∀ x, i x ∈ (𝓡∂ 3).boundary M → x ∈ (𝓡∂ 2).boundary S)
    {h : S × unitInterval → M} (hh : IsEmbedding h) (h0 : ∀ x, h (x, 0) = i x)
    (h1 : ∀ x, h (x, 1) ∈ (𝓡∂ 3).boundary M)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t, h (x, t) ∈ (𝓡∂ 3).boundary M) :
    IsOpen (range h \ range i) ∧ (∀ x, i x ∈ closure (range h \ range i)) ∧
      (∀ x, i x ∈ closure (range h)ᶜ) ∧
      ∀ x t, h (x, t) ∈ (𝓡∂ 3).boundary M ↔ t = 1 ∨ x ∈ (𝓡∂ 2).boundary S := by
  rw [← boundary_eq_modelBoundary] at hi h1 hb ⊢
  rw [← boundary_eq_modelBoundary] at hi hb ⊢
  have hS : IsTopologicalManifold 2 S := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  have hM : IsTopologicalManifold 3 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have hI : IsTopologicalManifold 3 (S × unitInterval) :=
    hS.prod_one isTopologicalManifold_unitInterval
  have hIb : ∀ p : S × unitInterval, p ∈ boundary 3 (S × unitInterval) ↔
      p.1 ∈ boundary 2 S ∨ p.2 = 0 ∨ p.2 = 1 := fun p =>
    Set.ext_iff.1 hS.boundary_prod_unitInterval p
  have hbd : ∀ x t, h (x, t) ∈ boundary 3 M ↔ t = 1 ∨ x ∈ boundary 2 S := fun x t => by
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun e => e ▸ h1 x) fun e => hb x e t⟩
    rcases (hIb _).1 (mem_boundary_of_apply_mem_boundary hI hM hh.continuous hh.injective hx) with
      h2 | h2 | h2
    · exact .inr h2
    · obtain rfl : t = 0 := h2
      exact .inr (hi x (by rwa [← h0]))
    · exact .inl h2
  have hoff : range h \ range i = h '' {p | p.2 ≠ 0} := by
    ext q
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, fun e => hp ⟨p.1, by rw [← h0, ← e]⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rintro ⟨x, hx⟩
      rw [← h0] at hx
      exact hp (congrArg Prod.snd (hh.injective hx)).symm
  have hW : IsOpen {p : S × unitInterval | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  refine ⟨?_, fun x => ?_, fun x => ?_, hbd⟩
  · rw [hoff, image_eq_range]
    refine (isOpenMap_of_injective_of_boundary (hI.of_isOpen hW).exists_halfSpace_chart
      hM.exists_halfSpace_chart (hh.continuous.comp continuous_subtype_val)
      (hh.injective.comp Subtype.val_injective) fun p => ?_).isOpen_range
    rw [boundary_subtype_of_isOpen hW, mem_preimage, hIb]
    exact (hbd _ _).trans ⟨fun e => e.elim (fun e => .inr (.inr e)) .inl,
      fun e => e.elim .inr fun e => .inl (e.resolve_left p.2)⟩
  · rw [hoff, ← h0]
    refine image_closure_subset_closure_image hh.continuous (mem_image_of_mem h ?_)
    have : (𝓝[≠] (0 : unitInterval)).NeBot :=
      ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space 0
    have h2 : Dense {p : S × unitInterval | p.2 ≠ 0} :=
      (dense_compl_singleton (0 : unitInterval)).preimage isOpenMap_snd
    exact h2 _
  · rw [closure_compl, mem_compl_iff]
    intro hx
    have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
    set W := h ⁻¹' interior (range h) with hWd
    have hWo : IsOpen W := isOpen_interior.preimage hh.continuous
    obtain ⟨y, hy, hyi⟩ := ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty
      ((fun y => (y, (0 : unitInterval))) ⁻¹' W) (hWo.preimage (by fun_prop)) ⟨x, by
        rwa [mem_preimage, hWd, mem_preimage, h0]⟩
    have hf : IsOpenEmbedding fun p : W => h p := by
      refine ⟨hh.comp .subtypeVal, ?_⟩
      have h3 : range (fun p : W => h p) = interior (range h) := by
        rw [← image_eq_range, image_preimage_eq_inter_range, inter_eq_left]
        exact interior_subset
      rw [h3]
      exact isOpen_interior
    have h4 := mem_boundary_iff_of_isOpenEmbedding (n := 3) hf ⟨(y, 0), hy⟩
    rw [boundary_subtype_of_isOpen hWo, mem_preimage, hIb] at h4
    have h5 : y ∈ boundary 2 S := hi y (by rw [← h0]; exact h4.2 (.inr (.inl rfl)))
    rw [boundary_eq_modelBoundary] at h5
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hyi, h5⟩

end Manifold3
