/-
The region that a segment of a surface cuts off with another surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The region of a returning segment

The closure `K` of a segment of a surface between points of `S`, with paths between these points
homotopic into `S`, cuts off a compact region `W` together with a connected part of `S`.  The
properties of such a region used later are collected here; they are scaffolding of the uniqueness
proof, not notions of the library.

## Main definitions

* `NormalSurfaces.TorusPosition.IsSegmentRegion`

## Main results

* `NormalSurfaces.TorusPosition.IsSegmentRegion.exists_path_homotopic_into_inter`
* `NormalSurfaces.TorusPosition.IsSegmentRegion.image`
-/

open Set Topology Canon
open scoped unitInterval

namespace NormalSurfaces.TorusPosition

variable {M : Type*} [TopologicalSpace M]

/-- The set `W` is the region cut off by the closed segment `K` and a part of `S`: the closure of
a connected open set off both, on one side of the segment, in which paths between points of the
segment are homotopic into it, the part in `S` being connected and carrying the segment's paths
between its ends. -/
structure IsSegmentRegion (S K W : Set M) : Prop where
  isCompact : IsCompact W
  subset : K ⊆ W
  closure_segment : closure (K \ S) = K
  isPi1Injective : IsPi1Injective K
  isOpen_open : IsOpen (W \ (S ∪ K))
  isConnected_open : IsConnected (W \ (S ∪ K))
  closure_open : closure (W \ (S ∪ K)) = W
  isPathConnected_inter : IsPathConnected (W ∩ S)
  notMem_interior : ∀ y ∈ K, y ∉ S → y ∉ interior W
  exists_joinedIn : ∀ x ∈ W \ (S ∪ K), ∃ z ∈ K ∩ S, JoinedIn W x z
  exists_joinedIn_segment : ∀ y ∈ K, ∃ z ∈ K ∩ S, JoinedIn K y z
  paths_segment : ∀ z ∈ K ∩ S, ∀ z' ∈ K ∩ S, ∀ θ : Path z z', (∀ t, θ t ∈ K) →
    ∃ η : Path z z', (∀ t, η t ∈ W ∩ S) ∧ θ.Homotopic η
  paths : ∀ z ∈ K, ∀ z' ∈ K, ∀ η : Path z z', (∀ t, η t ∈ W) →
    ∃ θ : Path z z', (∀ t, θ t ∈ K) ∧ η.Homotopic θ

namespace IsSegmentRegion

variable {S K W : Set M}

/-- The segment has an end. -/
theorem nonempty_inter (h : IsSegmentRegion S K W) : (K ∩ S).Nonempty := by
  obtain ⟨x, hx⟩ := h.isConnected_open.nonempty
  obtain ⟨z, hz, -⟩ := h.exists_joinedIn x hx
  exact ⟨z, hz⟩

/-- Paths in the region between points of its part in `S` are homotopic into that part. -/
theorem exists_path_homotopic_into_inter (h : IsSegmentRegion S K W) {z z' : M}
    (hz : z ∈ W ∩ S) (hz' : z' ∈ W ∩ S) (γ : Path z z') (hγ : ∀ t, γ t ∈ W) :
    ∃ η : Path z z', (∀ t, η t ∈ W ∩ S) ∧ γ.Homotopic η := by
  obtain ⟨z₁, hz₁⟩ := h.nonempty_inter
  have hz₁' : z₁ ∈ W ∩ S := ⟨h.subset hz₁.1, hz₁.2⟩
  obtain ⟨a, ha⟩ := h.isPathConnected_inter.joinedIn z₁ hz₁' z hz
  obtain ⟨b, hb⟩ := h.isPathConnected_inter.joinedIn z₁ hz₁' z' hz'
  obtain ⟨θ, hθ, hh⟩ := h.paths z₁ hz₁.1 z₁ hz₁.1 ((a.trans γ).trans b.symm) fun t => by
    simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    exacts [(ha _).1, hγ _, (hb _).1]
  obtain ⟨η, hη, hh'⟩ := h.paths_segment z₁ hz₁ z₁ hz₁ θ hθ
  refine ⟨(a.symm.trans η).trans b, fun t => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    exacts [ha _, hη _, hb _]
  · refine Path.Homotopic.Quotient.eq.1 ?_
    have := Path.Homotopic.Quotient.eq.2 (hh.trans hh')
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at this ⊢
    simp [← this, ← Path.Homotopic.Quotient.trans_assoc]
    simp [Path.Homotopic.Quotient.trans_assoc]

/-- A homeomorphism carries regions of segments to regions of segments. -/
theorem image {N : Type*} [TopologicalSpace N] (h : IsSegmentRegion S K W) (e : M ≃ₜ N) :
    IsSegmentRegion (e '' S) (e '' K) (e '' W) := by
  have hd : e '' W \ (e '' S ∪ e '' K) = e '' (W \ (S ∪ K)) := by
    rw [← image_union, image_sdiff e.injective]
  have hi : e '' W ∩ e '' S = e '' (W ∩ S) := (image_inter e.injective).symm
  -- a path in the image is the image of a path
  have hpull : ∀ {A : Set M} {a b : M} (θ : Path (e a) (e b)), (∀ t, θ t ∈ e '' A) →
      ∀ t, (θ.map e.symm.continuous).cast (e.symm_apply_apply a).symm
        (e.symm_apply_apply b).symm t ∈ A := fun {A a b} θ hθ t => by
    obtain ⟨w, hw, he⟩ := hθ t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, ← he, e.symm_apply_apply]
    exact hw
  have hback : ∀ {a b : M} {θ : Path (e a) (e b)} {η : Path a b},
      ((θ.map e.symm.continuous).cast (e.symm_apply_apply a).symm
        (e.symm_apply_apply b).symm).Homotopic η → θ.Homotopic (η.map e.continuous) :=
    fun {a b θ η} hh => by
    have := hh.map ⟨e, e.continuous⟩
    simp only [ContinuousMap.coe_mk] at this
    convert this using 1
    exact Path.ext (funext fun t => by simp)
  refine ⟨h.isCompact.image e.continuous, image_mono h.subset,
    by rw [← image_sdiff e.injective, ← e.image_closure, h.closure_segment],
    h.isPi1Injective.image e,
    hd ▸ e.isOpenMap _ h.isOpen_open,
    hd ▸ h.isConnected_open.image e e.continuous.continuousOn,
    by rw [hd, ← e.image_closure, h.closure_open],
    hi ▸ h.isPathConnected_inter.image e.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ hS hint
    rw [← e.image_interior, e.injective.mem_set_image] at hint
    exact h.notMem_interior y hy (fun h' => hS (mem_image_of_mem e h')) hint
  · rw [hd]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, γ, hγ⟩ := h.exists_joinedIn x hx
    exact ⟨e z, ⟨mem_image_of_mem e hz.1, mem_image_of_mem e hz.2⟩, γ.map e.continuous,
      fun t => mem_image_of_mem e (hγ t)⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, γ, hγ⟩ := h.exists_joinedIn_segment y hy
    exact ⟨e z, ⟨mem_image_of_mem e hz.1, mem_image_of_mem e hz.2⟩, γ.map e.continuous,
      fun t => mem_image_of_mem e (hγ t)⟩
  · rw [← image_inter e.injective]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ θ hθ
    obtain ⟨η, hη, hh⟩ := h.paths_segment z hz z' hz' _ (hpull θ hθ)
    exact ⟨η.map e.continuous, fun t => hi ▸ mem_image_of_mem e (hη t), hback hh⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ γ hγ
    obtain ⟨θ, hθ, hh⟩ := h.paths z hz z' hz' _ (hpull γ hγ)
    exact ⟨θ.map e.continuous, fun t => mem_image_of_mem e (hθ t), hback hh⟩

end IsSegmentRegion

end NormalSurfaces.TorusPosition
