/-
Smooth handlebodies in open submanifolds.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth handlebodies in open submanifolds

A smooth handlebody lying in an open subset of a three-manifold is a smooth handlebody of that
open submanifold: the defining map needs only to be a local diffeomorphism near the model.

## Main results

* `Manifold3.IsSmoothHandlebody.preimage_opens`
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace

namespace Manifold3.IsSmoothHandlebody

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ} {H : Set M}

/-- A handlebody is one in every open submanifold that contains it. -/
theorem preimage_opens (h : IsSmoothHandlebody g H) (U : Opens M) (hU : H ⊆ U) :
    IsSmoothHandlebody g ((↑) ⁻¹' H : Set U) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨q₀, hq₀⟩ := (isPathConnected_smoothHandlebody g).nonempty
  have : Nonempty U := ⟨⟨f q₀, hU (mem_image_of_mem f hq₀)⟩⟩
  classical
  let f' : EuclideanSpace ℝ (Fin 3) → U := fun q =>
    if h : f q ∈ U then ⟨f q, h⟩ else Classical.arbitrary U
  have hval : ∀ q, f q ∈ U → (f' q : M) = f q := fun q hq => by simp [f', hq]
  refine ⟨f', ?_, fun a ha b hb hab => hinj ha hb ?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨Φ, hqΦ, heq⟩ := hf ⟨q, hq⟩
    let e := Φ.toOpenPartialHomeomorph
    refine ⟨{
      toFun := f'
      invFun := fun y => Φ.symm (y : M)
      source := Φ.source ∩ e ⁻¹' U
      target := ((↑) : U → M) ⁻¹' Φ.target
      map_source' := fun a ha => ?_
      map_target' := fun y hy => ?_
      left_inv' := fun a ha => ?_
      right_inv' := fun y hy => ?_
      open_source := e.isOpen_inter_preimage U.isOpen
      open_target := Φ.open_target.preimage continuous_subtype_val
      contMDiffOn_toFun := fun a ha => ?_
      contMDiffOn_invFun := fun y hy => ?_ }, ?_, fun a _ => rfl⟩
    · have hfa : f a ∈ U := by rw [heq ha.1]; exact ha.2
      show (f' a : M) ∈ Φ.target
      rw [hval a hfa, heq ha.1]
      exact Φ.map_source' ha.1
    · refine ⟨Φ.map_target' hy, ?_⟩
      show Φ (Φ.symm (y : M)) ∈ U
      have hr : Φ (Φ.symm (y : M)) = y := Φ.right_inv' hy
      rw [hr]; exact y.2
    · have hfa : f a ∈ U := by rw [heq ha.1]; exact ha.2
      show Φ.symm (f' a : M) = a
      rw [hval a hfa, heq ha.1]
      exact Φ.left_inv' ha.1
    · have hr : Φ (Φ.symm (y : M)) = y := Φ.right_inv' hy
      have hfa : f (Φ.symm (y : M)) = y := (heq (Φ.map_target' hy)).trans hr
      exact Subtype.ext ((hval _ (by rw [hfa]; exact y.2)).trans hfa)
    · refine ((ContMDiffAt.subtypeVal_comp_iff U f' a).1 ?_).contMDiffWithinAt
      have hn : Φ.source ∩ e ⁻¹' U ∈ 𝓝 a :=
        (e.isOpen_inter_preimage U.isOpen).mem_nhds ha
      refine ((Φ.contMDiffOn a ha.1).contMDiffAt
        (Φ.open_source.mem_nhds ha.1)).congr_of_eventuallyEq ?_
      filter_upwards [hn] with b hb
      have hfb : f b ∈ U := by rw [heq hb.1]; exact hb.2
      exact (hval b hfb).trans (heq hb.1)
    · exact ((Φ.contMDiffOn_invFun (y : M) hy).contMDiffAt (Φ.open_target.mem_nhds hy)).comp y
        contMDiff_subtype_val.contMDiffAt |>.contMDiffWithinAt
    · refine ⟨hqΦ, ?_⟩
      show Φ q ∈ U
      rw [← heq hqΦ]; exact hU (mem_image_of_mem f hq)
  · rw [← hval a (hU (mem_image_of_mem f ha)), ← hval b (hU (mem_image_of_mem f hb)), hab]
  · ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      show (f' a : M) ∈ f '' smoothHandlebody g
      rw [hval a (hU (mem_image_of_mem f ha))]
      exact mem_image_of_mem f ha
    · rintro ⟨a, ha, hay⟩
      exact ⟨a, ha, Subtype.ext ((hval a (hU (mem_image_of_mem f ha))).trans hay)⟩

end Manifold3.IsSmoothHandlebody
