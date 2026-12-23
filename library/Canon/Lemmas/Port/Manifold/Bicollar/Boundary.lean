import Canon.Lemmas.Port.Manifold.Bicollar
import Canon.Lemmas.Port.Manifold.ProductLine
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The boundary of a bicollared surface

A locally bicollared surface meets the boundary of the 3-manifold exactly in its own boundary.
-/

noncomputable section

open Set Topology

namespace Port

variable {M : Type*} [TopologicalSpace M] {S : Set M}

theorem IsLocallyBicollared.mem_manifoldBoundary_iff (h : IsLocallyBicollared S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (x : S) :
    (x : M) ∈ manifoldBoundary 3 M ↔ x ∈ manifoldBoundary 2 S := by
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := h x
  let V : TopologicalSpace.Opens S := ⟨U, hU⟩
  have hne : Nonempty V := ⟨⟨x, hxU⟩⟩
  have hV : IsTopologicalManifoldWithBoundary 2 U := by
    have := hS.t2Space
    have := hS.secondCountable
    refine ⟨inferInstance, inferInstance, fun v => ?_⟩
    obtain ⟨e, he⟩ := hS.exists_chart v.1
    exact ⟨(V.openPartialHomeomorphSubtypeCoe hne).trans e,
      ⟨mem_univ v, show v.1 ∈ e.source from he⟩⟩
  let ψ : U × Ioo (-1 : ℝ) 1 ≃ₜ U × ℝ := (Homeomorph.refl U).prodCongr
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
  have hne' : Nonempty (U × Ioo (-1 : ℝ) 1) := ⟨(⟨x, hxU⟩, ⟨0, by simp⟩)⟩
  have h1 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    (hc.toOpenPartialHomeomorph c) (x := (⟨x, hxU⟩, ⟨0, by simp⟩)) (by simp)
  have h2 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    ψ.toOpenPartialHomeomorph (x := (⟨x, hxU⟩, ⟨0, by simp⟩)) (mem_univ _)
  have h3 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 2)
    (V.openPartialHomeomorphSubtypeCoe hne) (x := (⟨x, hxU⟩ : U)) (mem_univ _)
  simp only [Homeomorph.toOpenPartialHomeomorph_apply] at h1 h2
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply, hc₀] at h1
  rw [← h1, h2, hV.mem_manifoldBoundary_prod_real_iff]
  exact h3

end Port
