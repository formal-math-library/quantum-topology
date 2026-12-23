import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationPeripheral

/-!
# Horoballs in the meridian frames

In the frames in which the meridians are translations by one the horoballs of every height give
neighbourhoods of the boundary tori.

## Main results

* `Canon.IsHoroballTruncationBy.cuspRegion_meridianFrame_mem_nhdsSet`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.IsHoroballTruncationBy

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

/-- In the meridian frames the horoballs of every height give neighbourhoods of the tori. -/
theorem cuspRegion_meridianFrame_mem_nhdsSet [Finite ι] (H : IsHoroballTruncationBy Γ g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩) (i : ι) (t : ℝ) :
    cuspRegion e φ (fun k => (fun p => H.meridianFrame k • p) '' {p | t < p.height}) i ∈
      𝓝ˢ (range (e i)) := by
  refine Filter.mem_of_superset
    (H.cuspRegion_mem_nhdsSet φ hφ (d := fun k => max (h k) (‖b k‖ * t))
      (fun k => le_max_left _ _) i) ?_
  unfold cuspRegion
  refine union_subset_union_right _ (image_mono (preimage_mono (image_mono fun p hp => ?_)))
  rw [mem_horoball, H.height_inv_smul_eq] at hp
  refine ⟨(H.meridianFrame i)⁻¹ • p, ?_, smul_inv_smul _ p⟩
  exact lt_of_mul_lt_mul_left ((le_max_right _ _).trans_lt hp) (norm_nonneg _)

end Canon.IsHoroballTruncationBy

end
