import Canon.Lemmas.Port.Topology.Plane.CollarImage
import Canon.Lemmas.Port.Topology.Plane.DiscArcs
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The pieces of a convex body cut along cross-cuts

Finitely many disjoint cross-cuts of a convex body cut its interior into finitely many Jordan
domains, whose closures cover the body.

## Main results

* `Port.isJordanDomain_image_interior`: plane images of interiors of convex bodies.
* `Port.exists_crosscutPieces`: the pieces.
-/

noncomputable section

open Set Metric Bornology Function Topology

namespace Port

/-- The image of the interior of a convex body under a homeomorphism of the plane is a Jordan
domain. -/
theorem isJordanDomain_image_interior {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (χ : ℂ ≃ₜ ℂ) : IsJordanDomain (χ '' interior K) := by
  have hkey : ∀ f : ℂ → ℂ, ContinuousOn f (χ '' interior K) →
      (∀ z ∈ χ '' interior K, f z ≠ 0) → HasLogOn f (χ '' interior K) := fun f hf h0 =>
    ((hasLogOn_of_convex hK.interior (hf.comp χ.continuous.continuousOn (mapsTo_image _ _))
      fun x hx => h0 _ (mem_image_of_mem _ hx)).comp (s := χ '' interior K)
        χ.symm.continuous.continuousOn fun z hz => show χ.symm z ∈ interior K by
          obtain ⟨x, hx, rfl⟩ := hz
          rwa [χ.symm_apply_apply]).congr fun z _ => by simp
  obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall) hK hKi
    ((NormedSpace.isVonNBounded_iff ℝ).2 hKc.isBounded)
  refine ⟨χ.isOpenMap _ isOpen_interior,
    ⟨hKi.image _, hK.interior.isPreconnected.image _ χ.continuous.continuousOn⟩,
    (hKc.image χ.continuous).isBounded.subset (image_mono interior_subset),
    fun f hf => hkey f hf.continuousOn, fun z => χ (h z),
    χ.continuous.comp (h.continuous.comp continuous_subtype_val),
    χ.injective.comp (h.injective.comp Subtype.val_injective), ?_⟩
  have hfi : frontier (interior K) = frontier K := by
    rw [isOpen_interior.frontier_eq, hK.closure_interior_eq_closure_of_nonempty_interior hKi,
      hKc.isClosed.closure_eq, hKc.isClosed.frontier_eq]
  rw [← χ.image_frontier, hfi, ← hfr, frontier_closedBall _ one_ne_zero,
    range_comp' (fun z => χ (h z)), ← image_image χ h]
  exact congrArg (fun s => χ '' (h '' s)) Subtype.range_coe.symm

end Port

end
