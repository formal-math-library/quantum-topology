/-
The boundary of an open-closed cobordism embedded in the plane.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# The boundary of an embedded surface with corners

A surface with corners embedded in the oriented plane as a smooth domain has as interior points
those whose images are inner points of the image.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold PlanarDomain

noncomputable section

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve} {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}

/-- A point of an embedded surface with corners is a boundary point exactly when its image is not
an inner point of the image of the surface. -/
theorem mem_boundary_iff_notMem_interior_range (h : IsSmoothDomain quarterPlane ι)
    (ho : W.orientation.Preserves planeOrientation ι) (w : W.carrier) :
    w ∈ quarterPlane.boundary W.carrier ↔ ι w ∉ interior (range ι) := by
  have h1 : IsManifold quarterPlane 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hbij := (ho w).bijective_mfderiv
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, not_iff_not]
  constructor
  · intro hw
    have hmap := map_nhds_eq_of_surjective_mfderiv ((h.contMDiff w).of_le (by simp)) hbij.2 hw
    rw [mem_interior_iff_mem_nhds, ← hmap, mem_map]
    exact univ_mem' fun v => mem_range_self v
  · intro hw
    have : Nonempty W.carrier := ⟨w⟩
    set γ : ℂ → W.carrier := invFun ι
    have hγw : γ (ι w) = w := leftInverse_invFun h.injective w
    have hev : ι ∘ γ =ᶠ[𝓝 (ι w)] id := by
      filter_upwards [isOpen_interior.mem_nhds hw] with z hz
      exact invFun_eq (interior_subset (s := range ι) hz : z ∈ range ι)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℂ) quarterPlane γ (ι w) :=
      (h.lift 𝓘(ℝ, ℂ) γ (ι w) (contMDiffAt_id.congr_of_eventuallyEq hev)).mdifferentiableAt
        (by simp)
    have hd : MDifferentiableAt quarterPlane 𝓘(ℝ, ℂ) ι (γ (ι w)) :=
      (h.contMDiff _).mdifferentiableAt (by simp)
    have hsurj : Surjective (mfderiv 𝓘(ℝ, ℂ) quarterPlane γ (ι w)) := by
      intro v
      refine ⟨mfderiv quarterPlane 𝓘(ℝ, ℂ) ι (γ (ι w)) v, (ho _).bijective_mfderiv.1 ?_⟩
      have hc : ∀ u, mfderiv quarterPlane 𝓘(ℝ, ℂ) ι (γ (ι w))
          (mfderiv 𝓘(ℝ, ℂ) quarterPlane γ (ι w) u) = u := fun u => by
        have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ι ∘ γ) (ι w) = ContinuousLinearMap.id ℝ ℂ := by
          rw [hev.mfderiv_eq]
          exact mfderiv_id
        rw [mfderiv_comp _ hd hγd] at e
        exact DFunLike.congr_fun e u
      exact hc _
    have hi := hγd.isInteriorPoint_of_surjective_mfderiv hsurj
      (BoundarylessManifold.isInteriorPoint' (I := 𝓘(ℝ, ℂ)) (ι w))
    rwa [hγw] at hi

end OpenClosedBordism
