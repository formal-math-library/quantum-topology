import Canon.Other.Proofs.Lemmas.Manifold.AngleNear
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# An angle near a disc

A smooth map to the plane with values on the circle near an embedded disc has a smooth angle
near the disc, as the disc is simply connected.

## Main results

* `Canon.exists_contMDiff_angle_near_disc`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A smooth map to the plane with values on the circle near an embedded disc has a smooth angle
near the disc. -/
theorem exists_contMDiff_angle_near_disc {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    {O : Set N} (hO : IsOpen O) {g : ℂ → N} (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O) (hn : ∀ x ∈ O, ‖φ x‖ = 1) :
    ∃ (θ : N → ℝ) (U : Set N), IsOpen U ∧ U ⊆ O ∧ g '' closedBall 0 1 ⊆ U ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ ∀ x ∈ U, (Circle.exp (θ x) : ℂ) = φ x := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hc.locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- the angle on the disc
  let j : closedBall (0 : ℂ) 1 → N := fun z => g z
  have hj : IsClosedEmbedding j := hg.continuousOn.domRestrict.isClosedEmbedding
    fun a b h => Subtype.ext (hg.injOn a.2 b.2 h)
  let v : C(closedBall (0 : ℂ) 1, Circle) := ⟨fun z => ⟨φ (g z),
    mem_sphere_zero_iff_norm.2 (hn _ (hgO z z.2))⟩,
    (hφ.continuous.comp hj.continuous).subtype_mk _⟩
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts v z₀
    (e₀ := Complex.arg (v z₀ : ℂ)) (Circle.exp_arg _)
  obtain ⟨L', hL'⟩ := L.exists_extension hj
  obtain ⟨θ, U, hU, hUO, hgU, hθs, -, hθU⟩ := exists_contMDiff_angle_near hφ hO hg.isCompact_image
    (image_subset_iff.2 hgO) hn L'.continuous.continuousOn (by
      rintro _ ⟨z, hz, rfl⟩
      rw [show (L' (g z) : ℝ) = L ⟨z, hz⟩ from DFunLike.congr_fun hL' ⟨z, hz⟩,
        show Circle.exp (L ⟨z, hz⟩) = v ⟨z, hz⟩ from congrFun hL ⟨z, hz⟩]
      rfl)
  exact ⟨θ, U, hU, hUO, hgU, hθs, hθU⟩

end Canon

end
