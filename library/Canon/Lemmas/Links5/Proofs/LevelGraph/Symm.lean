/-
The two manifolds of a gluing with good levels exchanged.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Trace

/-!
# Good levels of the inverse gluing

The levels of a `Canon.SpherePair.Gluing.GoodLevels` in the other order are good levels of the
inverse gluing.

## Main definitions

* `Links5.LevelGraph.symm`: the levels in the other order.
-/

open Set Function
open Canon (coreCircle)
open Canon.SpherePair (Gluing SphereLevel)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Links5.LevelGraph

variable {S : Gluing}

/-- The image of a zero set off the knot is a zero set off the dual knot. -/
theorem image_map_zeros (g : S.source.carrier → ℝ) :
    S.map '' ((coreCircle S.tube)ᶜ ∩ {x | g x = 0}) =
      (coreCircle S.dualTube)ᶜ ∩ {y | g (S.invMap y) = 0} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨S.image_map.subset (mem_image_of_mem _ hx), by rwa [mem_ofPred_eq, S.invMap_map hx]⟩
  · rintro ⟨hy, h0⟩
    exact ⟨S.invMap y, ⟨S.invMap_notMem hy, h0⟩, S.map_invMap hy⟩

/-- The preimage of a zero set off the dual knot is a zero set off the knot. -/
theorem image_invMap_zeros (g : S.target.carrier → ℝ) :
    S.invMap '' ((coreCircle S.dualTube)ᶜ ∩ {y | g y = 0}) =
      (coreCircle S.tube)ᶜ ∩ {x | g (S.map x) = 0} := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h0⟩, rfl⟩
    exact ⟨S.invMap_notMem hy, by rwa [mem_ofPred_eq, S.map_invMap hy]⟩
  · rintro ⟨hx, h0⟩
    exact ⟨S.map x, ⟨S.image_map.subset (mem_image_of_mem _ hx), h0⟩, S.invMap_map hx⟩

/-- The levels are transverse in the target too. -/
theorem surjective_mfderiv_symm (L : S.GoodLevels) {y : S.target.carrier}
    (hy : y ∉ coreCircle S.dualTube) (h : L.dualLevel.side y = 0)
    (h' : L.level.side (S.invMap y) = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun z => (L.dualLevel.side z, L.level.side (S.invMap z))) y) := by
  have hx := S.invMap_notMem hy
  have hxy := S.map_invMap hy
  set x := S.invMap y with hxd
  -- the pair of heights, in the order of the source
  set F : S.target.carrier → ℝ × ℝ := fun z => (L.level.side (S.invMap z), L.dualLevel.side z)
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F y :=
    ((Gluing.contMDiffAt_side_map (S := S.symm) L.level
      ⟨hy, L.level.mem_range_of_side_eq_zero h'⟩).prodMk_space
        (L.dualLevel.contMDiffAt_side (L.dualLevel.mem_range_of_side_eq_zero h))).mdifferentiableAt
      (by simp)
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F y) := by
    have h1 := L.transverse x hx h' (by rwa [hxy])
    have h2 : (fun z => (L.level.side z, L.dualLevel.side (S.map z))) =ᶠ[nhds x] F ∘ S.map := by
      filter_upwards [S.isOpen_compl_coreCircle.mem_nhds hx] with z hz
      show _ = (L.level.side (S.invMap (S.map z)), _)
      rw [S.invMap_map hz]
    rw [h2.mfderiv_eq, mfderiv_comp x (I' := 𝓡 3) (hxy.symm ▸ hF)
      ((S.isLocalDiffeomorphAt_map x hx).contMDiffAt.mdifferentiableAt (by simp)), hxy] at h1
    exact Surjective.of_comp h1
  have hswap := ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ :
    ℝ × ℝ →L[ℝ] ℝ × ℝ).hasMFDerivAt.comp y hF.hasMFDerivAt).mfderiv
  show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ ∘ F) y)
  erw [hswap]
  exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).surjective.comp hsurj

/-- **Good levels with the two manifolds exchanged.** -/
def symm (L : S.GoodLevels) : S.symm.GoodLevels where
  level := L.dualLevel
  dualLevel := L.level
  transverse _ hy h h' := surjective_mfderiv_symm L hy h h'
  no_trivialArc := by
    have h := L.no_dual_trivialArc
    rwa [image_map_zeros] at h
  no_dual_trivialArc := by
    have h := L.no_trivialArc
    rwa [← image_invMap_zeros] at h

end Links5.LevelGraph

end
