import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.First
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Last
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Holes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockExteriorMap
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStartTurn
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockWaypointMap

/-!
# The block homeomorphism

The stereographic picture of the boundary of a simplex is carried along the chain of waypoints to
the ends of the fingers, which gives the pictures of the blocks.

## Main results

* `Canon.CraneYetter.exists_blockPictures`: the blocks of both signs have pictures with one chart
  of the four-holed spheres and one map of meridional angles.
-/

open Set Filter Real
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The pictures of the blocks from a stage of the last waypoint that the stereographic stage is
carried to. -/
theorem exists_blockPictures_of_carried {T : BlockStage} (h : startStage.Carried T) {τ : ℝ → ℝ}
    (hτc : Continuous τ) (hτm : StrictMono τ)
    (hτ : ∀ x ∈ Icc (0 : ℝ) 1, τ x = x ∧ τ (stageLength - x) = endLength - x)
    (hnode : ∀ k, ∀ᶠ x in 𝓝 (0 : E), T.node k x = endNode k x)
    (htube : ∀ j, ∀ᶠ p in 𝓝ˢ (tubeAxis '' Icc 0 stageLength),
      T.tube j p = endTube j (τ (p 0), tubeAcross p)) :
    ∃ (H : (Fin 4 → ℝ) → ℂ × ℝ) (g : Circle ≃ₜ Circle), ∀ b : Bool, ∃ B : BlockArcs,
      B.endAt = arcEnd b ∧ HasBlockShadow b B ∧
      Nonempty (BlockPicture B (blockExterior (ι := Fin 5) level corner) (blockFaceSet b)
        (fun k y => if fingerSign b k then H (y ∘ (fingerFace b k).succAbove)
          else fingerMirror (H (y ∘ (fingerFace b k).succAbove)))
        blockRim fun j y => g (meridian (arcTriangle j) y)) := by
  refine exists_blockPictures_of_maps exists_exteriorMap
    (exists_waypointMap_of_carried baseNodes h (κ := startScale) (σ := startTime)
      (ρ := startRadius) (τ := τ) (by norm_num [startScale]) ?_ ?_ ?_ ?_ hτc hτm ?_
      (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl)
      hnode htube) exists_endsMap
  · exact fun x hx => (contDiffAt_startTime ⟨by linarith [hx.1],
      by simp only [stageLength] at hx; linarith [hx.2]⟩).continuousAt.continuousWithinAt
  · simpa [stageLength] using strictMonoOn_startTime
  · exact fun x hx => (contDiffAt_startRadius ⟨by linarith [hx.1],
      by simp only [stageLength] at hx; linarith [hx.2]⟩).continuousAt.continuousWithinAt
  · exact fun x hx => (startRadius_mem
      ⟨by linarith [hx.1], by simp only [stageLength] at hx; linarith [hx.2]⟩).1
  · intro x hx
    have := startTime_close hx.2
    simp only [germTime, germRadius] at this
    exact ⟨this.1, by simpa [stageLength] using this.2.1, this.2.2.1,
      by simpa [stageLength] using this.2.2.2, hτ x hx⟩

/-- **The block homeomorphism**: the blocks of both signs have pictures with one chart of the
four-holed spheres and one map of meridional angles. -/
theorem exists_blockPictures :
    ∃ (H : (Fin 4 → ℝ) → ℂ × ℝ) (g : Circle ≃ₜ Circle), ∀ b : Bool, ∃ B : BlockArcs,
      B.endAt = arcEnd b ∧ HasBlockShadow b B ∧
      Nonempty (BlockPicture B (blockExterior (ι := Fin 5) level corner) (blockFaceSet b)
        (fun k y => if fingerSign b k then H (y ∘ (fingerFace b k).succAbove)
          else fingerMirror (H (y ∘ (fingerFace b k).succAbove)))
        blockRim fun j y => g (meridian (arcTriangle j) y)) :=
  exists_blockPictures_of_carried
    ((startStage_carried_firstWaypoint.trans (stage_chainTable0 ▸ blockChain_carried)).trans
      (stage_chainTable8 ▸ endWaypoint_carried))
    contDiff_endParam.continuous strictMono_endParam
    (fun x hx => ⟨endParam_of_le (by linarith [hx.2]), by
      rw [stageLength, endParam_sub, endParam_of_le (by linarith [hx.2])]⟩)
    (fun _ => Eventually.of_forall fun _ => rfl) fun _ => Eventually.of_forall fun _ => rfl

end Canon.CraneYetter

end
