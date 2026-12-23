/-
The trivial arc of the half-plane as a move at a wall.
-/
import Canon.Lemmas.SLnSkein.RelatorExamples
import Canon.Skein.SLn.Relations

/-!
# The trivial arc makes a move at a wall

A web of the thickened half-plane which is the picture of a trivial arc and nothing else makes,
with the empty web, a move at the wall.

## Main result

* `Skein.WebPicture.isWallMove_capAtWall`: the move.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.WebPicture

variable {n : ℕ}

/-- A web that is a trivial arc at the wall and nothing else makes a move at the wall with the
empty web. -/
theorem isWallMove_capAtWall {b : Bool} {i j : Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hf : W.frames = capAtWall b)
    (hv : W.vertices = ∅) (hs : W.states = wallStates ![i, j]) :
    FramedWeb.IsWallMove halfPlaneOrientation ![W, ∅] ![capAtWall b, ∅] (fun _ => ∅)
      ![wallStates ![i, j], fun _ => ∅] := by
  have himg : (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) '' standardHalfBall =
      standardHalfBall := by rw [Prod.map_id, image_id]
  have hmap : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) = id := by
    funext x
    rw [Prod.map_id]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [tangentPairMap, mfderiv_id]
    rfl
  have hsub : W.frames ⊆ pairsOver standardHalfBall := by
    rintro ⟨p, v, f⟩ hx
    rw [hf] at hx
    cases b
    · have h : (⟨p, -v, f⟩ :
          TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) ∈ capAtWall true := hx
      exact (capAtWall_subset h :)
    · exact capAtWall_subset hx
  have hst : ∀ k, W.states k ⊆ standardHalfBall := fun k => by
    rw [hs, ← states_capWeb i j]
    have h := (capWeb_picture i j).2.2.2 k
    rwa [himg] at h
  refine ⟨id, id, ⟨contMDiff_id, Manifold.Orientation.Preserves.id _, injOn_id _,
    mem_boundary_halfPlane⟩, ⟨contDiff_id, fun h => by simp⟩, fun m => ?_,
    fun m m' => ⟨?_, ?_, fun k => ?_⟩, fun m p hp => ?_⟩
  · unfold FramedWeb.HasPicture
    rw [himg, hmap, image_id]
    fin_cases m
    · refine ⟨?_, ?_, fun k => ?_⟩
      · show W.frames ∩ _ = capAtWall b ∩ _
        rw [hf]
      · show W.vertices ∩ _ = _
        simp [hv]
      · show W.states k ∩ _ = Prod.map id id '' (wallStates ![i, j] k ∩ _)
        rw [Prod.map_id, image_id, hs]
    · refine ⟨?_, ?_, fun k => ?_⟩
      · show (∅ : Set _) ∩ _ = (∅ : Set _) ∩ _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
  · have hout : ∀ m, (![W, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] m).frames \
        pairsOver (Prod.map id id '' standardHalfBall) = ∅ := fun m => by
      rw [himg]
      fin_cases m
      · exact sdiff_eq_empty.2 hsub
      · exact empty_sdiff _
    rw [hout, hout]
  · have hv' : ∀ m, (![W, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] m).vertices = ∅ :=
      fun m => by
        fin_cases m
        · exact hv
        · rfl
    rw [hv', hv']
  · have hs' : ∀ m, (![W, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] m).states k \
        (Prod.map id id '' standardHalfBall) = ∅ := fun m => by
      rw [himg]
      fin_cases m
      · exact sdiff_eq_empty.2 (hst k)
      · exact empty_sdiff _
    rw [hs', hs']
  · obtain ⟨⟨x, hx, rfl⟩, hout⟩ := hp
    rw [himg] at hout
    fin_cases m
    · exact absurd (hsub hx) hout
    · exact hx.elim

end Skein.WebPicture
