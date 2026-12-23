/-
Charts of the smooth part of a cone metric by hyperbolic balls.
-/
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeCells
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.DevelopedSimplex

/-!
# Charts of the smooth part of a cone metric

The universal cover of the smooth part of a cone manifold develops to hyperbolic space. About each
of its points the developing map has an inverse on a small ball, whose projection is an open
embedding of the ball in the smooth part.

## Main results

* `RefinedNotions.exists_coverChart`
-/

noncomputable section

open Set Metric Topology
open Hyperbolic Hyperbolic.Branched
open Hyperbolic.UpperHalfSpace (toOther)

namespace RefinedNotions

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)} {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}

/-- **Charts by hyperbolic balls.** A small ball about the image of a point of the cover is openly
embedded in the smooth part, by the projection of the inverse of the developing map. -/
theorem exists_coverChart
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    (p₀ : LiftedSpace h) : ∃ ρ > 0, ρ < depth h p₀ ∧ ∃ J : C(ball (dev p₀) ρ, ↥Kᶜ),
      IsOpenEmbedding J ∧ IsPreconnected (ball (dev p₀) ρ) ∧
      ∀ (p : LiftedSpace h) (hp : dev p ∈ ball (dev p₀) ρ), dist p p₀ < ρ →
        J ⟨dev p, hp⟩ = S.proj p := by
  obtain ⟨ρ, hρ, hρδ, hfree⟩ := hD.exists_ball_disjoint p₀ (half_pos (hD.pos p₀))
  replace hρδ := hρδ.trans_lt (half_lt_self (hD.pos p₀))
  -- the inverse of the developing map
  have h1 : ∀ y : ball (dev p₀) ρ, ∃ p : LiftedSpace h, dist p p₀ < ρ ∧ dev p = y := fun y => by
    obtain ⟨p, hp, hpy⟩ := (hD.image_ball p₀).superset
      (show toOther y ∈ ball (toOther (dev p₀)) (depth h p₀) by
        rw [mem_ball, toOther.dist_eq]
        exact y.2.trans hρδ)
    have hpy' : dev p = y := toOther.injective hpy
    refine ⟨p, ?_, hpy'⟩
    rw [← hD.dist_apply hp (by rw [dist_self]; exact hD.pos p₀), hpy']
    exact y.2
  choose s hs hdev using h1
  have hiso : Isometry s := Isometry.of_dist_eq fun y z => by
    rw [← hD.dist_apply ((hs y).trans hρδ) ((hs z).trans hρδ), hdev, hdev]
    rfl
  have hinv : ∀ (p : LiftedSpace h) (hp : dev p ∈ ball (dev p₀) ρ), dist p p₀ < ρ →
      s ⟨dev p, hp⟩ = p := fun p hp hpp =>
    hD.eq_of_apply_eq ((hs _).trans hρδ) (hpp.trans hρδ) (hdev _)
  have hrange : range s = ball p₀ ρ := by
    refine Subset.antisymm (range_subset_iff.2 hs) fun p hp => ⟨⟨dev p, ?_⟩, hinv p _ hp⟩
    rw [mem_ball, hD.dist_apply (e := p₀) (hp.trans hρδ) (by rw [dist_self]; exact hD.pos p₀)]
    exact hp
  have hemb : IsOpenEmbedding s := ⟨hiso.isEmbedding, hrange ▸ isOpen_ball⟩
  refine ⟨ρ, hρ, hρδ, ⟨fun y => S.proj (s y), S.proj_continuous.comp hemb.continuous⟩,
    .of_continuous_injective_isOpenMap (S.proj_continuous.comp hemb.continuous) (fun y z hyz => ?_)
      (S.proj_isOpenMap.comp hemb.isOpenMap), UpperHalfSpace.isPreconnected_ball _ _,
    fun p hp hpp => congrArg S.proj (hinv p hp hpp)⟩
  obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 hyz
  have h1 : (⟨γ, hγ⟩ : S.Γ) • s y = s z := hγy
  rw [hfree ⟨γ, hγ⟩ (s y) (hs y) (h1 ▸ hs z), one_smul] at h1
  exact hiso.injective h1

end RefinedNotions

end
