/-
A framed link of the neighbourhood of the standard handlebody with a part over the cut ring
round the hole `0`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.RingChart
import Canon.Lemmas.Skein.ChartBall

/-!
# A framed link with a part over the cut ring round the hole `0`

The part of the neighbourhood of the standard handlebody over the ring round the hole `0`, cut
along a ray, is the image of a coordinate box (`Surface.StandardModel.ringChart`), hence a ball.
A framed link of the neighbourhood whose part over the cut ring is closed is therefore, in the
skein module of the neighbourhood, a multiple of the rest of the link.

## Main statement

* `Surface.StandardModel.exists_smul_mk_of_ring`: `[K] = c [S]` for the rest `S` of `K`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein

variable {g : ℕ} {ε : ℝ}

/-- **A framed link with a part over the cut ring round the hole `0`.**  Let `K` be a framed
link of the neighbourhood of the standard handlebody whose part in the image of the coordinate
box of the ring round the hole `0`, cut at the height `y₀`, is closed, and let the framed link
`S` be the rest of `K`.  Then the class of `K` in the skein module of the neighbourhood is a
multiple of the class of `S`. -/
theorem exists_smul_mk_of_ring (hg : 2 ≤ g) (hε : 0 < ε) (R : Type*) [CommRing R] (A : Rˣ)
    (y₀ : ℝ) {K S : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hclosed : IsClosed (Subtype.val '' (K : Set (handleNbhd hg ε)) ∩
      ringChart g ε '' {p | ∀ i, ringLo g y₀ i < p i ∧ p i < ringHi g y₀ i}))
    (hS : Subtype.val '' (S : Set (handleNbhd hg ε)) =
      Subtype.val '' (K : Set (handleNbhd hg ε)) \
        ringChart g ε '' {p | ∀ i, ringLo g y₀ i < p i ∧ p i < ringHi g y₀ i}) :
    ∃ c : R, SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens
        (handleNbhd hg ε)) R A K =
      c • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens
        (handleNbhd hg ε)) R A S := by
  have hg0 : 0 < g := by omega
  refine SkeinModule.exists_smul_mk_of_chart_box (handleNbhd hg ε) R A (ringLo_lt_ringHi g y₀)
    (isOpen_ringDomain hg0 y₀) ((contDiffOn_ringChart hg hε).mono fun p hp =>
      (mem_ringBox.1 hp).2.1) (contDiffOn_ringCoord hg hε y₀) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) hclosed hS
  · obtain ⟨h0, h1, -⟩ := mem_ringBox.1 hp
    exact ringChart_mem_ringDomain hg ε h0.1 h0.2 h1.1 h1.2
  · obtain ⟨-, h1, h2⟩ := mem_ringBox.1 hp
    exact ringChart_mem_handleSet hg hε h1.1 h1.2 (abs_lt.2 h2)
  · obtain ⟨h0, h1, -⟩ := mem_ringBox.1 hp
    exact ringCoord_ringChart hg hε h0.1 h0.2 h1.1 h1.2

end Surface.StandardModel
