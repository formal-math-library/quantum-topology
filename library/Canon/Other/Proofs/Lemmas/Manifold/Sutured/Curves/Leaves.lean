import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Other.Proofs.Lemmas.Topology.Plane.OutermostLeaves

/-!
# Two leaves of a disc cut by chords

Disjoint crosscuts of the closed disc cut off two discs free of crosscuts, each a bigon of a
crosscut and the circle.

## Main results

* `Canon.Sutured.exists_two_leaves`
-/

noncomputable section

open Set Metric Function

namespace Canon.Sutured

/-- Two leaves: disjoint crosscuts of the disc cut off two discs free of crosscuts. -/
theorem exists_two_leaves {ι : Type*} [Finite ι] [Nonempty ι] {e : ι → ℝ → ℂ}
    (he : ∀ i, IsCrosscut (e i))
    (hd : Pairwise fun i j => Disjoint (e i '' Icc 0 1) (e j '' Icc 0 1)) :
    ∃ (i j : ι) (f g : ℂ → ℂ),
      IsBigon (e i '' Icc 0 1) (sphere 0 1) f ∧ IsBigon (e j '' Icc 0 1) (sphere 0 1) g ∧
      MapsTo f (closedBall 0 1) (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) (closedBall 0 1) ∧
      (∀ k, Disjoint (f '' ball 0 1) (e k '' Icc 0 1) ∧
        Disjoint (g '' ball 0 1) (e k '' Icc 0 1)) ∧
      Disjoint (f '' ball 0 1) (g '' ball 0 1) := by
  have hu : ∀ i, IsDiscArc (e i) := fun i => ⟨(he i).continuousOn, (he i).injOn, (he i).norm_zero,
    (he i).norm_one, fun t ht => mem_ball_zero_iff.2 ((he i).norm_lt t ht)⟩
  obtain ⟨i, x, y, f, j, x', y', g, hf, hg, -, -, hfg⟩ := exists_two_isOutermostLeaf hu hd
  refine ⟨i, j, f, g, ⟨⟨hf.continuousOn, hf.injOn⟩, hf.upper, hf.lower⟩,
    ⟨⟨hg.continuousOn, hg.injOn⟩, hg.upper, hg.lower⟩,
    fun z hz => hf.image_subset (hu i) (mem_image_of_mem f hz),
    fun z hz => hg.image_subset (hu j) (mem_image_of_mem g hz),
    fun k => ⟨hf.disjoint_arc k, hg.disjoint_arc k⟩, hfg⟩

end Canon.Sutured
