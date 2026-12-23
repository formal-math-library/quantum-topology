/-
Tangles of the cylinder which run along the chords near their ends are transverse.
-/
import Canon.Lemmas.Skein.RelKauffman.StackBand
import Canon.Skein.RelativeKauffman

/-!
# Tangles that are straight near their ends are transverse to the boundary

A relative framed link of the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1` which runs along the chords
parallel to the second coordinate axis near its ends (`Skein.IsStraight`) leaves the boundary at
once.  So its ends lie on the lateral surface, strictly between the two lids and off the plane
`y = 0`, where the chords are transverse to the lateral surface.

## Main results

* `Skein.IsRelLinkParam.isTransverseToBoundary_of_isStraight`: the rectangles are transverse.
* `Skein.IsStraightLink.isDirectedRelLink`: the tangle is a relative framed link that respects the
  directions of its framed points.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Skein

/-- The coordinates of a point of a chord. -/
theorem chordPoint_apply (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    chordPoint s p 0 = p 0 ∧ chordPoint s p 1 = (1 - s) * p 1 ∧ chordPoint s p 2 = p 2 := by
  simp [chordPoint]

/-- **Straight rectangles are transverse.**  The rectangles of a relative framed link of the
cylinder that run along the chords over their ends, to a positive depth, are transverse to the
boundary of the cylinder. -/
theorem IsRelLinkParam.isTransverseToBoundary_of_isStraight {k n m : ℕ}
    {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ b a)
    {d : ℝ} (hd : 0 < d) (hs : IsStraight d a) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} a := by
  obtain ⟨-, -, hsm, -, -, -, hbd, -, -⟩ := hp
  have he0 : 0 < min d (1 / 2) := lt_min hd (by norm_num)
  have he1 : min d (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hed : min d (1 / 2) ∈ Icc (0 : ℝ) d := ⟨he0.le, min_le_left _ _⟩
  -- an end point whose chord leaves the boundary
  have key : ∀ q : EuclideanSpace ℝ (Fin 3),
      q ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} →
      chordPoint (min d (1 / 2)) q ∉ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} →
      q 0 ^ 2 + q 1 ^ 2 = 1 ∧ 0 < q 2 ∧ q 2 < 1 ∧ q 1 ≠ 0 := by
    intro q hq hc
    rw [StackBand.mem_regionBoundary_cyl_iff] at hq hc
    obtain ⟨c0, c1, c2⟩ := chordPoint_apply (min d (1 / 2)) q
    rw [c0, c1, c2] at hc
    obtain ⟨⟨hq0, hz0, hz1⟩, hq⟩ := hq
    have hsq : (1 - min d (1 / 2)) ^ 2 * q 1 ^ 2 ≤ 1 * q 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hin : q 0 ^ 2 + ((1 - min d (1 / 2)) * q 1) ^ 2 ≤ 1 := by
      rw [mul_pow]
      linarith
    have hlid : ¬ (q 2 = 0 ∨ q 2 = 1) := fun h => hc ⟨⟨hin, hz0, hz1⟩, Or.inr h⟩
    have hside := hq.resolve_right hlid
    rw [not_or] at hlid
    refine ⟨hside, lt_of_le_of_ne hz0 (Ne.symm hlid.1), lt_of_le_of_ne hz1 hlid.2, fun h => ?_⟩
    refine hc ⟨⟨hin, hz0, hz1⟩, Or.inl ?_⟩
    rw [← hside, h, mul_zero]
  refine StackBand.isTransverseToBoundary_of_chords hsm one_pos hd ?_ fun j s hs' t ht => ?_
  · -- the end points lie on the lateral surface, off the plane `y = 0`
    rintro j s (rfl | rfl) t ht
    · refine key _ ((hbd j (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2.2 (Or.inl rfl)) ?_
      rw [← (hs j _ hed t ht).1, (hbd j (min d (1 / 2), t) ⟨⟨he0.le, he1.le⟩, ht⟩).2]
      exact fun h => h.elim he0.ne' he1.ne
    · refine key _ ((hbd j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩).2.2 (Or.inr rfl)) ?_
      rw [← (hs j _ hed t ht).2, (hbd j (1 - min d (1 / 2), t) ⟨⟨by linarith, by linarith⟩, ht⟩).2]
      exact fun h => h.elim (fun h => by simp only at h; linarith)
        fun h => by simp only at h; linarith
  · obtain ⟨h1, h2⟩ := hs j s hs' t ht
    rw [h1, h2, one_mul]
    obtain ⟨c0, c1, -⟩ := chordPoint_apply s (a j (0, t))
    obtain ⟨d0, d1, -⟩ := chordPoint_apply s (a j (1, t))
    exact ⟨⟨c0, c1⟩, d0, d1⟩

/-- **A tangle that is straight near its ends is transverse.**  It is a relative framed link of the
cylinder that respects the directions of its framed points. -/
theorem IsStraightLink.isDirectedRelLink {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : ℝ} (hd : 0 < d) {L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStraightLink ξ d L) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ L := by
  obtain ⟨n, m, b, a, hp, hs, hL⟩ := h
  exact hL ▸ hp.isDirectedRelLink (hp.isTransverseToBoundary_of_isStraight hd hs)

end Skein
