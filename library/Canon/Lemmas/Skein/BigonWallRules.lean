/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.NormalForm
import Canon.Lemmas.Skein.BigonWallPicture.CupTop
import Canon.Lemmas.Skein.BigonWallPicture.CapBot
import Canon.Lemmas.Skein.BigonWallPicture.CapTop
import Canon.Lemmas.Skein.BigonWallPicture.CupBot
import Canon.Lemmas.Skein.BigonWallExchange.NormalForm

/-!
# The relations at the walls of a bracket, read in the box

For a bracket `kb` of the stated tangles of the strip (`Skein.Bigon.IsBracket`):

* `Skein.Bigon.IsBracket.exists_insertion_of_isTrivialArcUnion`: a tangle and its union with a
  trivial arc have the values of two framed tangles of the box which are insertions over one
  framed tangle: at the right edge top insertions of the empty word and of a cup, at the left
  edge bottom insertions of the empty word and of a crossing below a cap.

* `Skein.Bigon.IsBracket.exists_insertion_of_isStateExchange`: the members of an exchange of
  states have the values of framed tangles of the box which are insertions over one framed
  tangle: at the right edge top insertions of the empty word (for the two members with the two
  strands, read with the two states exchanged) and of a cap, at the left edge bottom insertions
  of a crossing and of a cup.

The pictures in the box come from the side of the strip
(`Skein.Bigon.IsBracket.exists_wallPicture_of_isTrivialArcUnion`,
`Skein.Bigon.IsBracket.exists_wallPicture_of_isStateExchange`): legs in order, and the same
legs with a turn between two of them.  They are cut out of the box by
`Skein.Bigon.exists_isTopInsertion_cup`, `Skein.Bigon.exists_isBotInsertion_cap`,
`Skein.Bigon.exists_isTopInsertion_cap` and `Skein.Bigon.exists_isBotInsertion_cup`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {w : Rˣ}
  {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}

/-- **The trivial arc in the box.**  A stated tangle `T` of the strip and its union `T'` with a
trivial arc, with the state `μ` at the higher end and `ν` at the lower end, have, for a
bracket, the values of two framed tangles of the box of the following kind.  At the right edge
they are top insertions over one framed tangle `L`, of the empty word and of a cup, and the
ends of the arc are two consecutive letters `ν`, `μ` of the word on the right edge.  At the
left edge they are bottom insertions over one framed tangle `U`, of the empty word and of a
crossing below a cap (on the left edge the higher end comes first along the edge, so the two
legs of the cap cross once on their way to the bottom line), and the ends of the arc are two
consecutive letters `ν`, `μ` of the word on the left edge. -/
theorem IsBracket.exists_insertion_of_isTrivialArcUnion (h : IsBracket w false kb)
    {μ ν : ℤˣ} {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsTrivialArcUnion orientation μ ν T T') :
    (∃ (s p q : List ℤˣ) (aL cL : ℕ) (L : FramedTangleB aL cL) (n m n' m' : ℕ)
      (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
      kb T = boxValue w false B s (p ++ q) ∧ kb T' = boxValue w false B' s (p ++ ν :: μ :: q) ∧
      L.topWord.length = p.length + q.length ∧ IsTopInsertion false L [] B ∧
      IsTopInsertion false L [⟨p.length, .returnRight⟩] B') ∨
    ∃ (t p q : List ℤˣ) (aU cU : ℕ) (U : FramedTangleB aU cU) (n m n' m' : ℕ)
      (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
      kb T = boxValue w false B (p ++ q) t ∧ kb T' = boxValue w false B' (p ++ ν :: μ :: q) t ∧
      U.botWord.length = p.length + q.length ∧ IsBotInsertion false U [] B ∧
      IsBotInsertion false U [⟨p.length, .cross⟩, ⟨p.length, .returnLeft⟩] B' := by
  rcases h.exists_wallPicture_of_isTrivialArcUnion hT with
    ⟨s, p, q, n, m, n', m', B, B', E₀, E₁, e₀, e₁, ζ, z₀, d, hv, hv', hp, hq, hE, hζ, hz, hd,
      hzd, hB, hB', heq⟩ |
    ⟨t, p, q, n, m, n', m', B, B', E₀, E₁, e₀, e₁, ζ, z₀, d, hv, hv', hp, hq, hE, -, hζ, hz,
      hd, hzd, hB, hB', heq⟩
  · obtain ⟨aL, cL, L, B₁, B₁', hi, hi', hL, hins, hins'⟩ :=
      exists_isTopInsertion_cup hE hζ hz hd hzd hB hB' heq
    refine Or.inl ⟨s, p, q, aL, cL, L, n, m, n', m', B₁, B₁', ?_, ?_, ?_, hins, ?_⟩
    · rw [hv]
      exact boxValue_eq_of_freeEndIsotopic w false hi.isotopic.freeEndIsotopic s (p ++ q)
    · rw [hv']
      exact boxValue_eq_of_freeEndIsotopic w false hi'.isotopic.freeEndIsotopic s
        (p ++ ν :: μ :: q)
    · rw [hL, hp, hq]
    · rw [← hp]
      exact hins'
  · obtain ⟨aU, cU, U, B₁, B₁', hi, hi', hU, hins, hins'⟩ :=
      exists_isBotInsertion_cap hE hζ hz hd hzd hB hB' heq
    refine Or.inr ⟨t, p, q, aU, cU, U, n, m, n', m', B₁, B₁', ?_, ?_, ?_, hins, ?_⟩
    · rw [hv]
      exact boxValue_eq_of_freeEndIsotopic w false hi.isotopic.freeEndIsotopic (p ++ q) t
    · rw [hv']
      exact boxValue_eq_of_freeEndIsotopic w false hi'.isotopic.freeEndIsotopic
        (p ++ ν :: μ :: q) t
    · rw [hU, hp, hq]
    · rw [← hp]
      exact hins'

/-- **The exchange of states in the box.**  The members of an exchange of states of the strip:
`T₁` with the state `μ` at the higher and `ν` at the lower of two consecutive ends, `T₂` with
the two states exchanged, `T₃` with a cap in place of the two strands.  For a bracket they have
the values of framed tangles of the box of the following kind.  At the right edge the tangles
`T₁`, `T₂` have one framed tangle `B`, read with the words `p ++ ν :: μ :: q` and
`p ++ μ :: ν :: q` on top, and `T₃` a framed tangle `B'`, which are top insertions over one
framed tangle `L`, of the empty word and of a cap on the two strands.  At the left edge they
are bottom insertions over one framed tangle `U`, of a crossing (on the left edge the higher
end comes first along the edge, so the two strands cross once on their way to the bottom line)
and of a cup in place of the crossing. -/
theorem IsBracket.exists_insertion_of_isStateExchange (h : IsBracket w false kb)
    {μ ν : ℤˣ} {T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    (∃ (s p q : List ℤˣ) (aL cL : ℕ) (L : FramedTangleB aL cL) (n m n' m' : ℕ)
      (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
      kb T₁ = boxValue w false B s (p ++ ν :: μ :: q) ∧
      kb T₂ = boxValue w false B s (p ++ μ :: ν :: q) ∧ kb T₃ = boxValue w false B' s (p ++ q) ∧
      L.topWord.length = p.length + 2 + q.length ∧ IsTopInsertion false L [] B ∧
      IsTopInsertion false L [⟨p.length, .returnLeft⟩] B') ∨
    ∃ (t p q : List ℤˣ) (aU cU : ℕ) (U : FramedTangleB aU cU) (n m n' m' : ℕ)
      (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
      kb T₁ = boxValue w false B (p ++ ν :: μ :: q) t ∧
      kb T₂ = boxValue w false B (p ++ μ :: ν :: q) t ∧ kb T₃ = boxValue w false B' (p ++ q) t ∧
      U.botWord.length = p.length + 2 + q.length ∧
      IsBotInsertion false U [⟨p.length, .cross⟩] B ∧
      IsBotInsertion false U [⟨p.length, .returnRight⟩] B' := by
  rcases h.exists_wallPicture_of_isStateExchange hT with
    ⟨s, p, q, n, m, n', m', B, B', E₀, E₁, e₀, e₁, ζ, z₀, d, hv₁, hv₂, hv₃, hp, hq, hE, hζ, hd,
      hz, hz₀, hB, hB', heq⟩ |
    ⟨t, p, q, n, m, n', m', B, B', E₀, E₁, e₀, e₁, ζ, z₀, d, hv₁, hv₂, hv₃, hp, hq, hE, he, hζ,
      hd, hz, hz₀, hB, hB', heq⟩
  · obtain ⟨aL, cL, L, B₁, B₁', hi, hi', hL, hins, hins'⟩ :=
      exists_isTopInsertion_cap hE hζ hd hz hz₀ hB hB' heq
    refine Or.inl ⟨s, p, q, aL, cL, L, n, m, n', m', B₁, B₁', ?_, ?_, ?_, ?_, hins, ?_⟩
    · rw [hv₁]
      exact boxValue_eq_of_freeEndIsotopic w false hi.isotopic.freeEndIsotopic s
        (p ++ ν :: μ :: q)
    · rw [hv₂]
      exact boxValue_eq_of_freeEndIsotopic w false hi.isotopic.freeEndIsotopic s
        (p ++ μ :: ν :: q)
    · rw [hv₃]
      exact boxValue_eq_of_freeEndIsotopic w false hi'.isotopic.freeEndIsotopic s (p ++ q)
    · rw [hL, hp, hq]
    · rw [← hp]
      exact hins'
  · obtain ⟨aU, cU, U, B₁, B₁', hi, hi', hU, hins, hins'⟩ :=
      exists_isBotInsertion_cup hE he hζ hd hz hz₀ hB hB' heq
    refine Or.inr ⟨t, p, q, aU, cU, U, n, m, n', m', B₁, B₁', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv₁]
      exact boxValue_eq_of_freeEndIsotopic w false hi.isotopic.freeEndIsotopic
        (p ++ ν :: μ :: q) t
    · rw [hv₂]
      exact boxValue_eq_of_freeEndIsotopic w false hi.isotopic.freeEndIsotopic
        (p ++ μ :: ν :: q) t
    · rw [hv₃]
      exact boxValue_eq_of_freeEndIsotopic w false hi'.isotopic.freeEndIsotopic (p ++ q) t
    · rw [hU, hp, hq]
    · rw [← hp]
      exact hins
    · rw [← hp]
      exact hins'

end Skein.Bigon
