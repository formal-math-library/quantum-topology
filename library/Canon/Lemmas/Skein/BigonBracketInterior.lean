/-
The skein relation and the relation of the trivial loop for a bracket of the stated tangles of
the strip, read in the box.
-/
import Canon.Lemmas.Skein.BigonPictureInterior
import Canon.Lemmas.Skein.BigonPictureRegular
import Canon.Lemmas.Skein.BigonStrip.Headlines
import Canon.Lemmas.Skein.BigonStrip.LoopHeadline

/-!
# The interior relations of a bracket, read in the box

For a bracket `kb` of the stated tangles of the strip (`Skein.Bigon.IsBracket`):

* `Skein.Bigon.IsBracket.exists_isMidInsertion_of_isSkeinTriple`: the members of a skein triple
  have values in the box which differ in one slab only: framed tangles with these values are
  middle insertions, over one pair of framed tangles, of a crossing, of the empty word and of a
  cap below a cup;
* `Skein.Bigon.IsBracket.exists_isMidInsertion_of_isTrivialLoopUnion`: a tangle and its union
  with a trivial loop have the values of middle insertions of the empty word and of a cup below
  a cap.

The pictures in the box come from the side of the strip (`Skein.Bigon.exists_isSkeinPicture`,
`Skein.Bigon.exists_loopPicture`); the crossing picture has a regular column
(`Skein.Bigon.IsPictureOn.isRegularColumn`), and the pictures are cut out of the box by
`Skein.Bigon.exists_isMidInsertion_of_isSkeinPicture` and
`Skein.Bigon.exists_isMidInsertion_of_ring`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {w : Rˣ}
  {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}

/-- **The skein relation in the box.**  The members of a skein triple of stated tangles of the
strip have, for a bracket, the values of three framed tangles of the box which are middle
insertions over one pair `U`, `L`: of a crossing, of the empty word, and of a cap below a cup,
on the strands `k`, `k + 1`. -/
theorem IsBracket.exists_isMidInsertion_of_isSkeinTriple (h : IsBracket w false kb)
    {Tp TA TB : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsSkeinTriple orientation Tp TA TB) :
    ∃ (s t : List ℤˣ) (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL)
      (k : ℕ) (np mp nA mA nB mB : ℕ) (Bp : FramedTangleB np mp) (BA : FramedTangleB nA mA)
      (BB : FramedTangleB nB mB),
      kb Tp = boxValue w false Bp s t ∧ kb TA = boxValue w false BA s t ∧
      kb TB = boxValue w false BB s t ∧ k + 2 ≤ L.topWord.length ∧
      IsMidInsertion false U L [⟨k, .cross⟩] Bp ∧ IsMidInsertion false U L [] BA ∧
      IsMidInsertion false U L [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] BB := by
  obtain ⟨s, t, f, g, Z₀, κ, m, a, c, Bp, hm, hc, hroom, hvp, hu⟩ := exists_isSkeinPicture h hT
  -- the scale `1` gives the crossing picture of `Bp`
  obtain ⟨_, _, _, _, _, _, -, -, hpic1⟩ := hu 1 ⟨one_pos, le_rfl⟩
  obtain ⟨u, hu01, hins⟩ :=
    exists_isMidInsertion_of_isSkeinPicture hm hc hroom (hpic1.1.isRegularColumn hc)
  obtain ⟨aA, cA, aB, cB, BA, BB, hvA, hvB, hpic⟩ := hu u hu01
  obtain ⟨aU, cU, aL, cL, U, L, k, Bp', BA', BB', ip, iA, iB, hk, mp, mA, mB⟩ :=
    hins aA cA aB cB BA BB hpic
  refine ⟨s, t, aU, cU, aL, cL, U, L, k, _, _, _, _, _, _, Bp', BA', BB', ?_, ?_, ?_, hk,
    mp, mA, mB⟩
  · rw [hvp]
    exact boxValue_eq_of_freeEndIsotopic w false ip.isotopic.freeEndIsotopic s t
  · rw [hvA]
    exact boxValue_eq_of_freeEndIsotopic w false iA.isotopic.freeEndIsotopic s t
  · rw [hvB]
    exact boxValue_eq_of_freeEndIsotopic w false iB.isotopic.freeEndIsotopic s t

/-- **The trivial loop in the box.**  A stated tangle of the strip and its union with a trivial
loop have, for a bracket, the values of two framed tangles of the box which are middle
insertions over one pair `U`, `L`: of the empty word, and of a cup below a cap at the place
`k`. -/
theorem IsBracket.exists_isMidInsertion_of_isTrivialLoopUnion (h : IsBracket w false kb)
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsTrivialLoopUnion orientation T T') :
    ∃ (s t : List ℤˣ) (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL)
      (k : ℕ) (n m n' m' : ℕ) (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
      kb T = boxValue w false B s t ∧ kb T' = boxValue w false B' s t ∧
      k ≤ L.topWord.length ∧ IsMidInsertion false U L [] B ∧
      IsMidInsertion false U L [⟨k, .returnRight⟩, ⟨k, .returnLeft⟩] B' := by
  obtain ⟨s, t, f, g, Z₀, κ, a, c, B, hc, hroom, hv, hfree, hu⟩ := exists_loopPicture h hT
  obtain ⟨u, hu01, hins⟩ := exists_isMidInsertion_of_ring hc hroom hfree
  obtain ⟨a', c', B', hv', hring, e⟩ := hu u hu01
  obtain ⟨aU, cU, aL, cL, U, L, k, B₀, B₀', i, i', hk, m₀, m₀'⟩ := hins a' c' B' hring e
  refine ⟨s, t, aU, cU, aL, cL, U, L, k, _, _, _, _, B₀, B₀', ?_, ?_, hk, m₀, m₀'⟩
  · rw [hv]
    exact boxValue_eq_of_freeEndIsotopic w false i.isotopic.freeEndIsotopic s t
  · rw [hv']
    exact boxValue_eq_of_freeEndIsotopic w false i'.isotopic.freeEndIsotopic s t

end Skein.Bigon
