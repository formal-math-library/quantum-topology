/-
The relative Kauffman skein module of the cylinder: straight representatives for stackable
framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StraightClass

/-!
# Straight representatives of relative links with stackable framed points

The results of `Canon.Lemmas.Skein.RelativeKauffman.Stacking.StraightClass` for framed points on
the two lines `x = 0`, `y = ±1` of the lateral surface of the cylinder
(`Skein.RelKauffmanCylinder.IsStackPts`): every relative link is isotopic to a straight one, two
straight links of one class are joined by families of straight links, and the three relations of
the skein module have straight representatives.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- Stackable framed points lie off the plane `y = 0`. -/
theorem IsStackPts.ne_zero (hξ : IsStackPts ξ) (i : Fin k) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i t 1 ≠ 0 := by
  intro h
  have h1 := hξ.side i t ht
  rw [hξ.line i t ht, h] at h1
  norm_num at h1

/-- Every relative link of the cylinder with stackable framed points is isotopic to a straight
one. -/
theorem IsStackPts.exists_isStraightLink (hξ : IsStackPts ξ) {L : Set E3}
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) :
    ∃ (d : ℝ) (L' : Set E3), 0 < d ∧ IsStraightLink ξ d L' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L' :=
  RelKauffmanCylinder.exists_isStraightLink ξ hξ.framed hξ.side hξ.ne_zero hξ.lid hL

/-- Two straight relative links of one isotopy class are joined by a chain of families of
straight links, all to one positive depth. -/
theorem IsStackPts.exists_eqvGen_straightStep (hξ : IsStackPts ξ)
    {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hL : IsStraightLink ξ d₁ L.1) (hL' : IsStraightLink ξ d₂ L'.1)
    (h : (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L') :
    ∃ d : ℝ, 0 < d ∧ Relation.EqvGen (StraightStep ξ d) L.1 L'.1 :=
  RelKauffmanCylinder.exists_eqvGen_straightStep ξ hξ.framed hξ.side hξ.ne_zero hξ.lid hd₁ hd₂
    hL hL' h

/-- Every Kauffman quadruple of relative links with stackable framed points is, link by link,
isotopic to a quadruple of straight links. -/
theorem IsStackPts.exists_isStraightQuadruple (hξ : IsStackPts ξ)
    (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {Lp Lm L0 Li : Set E3}
    (h : Directed.IsRelKauffmanQuadruple o cyl ξ Lp Lm L0 Li) :
    ∃ (d : ℝ) (Lp' Lm' L0' Li' : Set E3), 0 < d ∧ IsStraightQuadruple o ξ d Lp' Lm' L0' Li' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Lp Lp' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Lm Lm' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L0 L0' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Li Li' :=
  RelKauffmanCylinder.exists_isStraightQuadruple ξ hξ.framed hξ.side hξ.ne_zero hξ.lid o h

/-- Every twist of the framing of a relative link with stackable framed points is, link by link,
isotopic to a twist between straight links. -/
theorem IsStackPts.exists_isStraightTwist (hξ : IsStackPts ξ)
    (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {L L' : Set E3}
    (h : Directed.IsRelFramingTwist o cyl ξ L L') :
    ∃ (d : ℝ) (K K' : Set E3), 0 < d ∧ IsStraightTwist o ξ d K K' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L K ∧ Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L' K' :=
  RelKauffmanCylinder.exists_isStraightTwist ξ hξ.framed hξ.side hξ.ne_zero hξ.lid o h

/-- Every union of a relative link with stackable framed points and a trivial component is, link
by link, isotopic to such a union of straight links. -/
theorem IsStackPts.exists_isStraightTrivialUnion (hξ : IsStackPts ξ)
    (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {L L' : Set E3}
    (h : Directed.IsRelTrivialUnion o cyl ξ L L') :
    ∃ (d : ℝ) (K K' : Set E3), 0 < d ∧ IsStraightTrivialUnion o ξ d K K' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L K ∧ Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L' K' :=
  RelKauffmanCylinder.exists_isStraightTrivialUnion ξ hξ.framed hξ.side hξ.ne_zero hξ.lid o h

end RelKauffmanCylinder

end Skein
