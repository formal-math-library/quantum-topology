/-
A trivial framed knot of Euclidean 3-space with a positive twist of its framing.
-/
import Canon.Lemmas.Skein.Bracket.Value
import Canon.Lemmas.Skein.Kauffman.Unlink

/-!
# A trivial framed knot and its twist

In Euclidean 3-space there are framed links `L` and `L'` such that `L'` is `L` with one positive
twist of the framing and `L` is isotopic to a trivial framed knot.  The Kauffman bracket of `L`
is `-A² - A⁻²` and that of `L'` is `-A³ (-A² - A⁻²)`.  This pair is the smallest example on which
the framing relation of a skein module can be tested: its two sides are exchanged by no symmetry
of the relations but the passage from `A` to `A⁻¹`.

## Main results

* `Skein.exists_isFramingTwist_isotopic_isTrivialKnot`: the pair, with a trivial framed knot
  isotopic to the first link.
* `Skein.exists_isFramingTwist_bracket_eq`: the pair, with the Kauffman brackets of both links
  over every commutative ring.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere KauffmanSphere.Unlink

/-- In Euclidean 3-space there are framed links `L`, `L'` and `K` such that `L'` is `L` with one
positive twist of the framing, `K` is a trivial framed knot and `L` is isotopic to `K`. -/
theorem exists_isFramingTwist_isotopic_isTrivialKnot :
    ∃ L L' K : FramedLink 𝓘(ℝ, E3) E3,
      IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
        IsTrivialKnot (Manifold.Orientation.euclidean 3) K ∧ L.IsotopicB K := by
  obtain ⟨L, L', hL, -, h⟩ := exists_isFramingTwist_twist (0 : Fin 1 → ℤ) 0
  refine ⟨L, L', annulusLink 1, h, ?_, ?_⟩
  · have h1 := isTrivialUnion_annulusLink 0
    rw [annulusLink_zero] at h1
    exact isTrivialUnion_empty_iff.1 h1
  · rw [skeinClass_twist_zero_framedUnlink 1] at hL
    exact (Quotient.exact hL).symm

/-- In Euclidean 3-space there are framed links `L` and `L'` such that `L'` is `L` with one
positive twist of the framing and, over every commutative ring and for every unit `A`, the
Kauffman bracket of `L` is `-A² - A⁻²` and that of `L'` is `-A³ (-A² - A⁻²)`. -/
theorem exists_isFramingTwist_bracket_eq :
    ∃ L L' : FramedLink 𝓘(ℝ, E3) E3,
      IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
        ∀ (R : Type) [CommRing R] (A : Rˣ),
          (L.bracket A : R) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 ∧
            (L'.bracket A : R) = -(A : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  obtain ⟨L, L', K, h, hK, hLK⟩ := exists_isFramingTwist_isotopic_isTrivialKnot
  refine ⟨L, L', h, fun R _ A => ?_⟩
  have h1 : (L.bracket A : R) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [FramedLink.IsotopicB.bracket_eq A hLK, IsTrivialKnot.bracket_eq A hK]
  exact ⟨h1, by rw [IsFramingTwist.bracket_eq A h, h1]⟩

end Skein
