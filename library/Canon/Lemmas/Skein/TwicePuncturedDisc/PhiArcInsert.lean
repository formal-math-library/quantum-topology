/-
Inserting the pushed-in curves `Φ₀`, `Φ₁`, `Φ₃` next to a framed link.
-/
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiOneShrink
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeShrink
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiZeroShrink

/-!
# Inserting the curves `Φ₀`, `Φ₁`, `Φ₃` next to a link

For each of the arcs `α₀`, `α₁`, `α₃` of the twice-punctured disc, the union of the shrunk copy
of a framed link with the band of the pushed-in boundary curve of the band over the arc is a
framed link, since the band does not meet the range of the shrinking.  Its class in the skein
module depends only on the class of the link: the assignment respects isotopy, the skein
relation of a crossing and the relation of the trivial knot.  These are the facts that make the
operators of the three curves well defined.

## Main definitions and results

* `Skein.TwicePuncturedDisc.phiZeroInsert`, `phiOneInsert`, `phiThreeInsert`: the framed links
  with the curve inserted.
* `mk_phiZeroInsert_eq_of_isotopic`, `mk_phiZeroInsert_skeinTriple`,
  `mk_phiZeroInsert_trivialUnion`, and the same for `Φ₁` and `Φ₃`: the class respects isotopy
  and the skein relations.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The framed links -/

/-- The framed link obtained by inserting the curve `Φ₀` next to the framed link `L`: the union
of the shrunk copy `phiZeroShrink '' L` of the link with the band of the pushed-in curve. -/
def phiZeroInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨phiZeroShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
      bandSet fun _ : Fin 1 => phiZeroBand,
    L.exists_coe_eq_image_union contMDiff_phiZeroShrink injective_phiZeroShrink
      preserves_phiZeroShrink isBandFamily_phiZeroBand disjoint_range_phiZeroShrink⟩

/-- The underlying set of the framed link with the curve inserted. -/
theorem coe_phiZeroInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    (phiZeroInsert L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiZeroShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiZeroBand :=
  rfl

/-- The framed link obtained by inserting the curve `Φ₁` next to the framed link `L`: the union
of the shrunk copy `phiOneShrink '' L` of the link with the band of the pushed-in curve. -/
def phiOneInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨phiOneShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
      bandSet fun _ : Fin 1 => phiOneBand,
    L.exists_coe_eq_image_union contMDiff_phiOneShrink injective_phiOneShrink
      preserves_phiOneShrink isBandFamily_phiOneBand disjoint_range_phiOneShrink⟩

/-- The underlying set of the framed link with the curve inserted. -/
theorem coe_phiOneInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    (phiOneInsert L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiOneShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiOneBand :=
  rfl

/-- The framed link obtained by inserting the curve `Φ₃` next to the framed link `L`: the union
of the shrunk copy `phiThreeShrink '' L` of the link with the band of the pushed-in curve. -/
def phiThreeInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨phiThreeShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
      bandSet fun _ : Fin 1 => phiThreeBand,
    L.exists_coe_eq_image_union contMDiff_phiThreeShrink injective_phiThreeShrink
      preserves_phiThreeShrink isBandFamily_phiThreeBand disjoint_range_phiThreeShrink⟩

/-- The underlying set of the framed link with the curve inserted. -/
theorem coe_phiThreeInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    (phiThreeInsert L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand :=
  rfl

variable (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The classes for the curve `Φ₀` -/


/-- Inserting the curve `Φ₀` next to isotopic framed links gives framed links with the same
class. -/
theorem mk_phiZeroInsert_eq_of_isotopic
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : L.IsotopicB L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L') :=
  SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.IsotopicB.of_image_union contMDiff_phiZeroShrink injective_phiZeroShrink
      preserves_phiZeroShrink isBandFamily_phiZeroBand disjoint_range_phiZeroShrink h _ _
      (coe_phiZeroInsert L) (coe_phiZeroInsert L'))

/-- Inserting the curve `Φ₀` next to the three framed links of a skein triple gives a skein
triple, so that the classes satisfy the skein relation. -/
theorem mk_phiZeroInsert_skeinTriple
    {Lp L0 Li : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation orientation) Lp L0 Li) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert Lp) =
      (A : R) • SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L0) +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert Li) :=
  SkeinModule.mk_skeinTriple _ R A
    (h.of_image_union contMDiff_phiZeroShrink injective_phiZeroShrink preserves_phiZeroShrink
      isBandFamily_phiZeroBand disjoint_range_phiZeroShrink (coe_phiZeroInsert Lp)
      (coe_phiZeroInsert L0) (coe_phiZeroInsert Li))

/-- Inserting the curve `Φ₀` next to a framed link and next to its union with a trivial framed
knot gives a framed link and its union with a trivial framed knot, so that the classes satisfy
the relation of the trivial knot. -/
theorem mk_phiZeroInsert_trivialUnion
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation orientation) L L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L') =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L)) :=
  SkeinModule.mk_trivialUnion _ R A
    (h.of_image_union contMDiff_phiZeroShrink injective_phiZeroShrink preserves_phiZeroShrink
      disjoint_range_phiZeroShrink (coe_phiZeroInsert L) (coe_phiZeroInsert L'))

/-! ### The classes for the curve `Φ₁` -/


/-- Inserting the curve `Φ₁` next to isotopic framed links gives framed links with the same
class. -/
theorem mk_phiOneInsert_eq_of_isotopic
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : L.IsotopicB L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L') :=
  SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.IsotopicB.of_image_union contMDiff_phiOneShrink injective_phiOneShrink
      preserves_phiOneShrink isBandFamily_phiOneBand disjoint_range_phiOneShrink h _ _
      (coe_phiOneInsert L) (coe_phiOneInsert L'))

/-- Inserting the curve `Φ₁` next to the three framed links of a skein triple gives a skein
triple, so that the classes satisfy the skein relation. -/
theorem mk_phiOneInsert_skeinTriple
    {Lp L0 Li : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation orientation) Lp L0 Li) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert Lp) =
      (A : R) • SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L0) +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert Li) :=
  SkeinModule.mk_skeinTriple _ R A
    (h.of_image_union contMDiff_phiOneShrink injective_phiOneShrink preserves_phiOneShrink
      isBandFamily_phiOneBand disjoint_range_phiOneShrink (coe_phiOneInsert Lp)
      (coe_phiOneInsert L0) (coe_phiOneInsert Li))

/-- Inserting the curve `Φ₁` next to a framed link and next to its union with a trivial framed
knot gives a framed link and its union with a trivial framed knot, so that the classes satisfy
the relation of the trivial knot. -/
theorem mk_phiOneInsert_trivialUnion
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation orientation) L L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L') =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L)) :=
  SkeinModule.mk_trivialUnion _ R A
    (h.of_image_union contMDiff_phiOneShrink injective_phiOneShrink preserves_phiOneShrink
      disjoint_range_phiOneShrink (coe_phiOneInsert L) (coe_phiOneInsert L'))

/-! ### The classes for the curve `Φ₃` -/


/-- Inserting the curve `Φ₃` next to isotopic framed links gives framed links with the same
class. -/
theorem mk_phiThreeInsert_eq_of_isotopic
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : L.IsotopicB L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L') :=
  SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.IsotopicB.of_image_union contMDiff_phiThreeShrink injective_phiThreeShrink
      preserves_phiThreeShrink isBandFamily_phiThreeBand disjoint_range_phiThreeShrink h _ _
      (coe_phiThreeInsert L) (coe_phiThreeInsert L'))

/-- Inserting the curve `Φ₃` next to the three framed links of a skein triple gives a skein
triple, so that the classes satisfy the skein relation. -/
theorem mk_phiThreeInsert_skeinTriple
    {Lp L0 Li : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation orientation) Lp L0 Li) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert Lp) =
      (A : R) • SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L0) +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert Li) :=
  SkeinModule.mk_skeinTriple _ R A
    (h.of_image_union contMDiff_phiThreeShrink injective_phiThreeShrink preserves_phiThreeShrink
      isBandFamily_phiThreeBand disjoint_range_phiThreeShrink (coe_phiThreeInsert Lp)
      (coe_phiThreeInsert L0) (coe_phiThreeInsert Li))

/-- Inserting the curve `Φ₃` next to a framed link and next to its union with a trivial framed
knot gives a framed link and its union with a trivial framed knot, so that the classes satisfy
the relation of the trivial knot. -/
theorem mk_phiThreeInsert_trivialUnion
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation orientation) L L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L') =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L)) :=
  SkeinModule.mk_trivialUnion _ R A
    (h.of_image_union contMDiff_phiThreeShrink injective_phiThreeShrink preserves_phiThreeShrink
      disjoint_range_phiThreeShrink (coe_phiThreeInsert L) (coe_phiThreeInsert L'))

end Skein.TwicePuncturedDisc
