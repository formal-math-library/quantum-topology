/-
The pushed-in curves `Φ₀`, `Φ₁`, `Φ₃` inserted next to the empty link.
-/
import Canon.Lemmas.Skein.Bracket.Functional
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TwicePuncturedDisc.EllipseTrivial
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcInsert
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace

/-!
# The curves `Φ₀`, `Φ₁`, `Φ₃` next to the empty link

Inserted next to the empty link, the pushed-in boundary curve of the band over one of the arcs
`α₀`, `α₁`, `α₃` of the twice-punctured disc is alone and bounds a disc: its class in the skein
module of the thickened disc is `-(A² + A⁻²) [∅]`.  The class of the empty link is not zero.

## Main results

* `Skein.TwicePuncturedDisc.mk_phiZeroInsert_of_coe_eq`, `mk_phiOneInsert_of_coe_eq`,
  `mk_phiThreeInsert_of_coe_eq`: the class of the link with the curve inserted is the class of
  every framed link with the same underlying set.
* `Skein.TwicePuncturedDisc.mk_phiZeroInsert_empty`, `mk_phiOneInsert_empty`,
  `mk_phiThreeInsert_empty`: the values on the empty link.
* `Skein.TwicePuncturedDisc.mk_empty_ne_zero`: the class of the empty link is not zero.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the empty link in the skein module of the thickened twice-punctured disc over a
nonzero ring is not zero: the Kauffman bracket of the empty link of `ℝ³`, which contains the
thickened disc, is `1`. -/
theorem mk_empty_ne_zero [Nontrivial R] :
    SkeinModule.mk (thickenedOrientation orientation) R A ∅ ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => SkeinModule.bracket A
    (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3) R A
      toSpace x)) h
  simp only [map_zero] at h1
  rw [SkeinModule.map_mk_of_coe_eq contMDiff_toSpace injective_toSpace preserves_toSpace
    (L' := ∅) (by rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty]),
    SkeinModule.bracket_mk, FramedLink.bracket_empty] at h1
  exact one_ne_zero h1

/-- The class of the framed link with the curve `Φ₀` inserted next to `L` is the class of every
framed link whose underlying set is the union of the shrunk copy of `L` and the pushed-in
curve. -/
theorem mk_phiZeroInsert_of_coe_eq
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiZeroShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiZeroBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K :=
  congrArg _ (FramedLink.ext ((coe_phiZeroInsert L).trans hK.symm))

/-- **The curve `Φ₀` inserted next to the empty link** is a trivial knot: its class is
`-(A² + A⁻²) [∅]`. -/
theorem mk_phiZeroInsert_empty :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) :=
  mk_phiZeroBand R A (by rw [coe_phiZeroInsert, FramedLink.coe_empty, image_empty, empty_union])

/-- The class of the framed link with the curve `Φ₁` inserted next to `L` is the class of every
framed link whose underlying set is the union of the shrunk copy of `L` and the pushed-in
curve. -/
theorem mk_phiOneInsert_of_coe_eq
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiOneShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiOneBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K :=
  congrArg _ (FramedLink.ext ((coe_phiOneInsert L).trans hK.symm))

/-- **The curve `Φ₁` inserted next to the empty link** is a trivial knot: its class is
`-(A² + A⁻²) [∅]`. -/
theorem mk_phiOneInsert_empty :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) :=
  mk_phiOneBand R A (by rw [coe_phiOneInsert, FramedLink.coe_empty, image_empty, empty_union])

/-- The class of the framed link with the curve `Φ₃` inserted next to `L` is the class of every
framed link whose underlying set is the union of the shrunk copy of `L` and the pushed-in
curve. -/
theorem mk_phiThreeInsert_of_coe_eq
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K :=
  congrArg _ (FramedLink.ext ((coe_phiThreeInsert L).trans hK.symm))

/-- **The curve `Φ₃` inserted next to the empty link** is a trivial knot: its class is
`-(A² + A⁻²) [∅]`. -/
theorem mk_phiThreeInsert_empty :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) :=
  mk_phiThreeBand R A (by rw [coe_phiThreeInsert, FramedLink.coe_empty, image_empty, empty_union])

end Skein.TwicePuncturedDisc
