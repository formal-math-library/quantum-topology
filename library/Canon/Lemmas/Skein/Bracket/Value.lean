/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.SelfWritheLoop
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.Kauffman.TrivialCircle
import Canon.Lemmas.Skein.Kauffman.TrivialUnion
import Canon.Lemmas.Skein.Kauffman.Twist

/-!
# The Kauffman bracket of framed links of Euclidean 3-space

Let `A` be a unit of a commutative ring.  For a framed link `L` of `ℝ³` with total framing
`f(L)`, and a code `P` of `L` with Kauffman state sum `⟨P⟩` and with sum `s(P)` of the signs of
the crossings of a component with itself, the element

`(-A ^ 3) ^ (f(L) - s(P)) * ⟨P⟩`

does not depend on the code.  It is the Kauffman bracket of the framed link: an isotopy invariant
with value `1` on the empty link, which is multiplied by `-A ^ 3` by a positive twist of the
framing and by `-A ^ 2 - A⁻¹ ^ 2` when a trivial framed knot is added.

## Main definitions and statements

* `Skein.FramedLink.bracket A L`: the Kauffman bracket of the framed link `L` of `ℝ³` at `A`.
* `Skein.FramedLink.bracket_eq_of_isCode`: it is given by the formula for every code of `L`.
* `Skein.FramedLink.bracket_empty`, `Skein.FramedLink.IsotopicB.bracket_eq`,
  `Skein.IsFramingTwist.bracket_eq`, `Skein.IsTrivialUnion.bracket_eq`,
  `Skein.IsTrivialKnot.bracket_eq`: its value on the empty link and on a trivial framed knot, and
  its behaviour under isotopy, a twist of the framing and an added trivial component.
-/

open scoped Manifold ContDiff

open Diagram LinkPoly LinkPoly.KauffmanDescent Skein.KauffmanSphere

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R]

namespace FramedLink

/-- The chosen code of a framed link of `ℝ³` is a code of the framed link. -/
theorem isCode_coreCode (L : FramedLink 𝓘(ℝ, E3) E3) : IsCode L L.coreCode := by
  obtain ⟨n, b, hb, o, h, hP⟩ := L.exists_coreCode.choose_spec
  exact ⟨n, b, hb, o, h, hP⟩

/-- The empty framed link of `ℝ³` has total framing `0`. -/
theorem framing_empty : (∅ : FramedLink 𝓘(ℝ, E3) E3).framing = 0 := by
  obtain ⟨n, b, hb, h⟩ := (∅ : FramedLink 𝓘(ℝ, E3) E3).exists_bands
  have hn : n = 0 := by
    by_contra hn
    have hmem : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSet b := ⟨_, 0, 0, by simp, rfl⟩
    rw [← h] at hmem
    exact hmem
  subst hn
  exact FramedLink.framing_eq_of_framingIntegral_eq _ hb h (z := 0) (by simp [framingIntegral])

/-- The Kauffman bracket of a framed link `L` of `ℝ³` at a unit `A` of a commutative ring: the
element `(-A ^ 3) ^ (f(L) - s(P)) * ⟨P⟩`, where `P` is a code of `L`, `⟨P⟩` is its Kauffman state
sum at `A`, `f(L)` is the total framing of `L` and `s(P)` is the sum of the signs of the crossings
of a component of `P` with itself. -/
def bracket (A : Rˣ) (L : FramedLink 𝓘(ℝ, E3) E3) : R :=
  (((-A ^ 3) ^ (L.framing - selfWrithe L.coreCode) : Rˣ) : R) * bracketAt A L.coreCode

end FramedLink

namespace KauffmanSphere

/-- A code without crossings has no crossing of a component with itself. -/
theorem selfWrithe_eq_zero_of_numCrossings_eq_zero {P : PD} (h : P.numCrossings = 0) :
    selfWrithe P = 0 := by
  have hc : IsEmpty P.Crossing := by
    rw [show P.Crossing = Fin P.numCrossings from rfl, h]
    infer_instance
  rw [selfWrithe]
  exact Finset.sum_of_isEmpty _

/-- The Kauffman state sum corrected by the sum of the signs of the crossings of a component with
itself is the same on any two codes of a framed link. -/
theorem IsCode.bracketAt_mul_eq (A : Rˣ) {L : FramedLink 𝓘(ℝ, E3) E3} {P P' : PD}
    (h : IsCode L P) (h' : IsCode L P') :
    (((-A ^ 3) ^ (-selfWrithe P) : Rˣ) : R) * bracketAt A P =
      (((-A ^ 3) ^ (-selfWrithe P') : Rˣ) : R) * bracketAt A P' := by
  by_cases hL : L = ∅
  · subst hL
    obtain ⟨h0, h1⟩ := h.eq_zero_of_empty
    obtain ⟨h0', h1'⟩ := h'.eq_zero_of_empty
    rw [selfWrithe_eq_zero_of_numCrossings_eq_zero h0,
      selfWrithe_eq_zero_of_numCrossings_eq_zero h0', bracketAt_of_numCrossings_eq_zero A P h0,
      bracketAt_of_numCrossings_eq_zero A P' h0', h1, h1']
  · have hp : 0 < P.numCrossings ∨ 0 < P.loops := by
      have := h.pos hL
      omega
    have hp' : 0 < P'.numCrossings ∨ 0 < P'.loops := by
      have := h'.pos hL
      omega
    rw [← delta_mul_normBracket A P hp, ← delta_mul_normBracket A P' hp', mul_left_comm,
      IsCode.lambda_mul_eq (isKauffmanLambda_normBracket A) h h', mul_left_comm]

end KauffmanSphere

namespace FramedLink

/-- **The Kauffman bracket of a framed link from any code.**  The Kauffman bracket of a framed
link `L` of `ℝ³` is `(-A ^ 3) ^ (f(L) - s(P)) * ⟨P⟩` for every code `P` of `L`, where `f(L)` is the
total framing and `s(P)` the sum of the signs of the crossings of a component of `P` with
itself. -/
theorem bracket_eq_of_isCode (A : Rˣ) {L : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P) :
    bracket A L = (((-A ^ 3) ^ (L.framing - selfWrithe P) : Rˣ) : R) * bracketAt A P := by
  rw [bracket, sub_eq_add_neg, zpow_add, sub_eq_add_neg, zpow_add, Units.val_mul, Units.val_mul,
    mul_assoc, mul_assoc, IsCode.bracketAt_mul_eq A L.isCode_coreCode h]

/-- The Kauffman bracket of the empty link is `1`. -/
@[simp]
theorem bracket_empty (A : Rˣ) : bracket A (∅ : FramedLink 𝓘(ℝ, E3) E3) = (1 : R) := by
  obtain ⟨h0, h1⟩ := (isCode_coreCode (∅ : FramedLink 𝓘(ℝ, E3) E3)).eq_zero_of_empty
  rw [bracket, framing_empty, selfWrithe_eq_zero_of_numCrossings_eq_zero h0, sub_zero, zpow_zero,
    Units.val_one, one_mul, bracketAt_of_numCrossings_eq_zero A _ h0, h1, pow_zero]

/-- **The Kauffman bracket is an isotopy invariant** of framed links of `ℝ³`. -/
theorem IsotopicB.bracket_eq (A : Rˣ) {L L' : FramedLink 𝓘(ℝ, E3) E3} (h : L.IsotopicB L') :
    (bracket A L : R) = bracket A L' := by
  have hP := L.isCode_coreCode
  rw [bracket_eq_of_isCode A hP, bracket_eq_of_isCode A (hP.of_isotopic h), h.framing_eq]

end FramedLink

/-- **The framing relation for the Kauffman bracket.**  A positive twist of the framing multiplies
the Kauffman bracket of a framed link of `ℝ³` by `-A ^ 3`. -/
theorem IsFramingTwist.bracket_eq (A : Rˣ) {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    (L'.bracket A : R) = -(A : R) ^ 3 * L.bracket A := by
  have hP := L.isCode_coreCode
  rw [FramedLink.bracket_eq_of_isCode A hP,
    FramedLink.bracket_eq_of_isCode A (IsFramingTwist.isCode h hP), IsFramingTwist.framing_eq h,
    add_sub_right_comm, zpow_add, zpow_one, Units.val_mul, Units.val_neg,
    Units.val_pow_eq_pow_val]
  ring

/-- A trivial framed knot added to a framed link of `ℝ³` multiplies its Kauffman bracket by
`-A ^ 2 - A⁻¹ ^ 2`. -/
theorem IsTrivialUnion.bracket_eq (A : Rˣ) {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsTrivialUnion (Manifold.Orientation.euclidean 3) L L') :
    (L'.bracket A : R) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * L.bracket A := by
  have hP := L.isCode_coreCode
  have hloop : bracketAt A L.coreCode.addLoop =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * bracketAt A L.coreCode := by
    have := bracketAt_loops_add A L.coreCode 1
    rwa [pow_one] at this
  rw [FramedLink.bracket_eq_of_isCode A hP,
    FramedLink.bracket_eq_of_isCode A (IsTrivialUnion.isCode_addLoop h hP),
    IsTrivialUnion.framing_eq h, selfWrithe_addLoop, hloop, mul_left_comm]

/-- The Kauffman bracket of a trivial framed knot of `ℝ³` is `-A ^ 2 - A⁻¹ ^ 2`. -/
theorem IsTrivialKnot.bracket_eq (A : Rˣ) {T : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    (T.bracket A : R) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [IsTrivialUnion.bracket_eq A (isTrivialUnion_empty_iff.2 h), FramedLink.bracket_empty,
    mul_one]

end Skein
