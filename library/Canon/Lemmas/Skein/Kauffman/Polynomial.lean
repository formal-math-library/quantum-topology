/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.QuadrupleCodes
import Canon.Lemmas.Skein.Kauffman.Twist
import Canon.Lemmas.Skein.Kauffman.TrivialCircle
import Canon.Lemmas.Skein.Kauffman.TrivialUnion
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.KauffmanFunction
import Canon.Lemmas.Skein.Bracket.Value
import Canon.Lemmas.LinkPoly.KauffmanAddLoop

/-!
# The Kauffman polynomial of framed links of `ℝ³`

For units `a`, `x` of a commutative ring there is a function on the framed links of `ℝ³` which is
an isotopy invariant, takes the value `1` on the trivial framed knot, is multiplied by `a` by a
positive twist of the framing, and satisfies the Kauffman skein relation.  Its value on a
nonempty framed link `L` is `a ^ (f - s) * Λ(P)` for any code `P` of `L`, where `f` is the total
framing of `L`, `s` the self-writhe of `P` and `Λ` Kauffman's invariant of regular isotopy of
link diagrams.  A trivial component multiplies it by `(a + a⁻¹) x⁻¹ - 1`.

## Main results

* `Skein.KauffmanSphere.isKauffmanPolynomial_kauffman`: every Kauffman invariant of regular
  isotopy of diagrams gives a Kauffman polynomial of framed links of `ℝ³`.
* `Skein.KauffmanSphere.exists_isKauffmanPolynomial_euclidean`: the Kauffman polynomial of
  framed links of `ℝ³` exists, and a trivial component multiplies it by `(a + a⁻¹) x⁻¹ - 1`.
-/

open scoped Manifold ContDiff Topology

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **From diagrams to framed links.**  For every invariant `Λ` of regular isotopy of link
diagrams which obeys Kauffman's rules at `a` and `x`, the function on the framed links of `ℝ³`
whose value on a nonempty link `L` is `a ^ (f - s) * Λ(P)`, for any code `P` of `L` with
self-writhe `s` and `f` the total framing of `L`, is a Kauffman polynomial of framed links. -/
theorem isKauffmanPolynomial_kauffman {R : Type*} [CommRing R] {a x : Rˣ} {Λ : PD → R}
    (hΛ : IsKauffmanLambda a (x : R) Λ) :
    IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x (FramedLink.kauffman a Λ) := by
  have hval := fun {L : FramedLink 𝓘(ℝ, E3) E3} (hL : L ≠ ∅) {P : PD} (hP : IsCode L P) =>
    kauffman_eq_of_isCode hΛ hP hL
  refine ⟨fun L L' h => h.kauffman_eq hΛ, ?_, ?_, ?_⟩
  · -- the trivial knot
    intro T hT
    have hU := isTrivialUnion_empty_iff.2 hT
    obtain ⟨P, hP⟩ := exists_isCode (∅ : FramedLink 𝓘(ℝ, E3) E3)
    obtain ⟨h0, h1⟩ := hP.eq_zero_of_empty
    have hT0 : T ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty hU.nonempty
    have hsw : selfWrithe P = 0 := by
      have hc : IsEmpty P.Crossing := by
        rw [show P.Crossing = Fin P.numCrossings from rfl, h0]
        infer_instance
      rw [selfWrithe]
      exact Finset.sum_of_isEmpty _
    rw [hval hT0 (IsTrivialUnion.isCode_addLoop hU hP), IsTrivialUnion.framing_eq hU,
      FramedLink.framing_empty, selfWrithe_addLoop, hsw, sub_zero, zpow_zero, Units.val_one,
      one_mul]
    exact hΛ.2.1 _ h0 (by show P.loops + 1 = 1; rw [h1])
  · -- the twist
    intro L L' h
    obtain ⟨P, hP⟩ := exists_isCode L
    have hL : L ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty h.coe_nonempty.1
    have hL' : L' ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty h.coe_nonempty.2
    rw [hval hL hP, hval hL' (IsFramingTwist.isCode h hP), IsFramingTwist.framing_eq h,
      add_sub_right_comm, zpow_add, zpow_one, Units.val_mul,
      mul_comm ((a ^ (L.framing - selfWrithe P) : Rˣ) : R), mul_assoc]
  · -- the quadruple
    intro Lp Lm L0 Li h
    obtain ⟨hp, hm, h0, hi⟩ := h.coe_nonempty
    obtain ⟨P, c, β, cp, cm, c0, ci, em, e0, ei⟩ := exists_isCode_of_isKauffmanQuadruple h
    rw [hval (FramedLink.ne_empty_of_coe_nonempty hp) cp,
      hval (FramedLink.ne_empty_of_coe_nonempty hm) cm,
      hval (FramedLink.ne_empty_of_coe_nonempty h0) c0,
      hval (FramedLink.ne_empty_of_coe_nonempty hi) ci, em, e0, ei, ← mul_add, ← mul_add,
      mul_left_comm]
    congr 1
    cases β with
    | false =>
      exact (isKauffmanLambda_iff.1 hΛ).2.2.2.2 P _ _ _ ⟨c, rfl, rfl, rfl⟩
    | true =>
      rw [add_comm (Λ (P.resolve c true))]
      exact (isKauffmanLambda_iff.1 hΛ).2.2.2.2 P _ _ _ ⟨c, rfl, rfl, rfl⟩

/-- **The Kauffman polynomial of framed links of `ℝ³`.**  For units `a`, `x` of a commutative ring
there is a Kauffman polynomial on the framed links of `ℝ³`, and it is multiplied by
`(a + a⁻¹) x⁻¹ - 1` when a trivial component is added to a nonempty link. -/
theorem exists_isKauffmanPolynomial_euclidean {R : Type*} [CommRing R] (a x : Rˣ) :
    ∃ F : FramedLink 𝓘(ℝ, E3) E3 → R,
      IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ∧
        ∀ L L' : FramedLink 𝓘(ℝ, E3) E3, L ≠ ∅ →
          IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
            F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L := by
  set δ : R := ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1 with hδ
  have hzδ : (x : R) * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R) := by
    rw [hδ, sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨Λ, hΛ, hloop⟩ := exists_isKauffmanLambda_addLoop a (x : R) δ hzδ
  refine ⟨FramedLink.kauffman a Λ, isKauffmanPolynomial_kauffman hΛ, fun L L' hL h => ?_⟩
  -- a trivial component
  obtain ⟨P, hP⟩ := exists_isCode L
  have hL' : L' ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty h.nonempty
  rw [kauffman_eq_of_isCode hΛ hP hL,
    kauffman_eq_of_isCode hΛ (IsTrivialUnion.isCode_addLoop h hP) hL',
    IsTrivialUnion.framing_eq h, selfWrithe_addLoop, hloop P hP.isPlanar (hP.pos hL),
    mul_left_comm]

end KauffmanSphere

end Skein
