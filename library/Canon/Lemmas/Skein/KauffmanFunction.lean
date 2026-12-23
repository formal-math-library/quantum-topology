/-
Kauffman's polynomial of framed links in Euclidean 3-space, from Kauffman's invariant of regular
isotopy of link diagrams.
-/
import Canon.Lemmas.Skein.CoreLink
import Canon.Lemmas.Skein.EmptyLink
import Canon.Lemmas.Skein.FramingPushoff
import Canon.Lemmas.LinkPoly.KauffmanLink
import Canon.Lemmas.Diagram.ExistsCode

/-!
# Kauffman's polynomial of framed links in `ℝ³`

Let `Λ` be Kauffman's invariant of regular isotopy of link diagrams with parameters `a`, `z`.
For a framed link `L` of Euclidean 3-space, swept out by a family of bands `b`, let `P` be a code
of the link of cores of `b`, let `f(L)` be the total framing of `L` and `s(P)` the sum of the
signs of the crossings of a component of `P` with itself.  Then

`a ^ (f(L) - s(P)) * Λ(P)`

depends only on the isotopy class of `L`.

* `Skein.FramedLink.kauffman a Λ L`: this element, computed from a chosen family of bands and a
  chosen code, and `0` for the empty link.
* `Skein.FramedLink.kauffman_eq`: it is given by the formula for every family of bands sweeping
  out `L` and every code of the link of its cores.
* `Skein.FramedLink.IsotopicB.kauffman_eq`: it is an isotopy invariant.
* `Knot.FramedLink.kauffman_bandLink`: its value on the band link of curves with a normal field.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Diagram LinkPoly LinkPoly.KauffmanDescent

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}

/-- For two families of bands of `ℝ³` sweeping out the same set and codes `P`, `P'` of their links
of cores, the values `a ^ (-s(P)) * Λ(P)` and `a ^ (-s(P')) * Λ(P')` of Kauffman's `Λ`, corrected
by the sums of the signs of the crossings of a component with itself, are equal. -/
theorem IsBandFamily.kauffmanLambda_eq_of_bandSet_eq (hΛ : IsKauffmanLambda a z Λ) {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (h : bandSet b' = bandSet b) {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOf o (Knot.FramedLink.ofBands b hb).toLink)
    (hP' : P'.IsDiagramOf o' (Knot.FramedLink.ofBands b' hb').toLink) :
    ((a ^ (-selfWrithe P) : Rˣ) : R) * Λ P = ((a ^ (-selfWrithe P') : Rˣ) : R) * Λ P' := by
  obtain rfl := hb.card_eq_of_bandSet_eq hb' h
  exact hΛ.selfWrithe_mul_eq_of_unorientedEquivalent
    (hb.unorientedEquivalent_ofBands_of_bandSet_eq hb' h) hP hP'

namespace FramedLink

/-- Every framed link of `ℝ³` has a code of the link of cores of a family of bands sweeping it
out. -/
theorem exists_coreCode (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ∃ (P : PD) (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
      (o : P.Orientation), (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
        P.IsDiagramOf o (Knot.FramedLink.ofBands b hb).toLink := by
  obtain ⟨n, b, hb, h⟩ := L.exists_bands
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link (Knot.FramedLink.ofBands b hb).toLink
  exact ⟨P, n, b, hb, o, h, hP⟩

/-- A code of the link of cores of a family of bands sweeping out the framed link `L` of `ℝ³`. -/
def coreCode (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : PD :=
  L.exists_coreCode.choose

open Classical in
/-- Kauffman's polynomial of a framed link `L` of `ℝ³`, built from a function `Λ` of link
diagrams: the element `a ^ (f(L) - s(P)) * Λ(P)`, where `P` is a code of the link of cores of
`L`, `f(L)` is the total framing of `L` and `s(P)` is the sum of the signs of the crossings of a
component of `P` with itself; the empty link is given the value `0`. -/
def kauffman (a : Rˣ) (Λ : PD → R)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : R :=
  if (L : Set (EuclideanSpace ℝ (Fin 3))) = ∅ then 0
  else ((a ^ (L.framing - selfWrithe L.coreCode) : Rˣ) : R) * Λ L.coreCode

/-- Kauffman's polynomial of the empty link is `0`. -/
@[simp]
theorem kauffman_empty (a : Rˣ) (Λ : PD → R) :
    kauffman a Λ (∅ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) = 0 :=
    by
  simp [kauffman]

/-- **Kauffman's polynomial of a framed link by any bands and any code.**  For Kauffman's
invariant `Λ` of regular isotopy, the value of Kauffman's polynomial on a nonempty framed link
`L` of `ℝ³` is `a ^ (f(L) - s(P)) * Λ(P)` for every code `P` of the link of cores of every family
of bands sweeping out `L`. -/
theorem kauffman_eq (hΛ : IsKauffmanLambda a z Λ)
    {L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (h : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hn : n ≠ 0) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOf o (Knot.FramedLink.ofBands b hb).toLink) :
    kauffman a Λ L = ((a ^ (L.framing - selfWrithe P) : Rˣ) : R) * Λ P := by
  have e0 : (L : Set (EuclideanSpace ℝ (Fin 3))) ≠ ∅ := fun e => hn
    ((bandSet_eq_empty_iff b).1 (h.symm.trans e))
  obtain ⟨n₀, b₀, hb₀, o₀, h₀, hP₀⟩ := L.exists_coreCode.choose_spec
  have e := IsBandFamily.kauffmanLambda_eq_of_bandSet_eq hΛ hb₀ hb (h.symm.trans h₀) hP₀ hP
  rw [kauffman, if_neg e0, sub_eq_add_neg, sub_eq_add_neg, zpow_add, zpow_add, Units.val_mul,
    Units.val_mul, mul_assoc, mul_assoc]
  exact congrArg _ e

/-- Framed links of `ℝ³` joined by an isotopy of bands have the same Kauffman polynomial. -/
theorem BandIsotopic.kauffman_eq (hΛ : IsKauffmanLambda a z Λ)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.BandIsotopic L') : kauffman a Λ L = kauffman a Λ L' := by
  have hfr := h.framing_eq
  obtain ⟨n, Φ, hΦ, hband, h0, h1⟩ := h
  by_cases hn : n = 0
  · have e0 : (L : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := h0.trans ((bandSet_eq_empty_iff _).2 hn)
    have e1 : (L' : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := h1.trans ((bandSet_eq_empty_iff _).2 hn)
    simp only [kauffman, e0, e1, if_true]
  · obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link
      (Knot.FramedLink.ofBands (Φ 0) (hband 0 (by simp))).toLink
    rw [FramedLink.kauffman_eq hΛ (hband 0 (by simp)) h0 hn hP,
      FramedLink.kauffman_eq hΛ (hband 1 (by simp)) h1 hn
        (hP.of_isotopic (isotopic_ofBands_of_family Φ hΦ hband)), hfr]

/-- **Kauffman's polynomial is an isotopy invariant** of framed links of `ℝ³`. -/
theorem IsotopicB.kauffman_eq (hΛ : IsKauffmanLambda a z Λ)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsotopicB L') : kauffman a Λ L = kauffman a Λ L' := by
  induction h with
  | rel _ _ h => exact h.kauffman_eq hΛ
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FramedLink

end Skein

namespace Knot

namespace FramedLink

open Diagram LinkPoly LinkPoly.KauffmanDescent Skein

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R} {n : ℕ}

/-- The link of cores of the bands along a framed link is the link. -/
theorem toLink_ofBands_bandOfWidth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : FramedLink F n) {w : ℝ} (hw : IsBandFamily 𝓘(ℝ, F) (K.bandOfWidth w)) :
    (ofBands (K.bandOfWidth w) hw).toLink = K.toLink := by
  refine Link.ext fun i θ => ?_
  show K.bandOfWidth w i (θ / (2 * Real.pi), 0) = K.toFun i θ
  rw [bandOfWidth_zero_right, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- **Kauffman's polynomial of the band link of curves with a normal field.**  For a framed link
`K` of `ℝ³` given by curves with a normal field, with at least one component, the value of
Kauffman's polynomial on the framed link swept out by the bands of half-width `w` along `K` is
`a ^ (f - s(P)) * Λ(P)` for every code `P` of the link of `K`, where `f` is the total framing of
the band link. -/
theorem kauffman_bandLink (hΛ : IsKauffmanLambda a z Λ)
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    {w : ℝ} (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) {P : PD}
    {o : P.Orientation}
    (hP : P.IsDiagramOf o K.toLink) :
    Skein.FramedLink.kauffman a Λ (K.bandLink w hw) =
      ((a ^ ((K.bandLink w hw).framing - selfWrithe P) : Rˣ) : R) * Λ P := by
  refine Skein.FramedLink.kauffman_eq hΛ hw rfl hn (o := o) ?_
  rw [K.toLink_ofBands_bandOfWidth hw]
  exact hP

end FramedLink

end Knot
