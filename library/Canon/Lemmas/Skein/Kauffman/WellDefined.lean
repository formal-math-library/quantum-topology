/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Skein.KauffmanFunction
import Canon.Lemmas.Diagram.PresentsPlanar

/-!
# The codes of a framed link of `ℝ³` and Kauffman's `Λ`

A code of a framed link of Euclidean 3-space is a code of a diagram of the link of the cores of a
family of bands sweeping it out.  The family of bands is not unique, but the cores of two
families are the same link up to isotopy, numbering and direction, so that the codes of a framed
link do not depend on the family, are carried along isotopies, and give the same value of
Kauffman's `Λ` corrected by the sum of the signs of the crossings of a component with itself.

## Main results

* `Skein.KauffmanSphere.lambda_mul_eq_of_isDiagramOf`: the corrected `Λ` of two diagrams of one
  link.
* `Skein.KauffmanSphere.coreLink_isotopic_of_family`,
  `coreLink_unorientedEquivalent_of_bandSet_eq`: the cores under an isotopy of bands, and the cores
  of two families of bands sweeping out the same set.
* `Skein.KauffmanSphere.IsCode.of_bands`, `IsCode.of_isotopic`, `exists_isCode`,
  `IsCode.lambda_mul_eq`: the codes of a framed link.
* `Skein.KauffmanSphere.kauffman_eq_of_isCode`: Kauffman's polynomial of a framed link from any
  of its codes.
-/

open scoped Manifold ContDiff

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### Diagrams of one link -/

/-- Kauffman's `Λ` corrected by the sum of the signs of the crossings of a component with itself
is the same on any two diagrams of one link, whatever their directions. -/
theorem lambda_mul_eq_of_isDiagramOf {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}
    (hΛ : IsKauffmanLambda a z Λ) {k : ℕ} {L : Knot.Link 𝓘(ℝ, E3) E3 k} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L) :
    ((a ^ (-selfWrithe P) : Rˣ) : R) * Λ P = ((a ^ (-selfWrithe P') : Rˣ) : R) * Λ P' :=
  hΛ.selfWrithe_mul_eq h h'

/-! ### The cores of a framed link -/

/-- An isotopy of bands is an isotopy of the links of the cores. -/
theorem coreLink_isotopic_of_family {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → E3}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, E3) (F u)) :
    (coreLink (F 0) (hb 0 (by simp))).IsotopicB (coreLink (F 1) (hb 1 (by simp))) :=
  isotopic_ofBands_of_family F hF hb

/-- Two families of bands sweeping out the same set have the same cores up to isotopy, numbering
and direction. -/
theorem coreLink_unorientedEquivalent_of_bandSet_eq {n : ℕ} {b b' : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (hb' : IsBandFamily 𝓘(ℝ, E3) b') (h : bandSet b = bandSet b') :
    (coreLink b hb).UnorientedEquivalent (coreLink b' hb') :=
  hb.unorientedEquivalent_ofBands_of_bandSet_eq hb' h.symm

/-! ### The codes of a framed link -/

/-- A code of a framed link is a diagram of the cores of every family of bands sweeping out the
link. -/
theorem IsCode.of_bands {L : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P) {n : ℕ}
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) (hL : (L : Set E3) = bandSet b) :
    ∃ o : P.Orientation, P.IsDiagramOf o (coreLink b hb) := by
  obtain ⟨n₀, b₀, hb₀, o₀, h₀, hP₀⟩ := h
  have hset : bandSet b₀ = bandSet b := h₀.symm.trans hL
  obtain rfl := hb.card_eq_of_bandSet_eq hb₀ hset
  exact isDiagramOf_of_unorientedEquivalent hP₀
    (coreLink_unorientedEquivalent_of_bandSet_eq hb₀ hb hset)

/-- Framed links joined by an isotopy of bands have the same codes. -/
theorem isCode_iff_of_bandIsotopic {L L' : FramedLink 𝓘(ℝ, E3) E3} (hL : L.BandIsotopic L')
    (P : PD) : IsCode L P ↔ IsCode L' P := by
  obtain ⟨n, F, hF, hband, h0, h1⟩ := hL
  have hiso := coreLink_isotopic_of_family hF hband
  constructor
  · intro hc
    obtain ⟨o, ho⟩ := hc.of_bands (hband 0 (by simp)) h0
    exact ⟨n, F 1, hband 1 (by simp), o, h1, ho.of_isotopic hiso⟩
  · intro hc
    obtain ⟨o, ho⟩ := hc.of_bands (hband 1 (by simp)) h1
    exact ⟨n, F 0, hband 0 (by simp), o, h0, ho.of_isotopic hiso.symm⟩

/-- Isotopic framed links have the same codes. -/
theorem isCode_iff_of_isotopic {L L' : FramedLink 𝓘(ℝ, E3) E3} (hL : L.IsotopicB L') (P : PD) :
    IsCode L P ↔ IsCode L' P := by
  induction hL with
  | rel _ _ h => exact isCode_iff_of_bandIsotopic h P
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A code of a framed link is a code of every framed link isotopic to it. -/
theorem IsCode.of_isotopic {L L' : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P)
    (hL : L.IsotopicB L') : IsCode L' P :=
  (isCode_iff_of_isotopic hL P).1 h

/-- Every framed link of `ℝ³` has a code. -/
theorem exists_isCode (L : FramedLink 𝓘(ℝ, E3) E3) : ∃ P : PD, IsCode L P := by
  obtain ⟨P, n, b, hb, o, h, hP⟩ := L.exists_coreCode
  exact ⟨P, n, b, hb, o, h, hP⟩

/-- A code of a framed link is planar. -/
theorem IsCode.isPlanar {L : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P) : P.IsPlanar := by
  obtain ⟨n, b, hb, o, -, D, hP, -⟩ := h
  exact hP.isPlanar

/-- A code of a nonempty framed link has a component. -/
theorem IsCode.pos {L : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P) (hL : L ≠ ∅) :
    0 < P.numCrossings + P.loops := by
  obtain ⟨n, b, hb, o, h₀, D, hP, -⟩ := h
  have hn : n ≠ 0 := fun hn =>
    hL ((FramedLink.eq_empty_iff L).2 (h₀.trans ((bandSet_eq_empty_iff b).2 hn)))
  by_contra hcon
  have h0 : P.numCrossings = 0 ∧ P.loops = 0 := by omega
  have hcr : D.crossings = ∅ := by
    have h1 := hP.numCrossings_eq
    rw [h0.1, PlaneDiagram.crossingNumber] at h1
    exact (Set.ncard_eq_zero D.finite_crossings).1 h1.symm
  have hl := hP.loops_eq
  rw [h0.2, hcr] at hl
  have hcard : Nat.card {i : Fin n // ∀ t, D i t ∉ (∅ : Set (EuclideanSpace ℝ (Fin 2)))} = n := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i t => Set.notMem_empty _)]
    simp
  omega

/-- A code of the empty framed link is empty. -/
theorem IsCode.eq_zero_of_empty {P : PD} (h : IsCode (∅ : FramedLink 𝓘(ℝ, E3) E3) P) :
    P.numCrossings = 0 ∧ P.loops = 0 := by
  obtain ⟨n, b, hb, o, h₀, D, hP, -⟩ := h
  obtain rfl : n = 0 := (bandSet_eq_empty_iff b).1 h₀.symm
  refine ⟨?_, ?_⟩
  · have hcr : D.crossings = ∅ := by
      ext p
      simp only [PlaneDiagram.crossings, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩
      exact i.elim0
    rw [hP.numCrossings_eq, PlaneDiagram.crossingNumber, hcr, Set.ncard_empty]
  · rw [hP.loops_eq]
    exact Nat.card_of_isEmpty

/-- Kauffman's `Λ` corrected by the sum of the signs of the crossings of a component with itself
is the same on any two codes of a framed link. -/
theorem IsCode.lambda_mul_eq {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}
    (hΛ : IsKauffmanLambda a z Λ) {L : FramedLink 𝓘(ℝ, E3) E3} {P P' : PD} (h : IsCode L P)
    (h' : IsCode L P') :
    ((a ^ (-selfWrithe P) : Rˣ) : R) * Λ P = ((a ^ (-selfWrithe P') : Rˣ) : R) * Λ P' := by
  obtain ⟨n, b, hb, o, h₀, hP⟩ := h
  obtain ⟨o', hP'⟩ := h'.of_bands hb h₀
  exact lambda_mul_eq_of_isDiagramOf hΛ hP hP'

/-- **Kauffman's polynomial of a framed link from any code.**  For Kauffman's invariant `Λ` of
regular isotopy, the value of Kauffman's polynomial on a nonempty framed link `L` of `ℝ³` is
`a ^ (f(L) - s(P)) * Λ(P)` for every code `P` of `L`, where `f(L)` is the total framing and `s(P)`
the sum of the signs of the crossings of a component of `P` with itself. -/
theorem kauffman_eq_of_isCode {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}
    (hΛ : IsKauffmanLambda a z Λ) {L : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P)
    (hL : L ≠ ∅) :
    FramedLink.kauffman a Λ L = ((a ^ (L.framing - selfWrithe P) : Rˣ) : R) * Λ P := by
  obtain ⟨n, b, hb, o, h₀, hP⟩ := h
  have hn : n ≠ 0 := fun hn =>
    hL ((FramedLink.eq_empty_iff L).2 (h₀.trans ((bandSet_eq_empty_iff b).2 hn)))
  exact FramedLink.kauffman_eq hΛ hb h₀ hn hP

end KauffmanSphere

end Skein
