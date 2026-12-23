/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Standardise
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Kauffman.ColumnSmoothing
import Canon.Lemmas.Skein.Kauffman.TwistDensity
import Canon.Lemmas.Skein.Kauffman.WellDefined
import Canon.Lemmas.Diagram.ColumnCrossing

/-!
# The codes of a skein triple of `ℝ³`

The three framed links of a skein triple of `ℝ³` (`Skein.IsSkeinTriple`: a crossing and its two
smoothings in an oriented coordinate ball) have diagram codes which differ at one crossing: the
first link has a code `P` with a crossing `c`, the second the code `P.resolve c false` and the
third the code `P.resolve c true`; and the total framing minus the sum of the signs of the
crossings of a component with itself is the same for the three links.

The proof moves the triple to standard position by a slide
(`Skein.KauffmanSphere.exists_isSlide_standard`), reads the bands of the two smoothings off the
bands of the crossing (`Skein.KauffmanSphere.exists_bands_of_smoothing`) and the codes of their
cores off the code of the crossing
(`Skein.KauffmanSphere.exists_presents_resolve_of_column_aux`).

## Main results

* `Skein.KauffmanSphere.exists_isStandardCrossing_of_isSkeinTriple`: every skein triple of `ℝ³`
  is isotopic, link by link, to one in standard position.
* `Skein.KauffmanSphere.exists_isCode_resolve_of_isStandardCrossing`: the codes of the two
  smoothings of a crossing in standard position.
* `Skein.KauffmanSphere.exists_isCode_of_isSkeinTriple`: the codes of a skein triple.
-/

open scoped Manifold ContDiff

open Set Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **Every skein triple of `ℝ³` is isotopic, link by link, to one in standard
position**, with the same side of the band up on both strands of the crossing. -/
theorem exists_isStandardCrossing_of_isSkeinTriple {Lp L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    ∃ (Lp' L0' Li' : FramedLink 𝓘(ℝ, E3) E3) (n : ℕ) (b : Fin n → ℝ × ℝ → E3)
      (hb : IsBandFamily 𝓘(ℝ, E3) b) (D : PlaneDiagram n) (q₀ : E3) (ε η : ℝ),
      Lp.IsotopicB Lp' ∧ L0.IsotopicB L0' ∧ Li.IsotopicB Li' ∧
      (Lp' : Set E3) = bandSet b ∧ IsStandardCrossing b hb D q₀ ε η ∧
      SameSideUp b (boxChart q₀ ε η) ∧
      (L0' : Set E3) ∩ boxChart q₀ ε η '' crossBox =
        boxChart q₀ ε η '' (zeroSmoothing ∩ crossBox) ∧
      (Li' : Set E3) ∩ boxChart q₀ ε η '' crossBox =
        boxChart q₀ ε η '' (inftySmoothing ∩ crossBox) ∧
      bandSet b \ boxChart q₀ ε η '' crossBox = (L0' : Set E3) \ boxChart q₀ ε η '' crossBox ∧
      bandSet b \ boxChart q₀ ε η '' crossBox = (Li' : Set E3) \ boxChart q₀ ε η '' crossBox := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, hover, hunder⟩, hp, h0, hi, ho0, hoi⟩ := h
  obtain ⟨J, hJ, hfix, hout, hcol, hproj⟩ :=
    exists_isSlide_standard hφ hb hover hunder (by rw [← hLp]; exact hp)
  have hb' := isBandFamily_comp_of_isSlide hJ hb
  obtain ⟨D, hD⟩ := hproj hb'
  exact ⟨Lp.map J, L0.map J, Li.map J, n, _, hb', D, 0, 1, 1,
    isStandardCrossing_of_isSlide_of_smoothings hφ hb hLp hover hunder hp h0 hi ho0 hoi hJ hfix
      (fun y hy => hout y hy.2) hcol hb' hD⟩

/-- **The two smoothings of a crossing in standard position.**  If the bands of `L₊`
are in standard position at a crossing and `L₀`, `L∞` are its two smoothings in the box of the
crossing, then `L₊` has a code `P` with a crossing `c` such that `L₀` has the code `P` with `c`
replaced by its `A`-smoothing and `L∞` the code `P` with `c` replaced by its `B`-smoothing; the
total framing minus the sum of the signs of the crossings of a component with itself is the same
for the three. -/
theorem exists_isCode_resolve_of_isStandardCrossing {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) (hside : SameSideUp b (boxChart q₀ ε η))
    {Lp L0 Li : FramedLink 𝓘(ℝ, E3) E3} (hp : (Lp : Set E3) = bandSet b)
    (h0 : (L0 : Set E3) ∩ boxChart q₀ ε η '' crossBox =
      boxChart q₀ ε η '' (zeroSmoothing ∩ crossBox))
    (hi : (Li : Set E3) ∩ boxChart q₀ ε η '' crossBox =
      boxChart q₀ ε η '' (inftySmoothing ∩ crossBox))
    (ho0 : bandSet b \ boxChart q₀ ε η '' crossBox = (L0 : Set E3) \ boxChart q₀ ε η '' crossBox)
    (hoi : bandSet b \ boxChart q₀ ε η '' crossBox =
      (Li : Set E3) \ boxChart q₀ ε η '' crossBox) :
    ∃ (P : PD) (c : P.Crossing), IsCode Lp P ∧ IsCode L0 (P.resolve c false) ∧
      IsCode Li (P.resolve c true) ∧
      L0.framing - selfWrithe (P.resolve c false) = Lp.framing - selfWrithe P ∧
      Li.framing - selfWrithe (P.resolve c true) = Lp.framing - selfWrithe P := by
  have hε := hs.pos_fst
  have hη := hs.pos_snd
  obtain ⟨P, o, comp, par, c, hmk, hc⟩ := hs.exists_isMarking
  have cp : IsCode Lp P := ⟨n, b, hb, o, hp, D, ⟨comp, par, hmk⟩, hs.proj.isDiagramOf⟩
  have tp := framing_sub_selfWrithe_eq_bbTwist hb hs.proj ⟨comp, par, hmk⟩ hp
  have hsplit : ∀ (L' : FramedLink 𝓘(ℝ, E3) E3) (T : Set E3),
      (L' : Set E3) ∩ boxChart q₀ ε η '' crossBox = boxChart q₀ ε η '' (T ∩ crossBox) →
      bandSet b \ boxChart q₀ ε η '' crossBox = (L' : Set E3) \ boxChart q₀ ε η '' crossBox →
      (L' : Set E3) = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (T ∩ crossBox) := by
    intro L' T h1 h2
    rw [h2, ← h1, Set.sdiff_union_inter]
  obtain ⟨n0, b0, hb0, hset0, hcar0, htw0⟩ := exists_bands_of_smoothing hs hside
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n1, b1, hb1, hset1, hcar1, htw1⟩ := exists_bands_of_smoothing hs hside
    (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hL0 : (L0 : Set E3) = bandSet b0 := (hsplit L0 _ h0 ho0).trans hset0.symm
  have hL1 : (Li : Set E3) = bandSet b1 := (hsplit Li _ hi hoi).trans hset1.symm
  obtain ⟨D0, o0, hD0, hP0⟩ := exists_presents_resolve_of_column_aux hs.proj hmk c hε hη hc
    hs.carrier_inter_column (Or.inl ⟨rfl, rfl⟩) hcar0
  obtain ⟨D1, o1, hD1, hP1⟩ := exists_presents_resolve_of_column_aux hs.proj hmk c hε hη hc
    hs.carrier_inter_column (Or.inr ⟨rfl, rfl⟩) hcar1
  have c0 : IsCode L0 (P.resolve c false) := ⟨n0, b0, hb0, o0, hL0, D0, hP0, hD0.isDiagramOf⟩
  have ci : IsCode Li (P.resolve c true) := ⟨n1, b1, hb1, o1, hL1, D1, hP1, hD1.isDiagramOf⟩
  have t0 := framing_sub_selfWrithe_eq_bbTwist hb0 hD0 hP0 hL0
  have t1 := framing_sub_selfWrithe_eq_bbTwist hb1 hD1 hP1 hL1
  refine ⟨P, c, cp, c0, ci, ?_, ?_⟩
  · exact Int.cast_injective (α := ℝ) ((t0.trans htw0).trans tp.symm)
  · exact Int.cast_injective (α := ℝ) ((t1.trans htw1).trans tp.symm)

/-- **The three links of a skein triple of `ℝ³` have codes which differ at one crossing**:
`L₊` has a code `P` with a crossing `c` such that `L₀` has the code `P` with `c` replaced by its
`A`-smoothing and `L∞` the code `P` with `c` replaced by its `B`-smoothing, and the total framing
minus the sum of the signs of the crossings of a component with itself is the same for the
three. -/
theorem exists_isCode_of_isSkeinTriple {Lp L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    ∃ (P : PD) (c : P.Crossing), IsCode Lp P ∧ IsCode L0 (P.resolve c false) ∧
      IsCode Li (P.resolve c true) ∧
      L0.framing - selfWrithe (P.resolve c false) = Lp.framing - selfWrithe P ∧
      Li.framing - selfWrithe (P.resolve c true) = Lp.framing - selfWrithe P := by
  obtain ⟨Lp', L0', Li', n, b, hb, D, q₀, ε, η, ip, i0, ii, hp, hs, hside, h0, hi, ho0, hoi⟩ :=
    exists_isStandardCrossing_of_isSkeinTriple h
  obtain ⟨P, c, cp, c0, ci, e0, ei⟩ :=
    exists_isCode_resolve_of_isStandardCrossing hs hside hp h0 hi ho0 hoi
  refine ⟨P, c, cp.of_isotopic (Relation.EqvGen.symm _ _ ip),
    c0.of_isotopic (Relation.EqvGen.symm _ _ i0),
    ci.of_isotopic (Relation.EqvGen.symm _ _ ii), ?_, ?_⟩
  · rw [i0.framing_eq, ip.framing_eq]
    exact e0
  · rw [ii.framing_eq, ip.framing_eq]
    exact ei

end KauffmanSphere

end Skein
