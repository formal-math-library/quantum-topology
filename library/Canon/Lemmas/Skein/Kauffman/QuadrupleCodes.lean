/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Standardise
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Kauffman.CrossingChangeBands
import Canon.Lemmas.Skein.Kauffman.ColumnSmoothing
import Canon.Lemmas.Diagram.ColumnCrossing
import Canon.Lemmas.Skein.Kauffman.TwistDensity
import Canon.Lemmas.Skein.Kauffman.WellDefined

/-!
# The four diagrams of a Kauffman quadruple of `ℝ³`

The four framed links of a Kauffman quadruple of `ℝ³` have diagrams which differ at one crossing:
a code `P` of `L₊`, the code `P` with a crossing changed for `L₋`, and the two smoothings of that
crossing for `L₀` and `L∞`.  Moreover the total framing minus the self-writhe of the diagram is
the same number for the four links.  This is what turns Kauffman's relation between the values of
his invariant of regular isotopy on four diagrams into the relation between the values of the
Kauffman polynomial on the four framed links.

The proof moves the quadruple to a standard position, in which the cores of the bands project
regularly and the column over the shadow of the box of the crossing contains nothing but the
crossing.  There the bands of the three other links are obtained from the bands of `L₊` by
replacing the two strips of the crossing, the diagrams of their cores are read off the diagram of
`L₊`, and the framing is the self-writhe of the diagram plus the total twist of the bands against
the blackboard framing, a quantity which is not changed by the replacement.

## Main results

* `Skein.KauffmanSphere.exists_isCode_of_isStandardCrossing`: the four codes of a quadruple in
  standard position.
* `Skein.KauffmanSphere.exists_isCode_of_isKauffmanQuadruple`: the four codes of a Kauffman
  quadruple of `ℝ³`.
-/

open scoped Manifold ContDiff Topology

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **The four codes of a quadruple in standard position.**  Let the family of bands `b` of the
framed link `Lp` be in standard position at a crossing, with the same side of the band up on both
strands, and let `Lm`, `L0`, `Li` be framed links which coincide with `Lp` outside the box and
are, inside the box, the crossing with the other strand on top, the `0`-smoothing and the
`∞`-smoothing.  Then there are a code `P` of `Lp` and a crossing `c` of `P` such that `P` with
the crossing `c` changed is a code of `Lm` and the two smoothings of `c` are codes of `L0` and of
`Li`; and the framing minus the self-writhe of the code is the same for the four links. -/
theorem exists_isCode_of_isStandardCrossing {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) (hside : SameSideUp b (boxChart q₀ ε η))
    {Lp Lm L0 Li : FramedLink 𝓘(ℝ, E3) E3} (hp : (Lp : Set E3) = bandSet b)
    (hm : (Lm : Set E3) ∩ boxChart q₀ ε η '' crossBox =
      boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox))
    (h0 : (L0 : Set E3) ∩ boxChart q₀ ε η '' crossBox =
      boxChart q₀ ε η '' (zeroSmoothing ∩ crossBox))
    (hi : (Li : Set E3) ∩ boxChart q₀ ε η '' crossBox =
      boxChart q₀ ε η '' (inftySmoothing ∩ crossBox))
    (hom : bandSet b \ boxChart q₀ ε η '' crossBox = (Lm : Set E3) \ boxChart q₀ ε η '' crossBox)
    (ho0 : bandSet b \ boxChart q₀ ε η '' crossBox = (L0 : Set E3) \ boxChart q₀ ε η '' crossBox)
    (hoi : bandSet b \ boxChart q₀ ε η '' crossBox =
      (Li : Set E3) \ boxChart q₀ ε η '' crossBox) :
    ∃ (P : PD) (c : P.Crossing) (β : Bool), IsCode Lp P ∧ IsCode Lm (P.crossingChange c) ∧
      IsCode L0 (P.resolve c β) ∧ IsCode Li (P.resolve c !β) ∧
      Lm.framing - selfWrithe (P.crossingChange c) = Lp.framing - selfWrithe P ∧
      L0.framing - selfWrithe (P.resolve c β) = Lp.framing - selfWrithe P ∧
      Li.framing - selfWrithe (P.resolve c !β) = Lp.framing - selfWrithe P := by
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
  -- the changed crossing
  obtain ⟨bm, hbm, hsetm, -, -, hprojm, houtm, hinm, htwm⟩ := exists_bands_of_crossingChange hs
  have hLm : (Lm : Set E3) = bandSet bm := (hsplit Lm _ hm hom).trans hsetm.symm
  have hord : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (coreLink bm hbm j t 2 < coreLink bm hbm i s 2 ↔
        (coreLink b hb j t 2 < coreLink b hb i s 2 ↔ D i s ≠ D (comp (c, 0)) (par (c, 0)))) := by
    intro i j s t hst hne
    rw [hc]
    exact hs.lt_crossingChange_iff hbm houtm hinm hst hne
  obtain ⟨Dm, hDm, hPm⟩ := exists_presents_crossingChange (K := coreLink b hb)
    (K' := coreLink bm hbm) hs.proj hmk c (fun i t => hprojm i _) hord
  have cm : IsCode Lm (P.crossingChange c) :=
    ⟨n, bm, hbm, o.crossingChange c, hLm, Dm, hPm, hDm.isDiagramOf⟩
  have tm := framing_sub_selfWrithe_eq_bbTwist hbm hDm hPm hLm
  -- the two smoothings
  obtain ⟨n0, b0, hb0, hset0, hcar0, htw0⟩ := exists_bands_of_smoothing hs hside
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n1, b1, hb1, hset1, hcar1, htw1⟩ := exists_bands_of_smoothing hs hside
    (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hL0 : (L0 : Set E3) = bandSet b0 := (hsplit L0 _ h0 ho0).trans hset0.symm
  have hL1 : (Li : Set E3) = bandSet b1 := (hsplit Li _ hi hoi).trans hset1.symm
  obtain ⟨β, D0, D1, o0, o1, hD0, hP0, hD1, hP1⟩ := exists_presents_resolve_of_column hs.proj hmk
    c hε hη hc hs.carrier_inter_column hcar0 hcar1
  have c0 : IsCode L0 (P.resolve c β) := ⟨n0, b0, hb0, o0, hL0, D0, hP0, hD0.isDiagramOf⟩
  have ci : IsCode Li (P.resolve c !β) := ⟨n1, b1, hb1, o1, hL1, D1, hP1, hD1.isDiagramOf⟩
  have t0 := framing_sub_selfWrithe_eq_bbTwist hb0 hD0 hP0 hL0
  have t1 := framing_sub_selfWrithe_eq_bbTwist hb1 hD1 hP1 hL1
  refine ⟨P, c, β, cp, cm, c0, ci, ?_, ?_, ?_⟩
  · exact Int.cast_injective (α := ℝ) ((tm.trans htwm).trans tp.symm)
  · exact Int.cast_injective (α := ℝ) ((t0.trans htw0).trans tp.symm)
  · exact Int.cast_injective (α := ℝ) ((t1.trans htw1).trans tp.symm)

/-- **The four links of a Kauffman quadruple of `ℝ³` have diagrams which differ at one
crossing.**  There are a code `P` of `Lp` and a crossing `c` of `P` such that `P` with the
crossing `c` changed is a code of `Lm` and the two smoothings of `c` are codes of `L0` and of
`Li`; and the total framing minus the self-writhe of the code is the same for the four links. -/
theorem exists_isCode_of_isKauffmanQuadruple {Lp Lm L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Lp Lm L0 Li) :
    ∃ (P : PD) (c : P.Crossing) (β : Bool), IsCode Lp P ∧ IsCode Lm (P.crossingChange c) ∧
      IsCode L0 (P.resolve c β) ∧ IsCode Li (P.resolve c !β) ∧
      Lm.framing - selfWrithe (P.crossingChange c) = Lp.framing - selfWrithe P ∧
      L0.framing - selfWrithe (P.resolve c β) = Lp.framing - selfWrithe P ∧
      Li.framing - selfWrithe (P.resolve c !β) = Lp.framing - selfWrithe P := by
  obtain ⟨Lp', Lm', L0', Li', n, b, hb, D, q₀, ε, η, ip, im, i0, ii, hp, hs, hside, hm, h0, hi, hom,
    ho0, hoi⟩ := exists_isStandardCrossing_of_isKauffmanQuadruple h
  obtain ⟨P, c, β, cp, cm, c0, ci, em, e0, ei⟩ :=
    exists_isCode_of_isStandardCrossing hs hside hp hm h0 hi hom ho0 hoi
  refine ⟨P, c, β, cp.of_isotopic (Relation.EqvGen.symm _ _ ip),
    cm.of_isotopic (Relation.EqvGen.symm _ _ im),
    c0.of_isotopic (Relation.EqvGen.symm _ _ i0),
    ci.of_isotopic (Relation.EqvGen.symm _ _ ii), ?_, ?_, ?_⟩
  · rw [im.framing_eq, ip.framing_eq]
    exact em
  · rw [i0.framing_eq, ip.framing_eq]
    exact e0
  · rw [ii.framing_eq, ip.framing_eq]
    exact ei

end KauffmanSphere

end Skein
