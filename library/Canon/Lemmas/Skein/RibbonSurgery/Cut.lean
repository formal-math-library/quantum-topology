/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.CutPorts
import Canon.Lemmas.Skein.RibbonSurgery.PortLineStrips
import Canon.Lemmas.Skein.Wall.OffWall

/-!
# The four strips which leave a crossing

Let the bands of a tangle meet the ball of a chart in the standard crossing of two standing
ribbons.  Outside the ball the bands which carry the two ribbons are cut into four strips, one
from each port of the crossing: a strip ends at an end of an arc, or it comes back to the
crossing at another port.  This file shows that these strips form a cut in the sense of
`Skein.RibbonSurgery.IsRibbonCut`.

The parameters of the two ribbons, read from the four ports, form a port line
(`Skein.RibbonSurgery.isPortLine_of_crossing`); the lengths and the returns of the strips are
those of the port line (`Skein.RibbonSurgery.IsPortLine.exists_cut`); and a point of a band lies
in the ball exactly when its parameter is a parameter of the ribbons
(`Skein.RibbonSurgery.sumElim_mem_image_standardBall_iff`).

## Main results

* `Skein.RibbonSurgery.exists_isRibbonCut`: the four strips which leave a crossing of standing
  ribbons of a tangle form a cut.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **The outside of a crossing of standing ribbons.**  Let the bands of a tangle meet the ball
of a chart `φ`, which does not meet the boundary, in the standard crossing of two ribbons, the
upper ribbon being a lengthwise piece of the band `ko` (speed `co`, transverse sign `eo`) and the
lower one of the band `ku`.  Then the four strips which leave the crossing at its four ports form
a cut (`Skein.RibbonSurgery.IsRibbonCut`), with the transverse signs `eo, eu, eo, eu`.  If the
two ribbons lie on one band, a strip joins a port of the upper ribbon to a port of the lower one
outside the ball; if they lie on two different arcs, all four strips end at ends of arcs. -/
theorem exists_isRibbonCut [T2Space S] (hp : IsTangleParam I X c a)
    (hinj : InjOn φ standardBall)
    (hbd : Disjoint (φ '' standardBall) ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)))
    {ko ku : Fin n ⊕ Fin m} {so co eo su cu eu : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0)
    (heo : |eo| = 1) (heu : |eu| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, eo * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, eu * s) = φ (underRibbon (y, s)))
    (hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall)) :
    ∃ (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)),
      IsRibbonCut c a φ ![eo, eu, eo, eu] k τ ε lam L π ∧
      (ko = ku → π 0 = some 1 ∨ π 0 = some 3 ∨ π 2 = some 1 ∨ π 2 = some 3) ∧
      (ko ≠ ku → (∃ j, ko = Sum.inr j) → (∃ j, ku = Sum.inr j) → ∀ d, π d = none) := by
  have hline := isPortLine_of_crossing hp hinj hbd hco hcu hover hunder
  have hmem := fun x {s t} hs ht =>
    sumElim_mem_image_standardBall_iff hp hco hcu heo heu hover hunder hball x (s := s) (t := t)
      hs ht
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨L, π, hdom, hlen, hterm, hret, hsame, hballiff, hcover, h1, h2⟩ := hline.exists_cut
  refine ⟨_, _, _, _, L, π, ⟨?_, hline.abs_eps, hline.lam_pos, ?_, hdom, hlen, hterm, hret,
    hsame, ?_, ?_, ?_, ?_⟩, h1, h2⟩
  · intro d
    fin_cases d <;> simpa
  · intro d ξ t hξ ht
    exact sumElim_eq_portRibbon_of_crossing hco hcu heo heu hover hunder d ξ t hξ ht
  · intro d ξ hξ
    have hd := hdom d ξ (by linarith [hξ.1, hline.lam_pos d]) hξ.2
    rw [core_eq_elim, hmem _ hd h0]
    exact hballiff d ξ hξ
  · intro x s hs hex hnot
    refine hcover x s hs hex ?_
    rw [core_eq_elim, hmem _ hs h0] at hnot
    exact hnot
  · intro x hx s hs
    rw [core_eq_elim, hmem _ hs h0]
    rintro ⟨d, r, -, hsame'⟩
    exact hx d hsame'.1.symm
  · intro x s hs t ht
    rw [core_eq_elim, hmem _ hs h0, hmem _ hs ht]

end RibbonSurgery

end Skein
