/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.SkeinTriple

/-!
# The smoothings of a crossing of a tangle exist

Let a boundary tangle of a thickened surface meet an oriented ball in the standard crossing of
two ribbons, the two ribbons being lengthwise pieces of its bands with the same transverse sign.
Then the two pictures obtained by replacing the crossing by its smoothings are boundary tangles
again, with the same ends (`Skein.RibbonSurgery.exists_isSmoothingParam`).  This file restates
this for one smoothing at a time and for a stated tangle given as a set.

## Main statements

* `Skein.RibbonSurgery.exists_param_smoothing_of_strips`: a parametrisation of a smoothing, by
  standing ribbons inside the ball, which runs along the parametrisation of the tangle outside.
* `Skein.StatedTangle.exists_isSkeinTriple_of_strips`: a stated tangle with a crossing is the
  first member of a skein triple, whose other members are its two smoothings.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

namespace RibbonSurgery

open KRel

/-- **A smoothing of a crossing of a tangle.**  Let the bands `c`, `a` of a boundary tangle meet
the ball of the oriented chart `φ` in the standard crossing of two ribbons, the upper ribbon
being a lengthwise piece of the band `ko` and the lower one of the band `ku`, both with the
transverse sign `e`.  Let `P` be the `A`-smoothing or the `B`-smoothing of the crossing.  Then
the set obtained from the tangle by replacing the crossing by `P` is swept out by a
parametrisation of a boundary tangle with the same ends; its transversals through points of the
ball lie in the ball and are standing segments of the chart in the plane of the picture, run
through with the sign `e`; and outside the ball, off the boundary, the new parametrisation and
the old one run along each other. -/
theorem exists_param_smoothing_of_strips [T2Space S] {o : Manifold.Orientation I S}
    (hp : IsTangleParam I X c a) (hφ : IsOrientedBall (thickenedOrientation o) φ)
    {ko ku : Fin n ⊕ Fin m} {so co su cu e : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0) (he : |e| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, e * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, e * s) = φ (underRibbon (y, s)))
    (hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : P = ribbonASmoothing ∨ P = ribbonBSmoothing)
    {Λ : Type*} (σ : Fin m → Bool → Λ) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
      (σ' : Fin m' → Bool → Λ), IsTangleParam I X c' a' ∧
      bandSystemSet c' a' = bandSystemSet c a \ φ '' standardBall ∪ φ '' (P ∩ standardBall) ∧
      bandEnds a' σ' = bandEnds a σ ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c' a' x (s, t) ∈ φ '' standardBall →
        ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t') ∈ φ '' standardBall) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∈ φ '' standardBall →
        ∃ q ∈ standardBall, q 2 = 0 ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = φ !₂[q 0, q 1, e * t / 4]) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ φ '' standardBall →
        (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ φ '' standardBall →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s := by
  obtain ⟨hA, hB⟩ := exists_isSmoothingParam hp σ hφ hco hcu he hover hunder hball
  rcases hP with rfl | rfl
  · obtain ⟨n', m', c', a', σ', hp', hends, h⟩ := hA
    exact ⟨n', m', c', a', σ', hp', h.bandSystemSet_eq, hends, h.mem_ball, h.standing,
      h.runsAlong, h.runsAlong'⟩
  · obtain ⟨n', m', c', a', σ', hp', hends, h⟩ := hB
    exact ⟨n', m', c', a', σ', hp', h.bandSystemSet_eq, hends, h.mem_ball, h.standing,
      h.runsAlong, h.runsAlong'⟩

end RibbonSurgery

namespace StatedTangle

open KRel RibbonSurgery

/-- **The smoothings of a crossing exist.**  Let the stated tangle `Tp` meet the ball of the
oriented chart `φ` in the standard crossing of two ribbons, which are lengthwise pieces, with
the same transverse sign, of bands of a parametrisation of `Tp`.  Then there are stated tangles
`TA` and `TB` which coincide with `Tp` outside the ball and are the `A`-smoothing and the
`B`-smoothing of the crossing inside, with the ends and the states of `Tp`: the three tangles
form a skein triple. -/
theorem exists_isSkeinTriple_of_strips [T2Space S] {o : Manifold.Orientation I S} {L : Type*}
    {Tp : StatedTangle I X L} (hc : IsTangleParam I X c a) (hset : Tp.1.1 = bandSystemSet c a)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    {ko ku : Fin n ⊕ Fin m} {so co su cu e : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0) (he : |e| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, e * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, e * s) = φ (underRibbon (y, s)))
    (hp : Tp.1.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall)) :
    ∃ TA TB : StatedTangle I X L,
      TA.1.1 = Tp.1.1 \ φ '' standardBall ∪ φ '' (ribbonASmoothing ∩ standardBall) ∧
      TB.1.1 = Tp.1.1 \ φ '' standardBall ∪ φ '' (ribbonBSmoothing ∩ standardBall) ∧
      TA.1.2 = Tp.1.2 ∧ TB.1.2 = Tp.1.2 ∧ StatedTangle.IsSkeinTriple o Tp TA TB := by
  have hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) := by
    rw [← hset]
    exact hp
  -- the states of `Tp`, read on the parametrisation
  obtain ⟨n', m', c', a', σ', hp', hB', he'⟩ := Tp.2
  obtain ⟨σ, hσ⟩ := hc.exists_bandEnds_eq hp' (hset.symm.trans hB') σ'
  have hTp : Tp = StatedTangle.ofParam hc σ := Subtype.ext (Prod.ext hset (he'.trans hσ.symm))
  -- the two smoothings
  obtain ⟨⟨nA, mA, cA, aA, σA, hpA, hendsA, hsA⟩, nB, mB, cB, aB, σB, hpB, hendsB, hsB⟩ :=
    exists_isSmoothingParam hc σ hφ hco hcu he hover hunder hball
  refine ⟨StatedTangle.ofParam hpA σA, StatedTangle.ofParam hpB σB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hset]
    exact hsA.bandSystemSet_eq
  · rw [hset]
    exact hsB.bandSystemSet_eq
  · rw [hTp]
    exact hendsA
  · rw [hTp]
    exact hendsB
  · rw [hTp]
    exact isSkeinTriple_ofParam hc σ hφ hco hcu he he hover hunder hball hpA hendsA hsA hpB
      hendsB hsB

end StatedTangle

end Skein
