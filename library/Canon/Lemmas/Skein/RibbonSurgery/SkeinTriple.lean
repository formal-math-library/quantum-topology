/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# The skein triple of a crossing of a tangle

Let the bands of a stated tangle meet an oriented ball in the standard crossing of two standing
ribbons, the two ribbons being lengthwise pieces of bands with one transverse sign.  This file
shows that the tangle is the first member of a skein triple: the two smoothings of the crossing
are swept out by tangles, with the same ends and states, which are obtained from the bands of
the tangle by surgery at the four ports of the crossing (`Skein.RibbonSurgery`).  The
parametrisations of the two smoothings run along the bands of the tangle outside the ball, and
inside the ball their transversals are standing segments of the chart.

## Main definitions

* `Skein.RibbonSurgery.IsSmoothingParam I c a φ e Q c' a'`: the bands `c'`, `a'` sweep out the
  bands `c`, `a` outside the ball of `φ` and the picture `Q` inside it, they run along `c`, `a`
  outside the ball, and their transversals in the ball are standing segments.

## Main results

* `Skein.RibbonSurgery.exists_isSmoothingParam`: the two smoothings of a crossing of a tangle
  are swept out by tangles with the same ends.
* `Skein.RibbonSurgery.isSkeinTriple_ofParam`: a tangle with a crossing and the tangles of its
  two smoothings form a skein triple.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The bands `c'`, `a'` *sweep out a smoothing* of the bands `c`, `a` in the ball of the chart
`φ`: their points are the points of `c`, `a` outside the ball together with the image of the
picture `Q` in the ball; a transversal lies in the ball or outside it; the transversal at a
parameter whose core point is in the ball is a standing segment of the chart in the plane of
the picture, run through with the sign `e`; and at the parameters whose core point is outside
the ball, and not over the boundary, each of the two systems of bands runs along the other. -/
structure IsSmoothingParam (I : ModelWithCorners ℝ E H) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (e : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin 3))) {n' m' : ℕ} (c' : Fin n' → ℝ × ℝ → S × ℝ)
    (a' : Fin m' → ℝ × ℝ → S × ℝ) : Prop where
  /-- The points of the new bands. -/
  bandSystemSet_eq : bandSystemSet c' a' =
    bandSystemSet c a \ φ '' standardBall ∪ φ '' (Q ∩ standardBall)
  /-- A transversal lies in the ball or outside it. -/
  mem_ball : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∀ t ∈ Icc (-1 : ℝ) 1,
    Sum.elim c' a' x (s, t) ∈ φ '' standardBall →
    ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t') ∈ φ '' standardBall
  /-- The transversals in the ball are standing segments in the plane of the picture. -/
  standing : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∈ φ '' standardBall →
    ∃ q ∈ standardBall, q 2 = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = φ !₂[q 0, q 1, e * t / 4]
  /-- Outside the ball the new bands run along the old ones. -/
  runsAlong : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ φ '' standardBall →
    (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s
  /-- Outside the ball the old bands run along the new ones. -/
  runsAlong' : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ φ '' standardBall →
    (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s

/-- **The smoothings of a crossing of a tangle.**  Let the bands of a tangle meet the ball of an
oriented chart `φ` in the standard crossing of two ribbons, which are lengthwise pieces of bands
with one transverse sign `e`.  Then each of the two smoothings of the crossing is swept out by a
parametrisation of a boundary tangle with the same ends and states, which runs along the bands
of the tangle outside the ball and whose transversals in the ball are standing segments. -/
theorem exists_isSmoothingParam [T2Space S] {o : Manifold.Orientation I S} {Λ : Type*}
    (hp : IsTangleParam I X c a) (σ : Fin m → Bool → Λ)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    {ko ku : Fin n ⊕ Fin m} {so co su cu e : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0) (he : |e| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, e * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, e * s) = φ (underRibbon (y, s)))
    (hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall)) :
    (∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
      (σ' : Fin m' → Bool → Λ), IsTangleParam I X c' a' ∧ bandEnds a' σ' = bandEnds a σ ∧
        IsSmoothingParam I c a φ e ribbonASmoothing c' a') ∧
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
      (σ' : Fin m' → Bool → Λ), IsTangleParam I X c' a' ∧ bandEnds a' σ' = bandEnds a σ ∧
        IsSmoothingParam I c a φ e ribbonBSmoothing c' a' := by
  obtain ⟨k, τ, ε, lam, L, π, hcut, -, -⟩ := exists_isRibbonCut hp hφ.2.2
    (hφ.disjoint_boundary.mono_left (image_subset_range _ _)) hco hcu he he hover hunder hball
  have hcut' : IsRibbonCut c a φ (fun _ => e) k τ ε lam L π := by
    have hfun : (![e, e, e, e] : Fin 4 → ℝ) = fun _ => e := by
      funext d
      fin_cases d <;> rfl
    rwa [hfun] at hcut
  constructor
  · obtain ⟨n', m', c', a', σ', hp', hset, hends, hmem, hst, hrun, hrun'⟩ :=
      hcut'.exists_param_smoothing hp (.of_isOrientedBall hφ) 2 σ
    refine ⟨n', m', c', a', σ', hp', hends, ?_, hmem, hst, hrun, hrun'⟩
    rw [hset, ribbonASmoothing_inter_standardBall]
    rfl
  · obtain ⟨n', m', c', a', σ', hp', hset, hends, hmem, hst, hrun, hrun'⟩ :=
      hcut'.exists_param_smoothing hp (.of_isOrientedBall hφ) 3 σ
    refine ⟨n', m', c', a', σ', hp', hends, ?_, hmem, hst, hrun, hrun'⟩
    rw [hset, ribbonBSmoothing_inter_standardBall]
    rfl

/-- **The skein triple of a crossing of a tangle.**  Let the bands of a stated tangle meet the
ball of an oriented chart in the standard crossing of two ribbons, which are lengthwise pieces
of its bands.  Then the tangle and the stated tangles of two parametrisations which sweep out
its two smoothings, with the same ends and states, form a skein triple. -/
theorem isSkeinTriple_ofParam {o : Manifold.Orientation I S} {Λ : Type*}
    (hp : IsTangleParam I X c a) (σ : Fin m → Bool → Λ)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    {ko ku : Fin n ⊕ Fin m} {so co eo su cu eu : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0)
    (heo : |eo| = 1) (heu : |eu| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, eo * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, eu * s) = φ (underRibbon (y, s)))
    (hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    {e : ℝ} {nA mA : ℕ} {cA : Fin nA → ℝ × ℝ → S × ℝ} {aA : Fin mA → ℝ × ℝ → S × ℝ}
    {σA : Fin mA → Bool → Λ} (hA : IsTangleParam I X cA aA)
    (hσA : bandEnds aA σA = bandEnds a σ)
    (hsA : IsSmoothingParam I c a φ e ribbonASmoothing cA aA)
    {nB mB : ℕ} {cB : Fin nB → ℝ × ℝ → S × ℝ} {aB : Fin mB → ℝ × ℝ → S × ℝ}
    {σB : Fin mB → Bool → Λ} (hB : IsTangleParam I X cB aB)
    (hσB : bandEnds aB σB = bandEnds a σ)
    (hsB : IsSmoothingParam I c a φ e ribbonBSmoothing cB aB) :
    StatedTangle.IsSkeinTriple o (StatedTangle.ofParam hp σ) (StatedTangle.ofParam hA σA)
      (StatedTangle.ofParam hB σB) := by
  have hin : ∀ Q : Set (EuclideanSpace ℝ (Fin 3)),
      (bandSystemSet c a \ φ '' standardBall ∪ φ '' (Q ∩ standardBall)) ∩ φ '' standardBall =
        φ '' (Q ∩ standardBall) := by
    intro Q
    rw [union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  have hout : ∀ Q : Set (EuclideanSpace ℝ (Fin 3)),
      bandSystemSet c a \ φ '' standardBall =
        (bandSystemSet c a \ φ '' standardBall ∪ φ '' (Q ∩ standardBall)) \ φ '' standardBall := by
    intro Q
    rw [union_sdiff_distrib, sdiff_sdiff, union_self]
    have h0 : φ '' (Q ∩ standardBall) \ φ '' standardBall = ∅ :=
      sdiff_eq_empty.2 (image_mono inter_subset_right)
    rw [h0, union_empty]
  refine ⟨φ, hφ, ⟨n, m, c, a, hp, rfl, isCrossStrip_or_of_strip hco heo hover,
    isCrossStrip_or_of_strip hcu heu hunder⟩, hball, ?_, ?_, ?_, ?_, hσA.symm, hσB.symm⟩
  · change bandSystemSet cA aA ∩ φ '' standardBall = _
    rw [hsA.bandSystemSet_eq]
    exact hin _
  · change bandSystemSet cB aB ∩ φ '' standardBall = _
    rw [hsB.bandSystemSet_eq]
    exact hin _
  · change bandSystemSet c a \ φ '' standardBall = bandSystemSet cA aA \ φ '' standardBall
    rw [hsA.bandSystemSet_eq]
    exact hout _
  · change bandSystemSet c a \ φ '' standardBall = bandSystemSet cB aB \ φ '' standardBall
    rw [hsB.bandSystemSet_eq]
    exact hout _

end RibbonSurgery

end Skein
