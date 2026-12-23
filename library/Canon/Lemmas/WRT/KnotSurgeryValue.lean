/-
The surgery formula on a knot diagram with a positive framing, through the coloured Jones
polynomials.
-/
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.WRT.FramedKnotSum
import Canon.Lemmas.WRT.WittenQuotient

/-!
# Surgery on a knot and its coloured Jones polynomials

The value that the surgery formula gives on a diagram of a knot with a positive framing only
depends on the coloured Jones polynomials of the diagram.  Hence a knot all of whose coloured
Jones polynomials are those of the round circle has the quantum invariants of the 3-sphere on
the manifold obtained from it by surgery with coefficient `+1`.

## Main results

* `WRT.IsKirbyMelvinValue.diagramValue_eq_of_coloredJonesAt_eq`: two diagrams with one component
  and the same coloured Jones expressions of the colours below `r` have the same value of the
  surgery formula of level `r`, for every positive framing.
* `WRT.IsKirbyMelvinValue.diagramValue_roundCircle_one`: the round circle with framing `1` has
  the value `1`.
* `WRT.isSurgeryDiagram_of_isOrientedDehnSurgery`: a diagram of a knot with the framing `p` is a
  surgery diagram of the result of the oriented Dehn surgery with coefficient `p` along a
  zero-framed tube of the knot that preserves the orientation.
* `WRT.isWittenValue_of_coloredJones_eq_roundCircle`: the value of the 3-sphere on the surgery
  with coefficient `+1` on a knot with the coloured Jones polynomials of the round circle.
-/

open Polynomial Finset Metric
open scoped Manifold ContDiff Real

namespace WRT

/-- Two oriented diagrams with one component whose coloured Jones expressions at the root of
unity of level `r` agree for the colours `1, …, r - 1` have the same value of the surgery formula
of level `r` in the normalisation of Kirby and Melvin, for every positive framing `p`. -/
theorem IsKirbyMelvinValue.diagramValue_eq_of_coloredJonesAt_eq {r : ℕ} {P P₀ : Diagram.PD}
    {o : P.Orientation} {o₀ : P₀.Orientation} (hP : Fintype.card P.Component = 1)
    (hP₀ : Fintype.card P₀.Component = 1) {p : ℤ} (hp : 0 < p)
    (h : ∀ n, 1 ≤ n → n < r → LinkPoly.coloredJonesAt (wittenRoot r) P o n =
      LinkPoly.coloredJonesAt (wittenRoot r) P₀ o₀ n) :
    IsKirbyMelvinValue.diagramValue r P o (fun _ => p) =
      IsKirbyMelvinValue.diagramValue r P₀ o₀ (fun _ => p) := by
  unfold IsKirbyMelvinValue.diagramValue
  rw [rank_framedLinkingMatrix_knot P o _ hP (fun _ => hp.ne'),
    rank_framedLinkingMatrix_knot P₀ o₀ _ hP₀ (fun _ => hp.ne'), hP, hP₀]
  congr 1
  by_cases hr : r = 1
  · subst hr
    rw [show diagramInvariant (wittenRoot 1) 1 P o (fun _ => p) = 1 from if_pos rfl,
      show diagramInvariant (wittenRoot 1) 1 P₀ o₀ (fun _ => p) = 1 from if_pos rfl]
  rw [diagramInvariant_knot_of_pos _ r P o _ hP (fun _ => hp) hr,
    diagramInvariant_knot_of_pos _ r P₀ o₀ _ hP₀ (fun _ => hp) hr]
  congr 1
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hP
  obtain ⟨u₀⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hP₀
  rw [colouredSum_eq_sum_coloredJonesAt, colouredSum_eq_sum_coloredJonesAt]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h (i + 1) (Nat.le_add_left 1 i) (by have := Finset.mem_range.1 hi; omega)]

/-- Two oriented diagrams with one component and the same coloured Jones polynomials of all
colours `n ≥ 1` have the same value of the surgery formula of every level in the normalisation of
Kirby and Melvin, for every positive framing `p`. -/
theorem IsKirbyMelvinValue.diagramValue_eq_of_coloredJones_eq (r : ℕ) {P P₀ : Diagram.PD}
    {o : P.Orientation} {o₀ : P₀.Orientation} (hP : Fintype.card P.Component = 1)
    (hP₀ : Fintype.card P₀.Component = 1) {p : ℤ} (hp : 0 < p)
    (h : ∀ n, 1 ≤ n → LinkPoly.coloredJones P o n = LinkPoly.coloredJones P₀ o₀ n) :
    IsKirbyMelvinValue.diagramValue r P o (fun _ => p) =
      IsKirbyMelvinValue.diagramValue r P₀ o₀ (fun _ => p) :=
  IsKirbyMelvinValue.diagramValue_eq_of_coloredJonesAt_eq hP hP₀ hp fun n hn _ => by
    rw [← LinkPoly.eval₂_coloredJones, ← LinkPoly.eval₂_coloredJones, h n hn]

/-- The round circle with the framing `1` has the value `1` of the surgery formula of every level
`r ≥ 2` in the normalisation of Kirby and Melvin, the value of the 3-sphere. -/
theorem IsKirbyMelvinValue.diagramValue_roundCircle_one {r : ℕ} (hr : 2 ≤ r)
    (o : LinkPoly.roundCircle.Orientation) :
    IsKirbyMelvinValue.diagramValue r LinkPoly.roundCircle o (fun _ => 1) = 1 := by
  have hc := card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_circle_one _ hr (isPrimitiveRoot_neg_exp (by omega)) LinkPoly.roundCircle o
      _ rfl rfl (fun _ => rfl),
    rank_framedLinkingMatrix_of_loops_eq_one LinkPoly.roundCircle o _ rfl rfl 1 (fun _ => rfl),
    hc]
  have h1 : LinkPoly.roundCircle.loops = 1 := rfl
  simp [h1]

section Surgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **A diagram of a knot is a surgery diagram of the Dehn surgeries on the knot.**  Let `T` be a
zero-framed tube of a knot `K` in the 3-sphere that preserves the orientation, and let `(M, oM)`
be obtained from the 3-sphere by the oriented Dehn surgery along `T` with the integer coefficient
`p`.  Then every diagram of `K`, with the framing `p`, is a surgery diagram of `(M, oM)`. -/
theorem isSurgeryDiagram_of_isOrientedDehnSurgery {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) {T : Knot.Tube K} (hT : T.IsZeroFramed)
    (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3)) {p : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => 1) oM) :
    IsSurgeryDiagram P o (fun _ => p) M oM := by
  obtain ⟨h, g, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hM
  exact ⟨1, ⟨K, fun _ => p⟩, hP.isFramedDiagramOfSphere_knot p, inferInstance, T.twist fun _ => p,
    fun i => Knot.Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed hT hTo _ i, h, g, h1,
    h2, h3⟩

/-- **The surgery with coefficient `+1` on a knot with trivial coloured Jones polynomials.**  Let
`K` be a knot in the 3-sphere with a diagram all of whose coloured Jones polynomials are those of
the round circle, and let `(M, oM)` be obtained from the 3-sphere by the oriented Dehn surgery
with coefficient `+1` along a zero-framed tube of `K` that preserves the orientation.  Then for
every `r ≥ 2` the number `√(2/r) sin(π/r)`, the value of the 3-sphere, is a value of the quantum
invariant of level `r` of `(M, oM)` in Witten's normalisation. -/
theorem isWittenValue_of_coloredJones_eq_roundCircle {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (o₀ : LinkPoly.roundCircle.Orientation)
    (hJ : ∀ n, 1 ≤ n →
      LinkPoly.coloredJones P o n = LinkPoly.coloredJones LinkPoly.roundCircle o₀ n)
    {T : Knot.Tube K} (hT : T.IsZeroFramed)
    (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => 1) oM) {r : ℕ} (hr : 3 ≤ r) :
    IsWittenValue r M oM ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) := by
  have h1 : IsKirbyMelvinValue r M oM 1 := by
    refine ⟨hr, P, o, fun _ => 1, isSurgeryDiagram_of_isOrientedDehnSurgery hP hT hTo hM, ?_⟩
    rw [← IsKirbyMelvinValue.diagramValue_roundCircle_one (Nat.le_of_succ_le hr) o₀]
    exact (IsKirbyMelvinValue.diagramValue_eq_of_coloredJones_eq r hP.card_component
      (card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl) one_pos hJ).symm
  have h2 := h1.isWittenValue
  rwa [mul_one] at h2

end Surgery

end WRT
