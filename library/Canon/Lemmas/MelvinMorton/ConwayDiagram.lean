import Canon.MelvinMorton.AlexanderConway
import Canon.LinkPoly.Conway
import Canon.Lemmas.MelvinMorton.MarkovInvariance
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.LinkPoly.KauffmanChain

/-!
# The Alexander–Conway power series of a knot from a diagram

The Alexander–Conway power series `A` in the Melvin–Morton conjecture is defined on braids.  For
a braid word whose closure is a knot with a diagram `(D, o)` it is `h / (e^{h/2} - e^{-h/2})`
times the value of the Conway polynomial of the diagram, the state sum `LinkPoly.conway D o`, at
`e^{h/2} - e^{-h/2}`.

## Main results

* `LinkPoly.conway_eq_of_isDiagramOf`: two diagrams of a link have the same Conway polynomial.
* `MelvinMorton.alexanderConwaySeries_mk_eq_of_isDiagramOf`: the series of a braid word from a
  diagram of its closure.
* `MelvinMorton.apply_eq_of_isDiagramOf`: the same for an invariant of knots with these values.
-/

open scoped Manifold

open Diagram

namespace LinkPoly

/-- Two oriented codes joined by a chain of moves through planar codes have the same Conway
polynomial. -/
theorem conway_eq_of_planarChain {X Y : Σ D : PD, D.Orientation} (h : PD.PlanarChain X Y) :
    conway X.1 X.2 = conway Y.1 Y.2 :=
  isHomflyPT_conway.eq_of_planarChain h

/-- Two diagrams of a link in `ℝ³` have the same Conway polynomial. -/
theorem conway_eq_of_isDiagramOf {k : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (h : D.IsDiagramOf o K)
    (h' : D'.IsDiagramOf o' K) : conway D o = conway D' o' := by
  have h1 := h.planarChain h'
  have h2 := conway_eq_of_planarChain h1
  exact h2

end LinkPoly

namespace MelvinMorton

/-- The Alexander–Conway power series of a braid word whose closure is a knot, from the Conway
polynomial of any diagram of the knot. -/
theorem alexanderConwaySeries_mk_eq_of_isDiagramOf
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    [NeZero n] {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) {D : PD}
    {o : D.Orientation} (h : D.IsDiagramOf o K) :
    alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      hDivExpHalfSub *
        Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub (LinkPoly.conway D o) := by
  obtain ⟨w', hw', hd⟩ := hw.exists_isDiagramOf
  have hn : 1 ≤ n := hw.one_le_of_one_le le_rfl
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : LinkPoly.conway (Braid.closureDiagram w') (Braid.closureOrientation w') =
      Burau.conwayPolynomial (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w')) :=
    LinkPoly.isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w'
  have h2 := LinkPoly.conway_eq_of_isDiagramOf hd h
  rw [alexanderConwaySeries, ← hw', ← h1, h2]

/-- An invariant of knots that on the closure of a braid word is the Alexander–Conway power
series of the word is, on a knot with a diagram `(D, o)`, the series
`h / (e^{h/2} - e^{-h/2})` times the Conway polynomial of the diagram at
`z = e^{h/2} - e^{-h/2}`. -/
theorem apply_eq_of_isDiagramOf
    {A : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ}
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {D : PD}
    {o : D.Orientation} (h : D.IsDiagramOf o K) :
    A K = hDivExpHalfSub *
      Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub (LinkPoly.conway D o) := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk K
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp (hw.one_le_of_one_le le_rfl)⟩
  rw [hA K n w hw, alexanderConwaySeries_mk_eq_of_isDiagramOf hw h]

end MelvinMorton
