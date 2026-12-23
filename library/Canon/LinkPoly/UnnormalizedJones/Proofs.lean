/-
Invariance of the unnormalized Jones polynomial and its relation to the Jones polynomial: proofs.
-/
import Canon.LinkPoly.UnnormalizedJones.Statements
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesUnique

/-!
# The unnormalized Jones polynomial is a link invariant: proofs
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/- The ambient space `ℝ³` is a manifold by its identity chart, as in the statement's file. -/
attribute [local instance 2000] chartedSpaceSelf

/-- The unnormalized Jones polynomial `K(D) = (-1) ^ x * q ^ (y - 2 * x) * ⟨D⟩` is the same for
any two diagrams of a link in `ℝ³`, and for a link with a component it is `q + q⁻¹` times the
Jones polynomial with `-q` put for `t ^ (1 / 2)`; the latter satisfies the skein relation and is
`1` on the unknot (`LinkPoly.jones_skein`, `LinkPoly.jones_eq_one_of_isDiagramOf_unknot`).

Route: the source refers to Kauffman for the invariance: by Reidemeister's theorem two diagrams
of a link differ by Reidemeister moves, and the scaled bracket is checked on each move; the
relation with the Jones polynomial then follows from the skein relation, which determines it.
Here Reidemeister's theorem is `Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent` (two
oriented codes of one link are related by relabellings and oriented Reidemeister moves), and the
check on the moves is `LinkPoly.jones_eq_of_orientedReidemeisterEquivalent`, which rests on the
behaviour of the Kauffman bracket under the three moves; the two are combined in
`LinkPoly.jones_eq_of_isDiagramOf`.
Departure: the Jones polynomial of a diagram is here the Kauffman state sum with the writhe
factor, for which the skein relation is proved; no uniqueness argument is used: for a code
with a crossing or a loop, `K` is `q + q⁻¹` times the Jones state sum at `-q`, term by term
(`LinkPoly.unnormalizedJones_eq_mul_eval₂_jones`, from `LinkPoly.scaled_qSum_eval₂`).  The
invariance of `K` is deduced from that of the Jones
polynomial through this identity (`LinkPoly.unnormalizedJones_eq_of_jones_eq`).  A diagram of a
link with `n` components has `n` components (`Diagram.PD.IsDiagramOf.numComponents_eq`), so it has
a crossing or a loop when `n` is positive (`LinkPoly.pos_of_isDiagramOf`), and it is the code
without crossings and loops, on which `K = 1`, when `n = 0` (`LinkPoly.eq_zero_of_isDiagramOf`,
`LinkPoly.unnormalizedJones_eq_one`). -/
theorem unnormalizedJones_eq_of_isDiagramOf_proved :
    (∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D₁ D₂ : Diagram.PD) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation),
        D₁.IsDiagramOf o₁ L → D₂.IsDiagramOf o₂ L →
        unnormalizedJones D₁ o₁ = unnormalizedJones D₂ o₂) ∧
      (∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D₁ D₂ : Diagram.PD) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation) (u : ℤ[T;T⁻¹]ˣ),
        0 < n → (u : ℤ[T;T⁻¹]) = -T 1 → D₁.IsDiagramOf o₁ L → D₂.IsDiagramOf o₂ L →
        unnormalizedJones D₁ o₁ =
          (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D₂ o₂)) ∧
      (∀ P M Z : Σ D : Diagram.PD, D.Orientation, Diagram.PD.IsSkeinTriple P M Z →
        T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2) ∧
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o Knot.unknot → jones D o = 1 :=
  ⟨fun _ _ _ _ _ _ h₁ h₂ =>
      unnormalizedJones_eq_of_jones_eq h₁ h₂ fun _ => jones_eq_of_isDiagramOf h₁ h₂,
    fun _ _ _ _ _ _ u hn hu h₁ h₂ =>
      unnormalizedJones_eq_mul_of_jones_eq hn h₁ (jones_eq_of_isDiagramOf h₁ h₂) u hu,
    fun _ _ _ h => jones_skein h, fun _ _ h => jones_eq_one_of_isDiagramOf_unknot h⟩

/-- The Jones polynomial of a link with a component, with `-q` put for `t ^ (1 / 2)`, times
`q + q⁻¹` is the unnormalized Jones polynomial of the link, each computed from any diagram.

Route: the sources state this as the definition of the normalization: the Jones polynomial is
the unnormalized one divided by `q + q⁻¹`, and it agrees with the polynomial of the skein
relation because the scaled bracket satisfies that relation and is invariant under the
Reidemeister moves.  Here the independence of the diagrams is
`LinkPoly.jones_eq_of_isDiagramOf`, that is Reidemeister's theorem
`Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent` with the invariance of the Jones
polynomial under the moves `LinkPoly.jones_eq_of_orientedReidemeisterEquivalent`.
Departure: the Jones polynomial of a diagram is the Kauffman state sum with the writhe factor,
so on one diagram the identity is a comparison of two state sums
(`LinkPoly.unnormalizedJones_eq_mul_eval₂_jones`, from `LinkPoly.scaled_qSum_eval₂`), valid as
soon as the diagram has a crossing or a loop (`LinkPoly.pos_of_isDiagramOf`); the skein relation
is not used. -/
theorem eval₂_jones_mul_eq_unnormalizedJones_proved
    (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation) (u : ℤ[T;T⁻¹]ˣ)
    (hn : 0 < n) (hu : (u : ℤ[T;T⁻¹]) = -T 1) (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D' o') * (T 1 + T (-1)) = unnormalizedJones D o := by
  rw [mul_comm]
  exact (unnormalizedJones_eq_mul_of_jones_eq hn hD (jones_eq_of_isDiagramOf hD hD') u hu).symm

end LinkPoly
