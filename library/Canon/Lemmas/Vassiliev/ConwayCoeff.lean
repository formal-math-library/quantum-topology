/-
The coefficients of the Conway polynomial are Vassiliev invariants.
-/
import Canon.Lemmas.Vassiliev.ResolutionDiagram
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.ConwayCube
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lemmas.RingTheory.PowerSeries.ExpIdeal

/-!
# The coefficients of the Conway polynomial are Vassiliev invariants

The first example of a Vassiliev invariant in the book of Chmutov, Duzhin and Mostovoy (Example
3.1.4): the coefficient of `z ^ n` of the Conway polynomial of a knot is an invariant of order at
most `n`.

A singular knot with `k` double points has a complete resolution whose `2 ^ k` knots are presented
by one diagram with `k` crossings changed (`Vassiliev.exists_isDiagramOf_resolution`), and the
alternating sum of the Conway polynomials of these diagrams has no terms of degree below `k`
(`LinkPoly.conway.sum_crossingChanges_coeff_of_lt`).

## Main results

* `Vassiliev.isVassilievOfOrderLE_coeff_conway`: the coefficient of `z ^ n` of a function of
  knots in `ℝ³` that is the Conway polynomial on every diagram has order at most `n`.
* `Vassiliev.exists_isVassilievOfOrderLE_coeff_conway`: such a function exists.
-/

open scoped Manifold

namespace Vassiliev

open Knot Diagram

/-- **The coefficients of the Conway polynomial** (Chmutov–Duzhin–Mostovoy, Example 3.1.4). Let
`C` be a function of knots in `ℝ³` whose value on a knot is the Conway polynomial of every
oriented diagram of the knot.  Then the coefficient of `z ^ n` of `C` is a Vassiliev invariant of
order at most `n`. -/
theorem isVassilievOfOrderLE_coeff_conway
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ}
    (hC : ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
      D.IsDiagramOf o K → LinkPoly.conway D o = C K)
    (n : ℕ) : Link.IsVassilievOfOrderLE n fun K => (C K).coeff n := by
  have hinv : ∀ L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB L' →
      (C L).coeff n = (C L').coeff n := by
    intro L L' hLL'
    obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link L
    rw [← hC L P o hP, ← hC L' P o (hP.of_isotopic hLL')]
  refine ⟨hinv, fun k K T hk hT => ?_⟩
  obtain ⟨T₀, P, o, c, hT₀, hc, hdiag⟩ := exists_isDiagramOf_resolution K
  refine sum_resolution_eq_zero_of_sum_resolution_eq_zero K hT₀ hT _ hinv ?_
  have hterm : ∀ ε : Fin k → Bool, (C (T₀ ε)).coeff n =
      (fun U : Finset P.Crossing =>
        (LinkPoly.conway (P.crossingChanges U) (o.crossingChanges U)).coeff n)
        ((Finset.univ.filter fun j => ε j = true).image c) := fun ε => by
    rw [← hC _ _ _ (hdiag ε)]
  rw [Finset.sum_congr rfl fun ε _ => by rw [hterm ε],
    Finset.sum_cube_eq_sum_powerset_image c hc fun U : Finset P.Crossing =>
      (LinkPoly.conway (P.crossingChanges U) (o.crossingChanges U)).coeff n]
  have hcard : (Finset.univ.image c).card = k := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have h0 := LinkPoly.conway.sum_crossingChanges_coeff_of_lt o (Finset.univ.image c)
    (j := n) (by rw [hcard]; exact hk)
  simp only [smul_eq_mul]
  rw [h0, mul_zero]

/-- **The Conway polynomial of knots in `ℝ³`.** There is a function of knots whose value on a
knot is the Conway polynomial of every oriented diagram of the knot; for every `n` its coefficient
of `z ^ n` is a Vassiliev invariant of order at most `n`. -/
theorem exists_isVassilievOfOrderLE_coeff_conway :
    ∃ C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      ∀ n : ℕ, Link.IsVassilievOfOrderLE n fun K => (C K).coeff n := by
  have hex := fun K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => PD.exists_isDiagramOf_link K
  choose P o hP using hex
  have hC : ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o' : D.Orientation),
      D.IsDiagramOf o' K → LinkPoly.conway D o' = LinkPoly.conway (P K) (o K) :=
    fun K D o' h => LinkPoly.conway_eq_of_isDiagramOf h (hP K)
  exact ⟨fun K => LinkPoly.conway (P K) (o K), hC, fun n => isVassilievOfOrderLE_coeff_conway hC n⟩

end Vassiliev
