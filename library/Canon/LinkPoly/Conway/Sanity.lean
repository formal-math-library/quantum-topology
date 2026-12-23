/-
Tests of the Conway polynomial of an oriented link diagram.
-/
import Canon.LinkPoly.Conway
import Canon.LinkPoly.Homfly
import Canon.Diagram.Skein
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.LinkPoly.ConwayParity
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Tests of the Conway polynomial

* Diagrams without crossings: the round circle has `∇ = 1`, and so is the empty diagram given
  `∇ = 1`; the diagrams of the unlinks with two or more components have `∇ = 0`; a diagram with
  a circle that is disjoint from the rest has `∇ = 0`.
* The coefficients of `∇` are the sums `conway.coeff`, `∇` has no terms beyond `z ^ n` for a
  diagram with `n` crossings, and `∇` depends on the orientation only through the directions of
  the strands at the crossings.
* Values on the standard diagrams: the diagrams of the unknot with one and with two crossings
  have `∇ = 1`; the Hopf link has `∇ = z` or `∇ = -z` according to the sign of its two crossings,
  and the diagram of the unlink obtained by changing one of its crossings has `∇ = 0`; both
  trefoils have `∇ = 1 + z ^ 2`, with either direction; the figure-eight knot has
  `∇ = 1 - z ^ 2`; the Whitehead link has `∇ = z ^ 3`; for the knot `8_19` the polynomial `∇` is
  monic of degree `6`, twice its genus.
* The torus link of type `(2, 4)`, the example of the source for the change of the orientation of
  one component: `∇ = z ^ 3 + 2 z` and `∇ = -2 z`, and for its mirror image `∇ = -z ^ 3 - 2 z` and
  `∇ = 2 z`.
* The table of the source for the knots `5_1`, `5_2`, `6_1`, `6_2`, `6_3` and `8_19`, as closed
  braids; mirror images and reversed orientations of knots with at most six crossings have the
  same `∇`.
* The starting arc: for a planar diagram the sums that define the coefficients do not depend on
  the arc on which the walk starts.
* Conway's relations: `∇(L₊) - ∇(L₋) = z * ∇(L₀)` for all skein triples of planar diagrams, and
  planar diagrams that differ by a relabelling or a Reidemeister move have the same `∇`; every
  function on oriented diagrams with these properties and the value `1` on the round circle is
  the Conway polynomial on the planar diagrams other than the empty one, among them the diagrams
  of the tests.
* Knots and closed braids: for a diagram of a knot `∇` has constant term `1` and only even powers
  of `z`; on the closure diagram of a braid `∇` is the Conway polynomial of the braid, and
  `∇(t^(1/2) - t^(-1/2))` is the Alexander polynomial of its Burau representation.
-/

namespace LinkPoly

namespace ConwaySanity

open Diagram Diagram.Example Polynomial

/-! ### Diagrams without crossings -/

/-- A diagram without crossings has Conway polynomial `1` if it is a single circle or the empty
diagram, and `0` otherwise. -/
theorem conway_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0) :
    conway D o = if D.loops ≤ 1 then 1 else 0 := by
  have hn : ¬ 0 < D.numCrossings := by omega
  have hS : ∀ S : Finset D.Crossing, conway.Contributes D o S ↔ D.loops ≤ 1 := by
    intro S
    unfold conway.Contributes
    rw [dif_neg hn]
  have hu : (Finset.univ : Finset D.Crossing) = ∅ := by
    have : IsEmpty D.Crossing := by
      unfold PD.Crossing
      rw [h]
      infer_instance
    exact Finset.univ_eq_empty
  rw [conway, h, ← Nat.range_succ_eq_Iic]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, conway.coeff, hu,
    Finset.powersetCard_zero, hS]
  by_cases hl : D.loops ≤ 1
  · simp [hl]
  · simp [hl]

/-- The round circle has Conway polynomial `1`, whichever way it is directed. -/
theorem conway_unknot (o : unknot.Orientation) : conway unknot o = 1 := by
  rw [conway_of_numCrossings_eq_zero unknot o rfl]
  rfl

/-- The diagram without components is given the Conway polynomial `1`, as it is given the Jones
polynomial `1`. -/
theorem conway_empty (o : Example.empty.Orientation) : conway Example.empty o = 1 := by
  rw [conway_of_numCrossings_eq_zero Example.empty o rfl]
  rfl

/-- The crossingless diagram of an unlink with two or more components has Conway polynomial
`0`. -/
theorem conway_unlink (k : ℕ) (hk : 2 ≤ k) (o : (unlink k).Orientation) :
    conway (unlink k) o = 0 := by
  rw [conway_of_numCrossings_eq_zero (unlink k) o rfl]
  exact if_neg (by show ¬ k ≤ 1; omega)

/-- A diagram with crossings and with a circle that is disjoint from the rest has Conway
polynomial `0`: it is a diagram of a split link. -/
theorem conway_eq_zero_of_loops_pos (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings)
    (hl : 0 < D.loops) : conway D o = 0 := by
  have hS : ∀ S : Finset D.Crossing, ¬ conway.Contributes D o S := by
    intro S hS
    unfold conway.Contributes at hS
    rw [dif_pos h] at hS
    omega
  have hc : ∀ k, conway.coeff D o k = 0 := by
    intro k
    unfold conway.coeff
    rw [Finset.filter_false_of_mem (fun S _ => hS S)]
    rfl
  simp [conway, hc]

/-! ### Coefficients -/

/-- The coefficient of `z ^ k` in the Conway polynomial of a diagram with at least `k` crossings
is the sum over the contributing sets of `k` crossings. -/
theorem coeff_conway (D : PD) (o : D.Orientation) (k : ℕ) (hk : k ≤ D.numCrossings) :
    (conway D o).coeff k = conway.coeff D o k := by
  rw [conway, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_Iic.mpr hk)]

/-- The Conway polynomial of a diagram with `n` crossings has no terms beyond `z ^ n`. -/
theorem coeff_conway_of_lt (D : PD) (o : D.Orientation) (k : ℕ) (hk : D.numCrossings < k) :
    (conway D o).coeff k = 0 := by
  rw [conway, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  rw [if_neg (by rw [Finset.mem_Iic]; omega)]

/-- The Conway polynomial as the sum of its terms. -/
theorem conway_eq_sum_range (D : PD) (o : D.Orientation) :
    conway D o =
      ∑ k ∈ Finset.range (D.numCrossings + 1), monomial k (conway.coeff D o k) := by
  rw [conway, Nat.range_succ_eq_Iic]

/-- The Conway polynomial depends on the orientation only through the directions of the strands
at the crossings: the directions chosen on the circles without crossings play no role. -/
theorem conway_congr (D : PD) (o o' : D.Orientation) (h : o.out = o'.out) :
    conway D o = conway D o' := by
  obtain ⟨out, h1, h2, ld⟩ := o
  obtain ⟨out', h1', h2', ld'⟩ := o'
  simp only at h
  subst h
  rfl

/-! ### Values on the standard diagrams -/

/-- The coefficients of the Conway polynomial for the standard diagrams of the unknot: the two
diagrams with one crossing and the diagram with two crossings. -/
theorem conway_coeff_unknot_diagrams :
    (conway.coeff kink kinkOrientation 0 = 1 ∧ conway.coeff kink kinkOrientation 1 = 0) ∧
    (conway.coeff kinkNeg kinkNegOrientation 0 = 1 ∧
      conway.coeff kinkNeg kinkNegOrientation 1 = 0) ∧
    (conway.coeff twoCrossingUnknot twoCrossingUnknotOrientation 0 = 1 ∧
      conway.coeff twoCrossingUnknot twoCrossingUnknotOrientation 1 = 0 ∧
      conway.coeff twoCrossingUnknot twoCrossingUnknotOrientation 2 = 0) := by
  decide

/-- The coefficients of the Conway polynomial for the Hopf link with two positive and with two
negative crossings, and for the diagrams of the unlink obtained from the Hopf link by changing a
crossing. -/
theorem conway_coeff_hopf :
    (conway.coeff hopf hopfOrientation 0 = 0 ∧ conway.coeff hopf hopfOrientation 1 = 1 ∧
      conway.coeff hopf hopfOrientation 2 = 0) ∧
    (conway.coeff hopf hopfOrientationNeg 0 = 0 ∧ conway.coeff hopf hopfOrientationNeg 1 = -1 ∧
      conway.coeff hopf hopfOrientationNeg 2 = 0) ∧
    (∀ c : Fin 2, ∀ k < 3,
      conway.coeff (hopf.crossingChange c) (hopfOrientation.crossingChange c) k = 0) := by
  decide

/-- The coefficients of the Conway polynomial for the two trefoils, with both directions. -/
theorem conway_coeff_trefoil :
    (conway.coeff trefoilLeft trefoilLeftOrientation 0 = 1 ∧
      conway.coeff trefoilLeft trefoilLeftOrientation 1 = 0 ∧
      conway.coeff trefoilLeft trefoilLeftOrientation 2 = 1 ∧
      conway.coeff trefoilLeft trefoilLeftOrientation 3 = 0) ∧
    (conway.coeff trefoilRight trefoilRightOrientation 0 = 1 ∧
      conway.coeff trefoilRight trefoilRightOrientation 1 = 0 ∧
      conway.coeff trefoilRight trefoilRightOrientation 2 = 1 ∧
      conway.coeff trefoilRight trefoilRightOrientation 3 = 0) ∧
    (∀ k < 4,
      conway.coeff trefoilLeft trefoilLeftOrientationRev k =
        conway.coeff trefoilLeft trefoilLeftOrientation k ∧
      conway.coeff trefoilRight trefoilRightOrientationRev k =
        conway.coeff trefoilRight trefoilRightOrientation k) := by
  decide

/-- The coefficients of the Conway polynomial for the figure-eight knot. -/
theorem conway_coeff_figureEight :
    conway.coeff figureEight figureEightOrientation 0 = 1 ∧
      conway.coeff figureEight figureEightOrientation 1 = 0 ∧
      conway.coeff figureEight figureEightOrientation 2 = -1 ∧
      conway.coeff figureEight figureEightOrientation 3 = 0 ∧
      conway.coeff figureEight figureEightOrientation 4 = 0 := by
  decide

/-- The Conway polynomials of the standard diagrams of the unknot: the diagrams with one crossing,
of writhe `1` and `-1`, and the diagram with two crossings have `∇ = 1`. -/
theorem conway_unknot_diagrams :
    conway kink kinkOrientation = 1 ∧ conway kinkNeg kinkNegOrientation = 1 ∧
      conway twoCrossingUnknot twoCrossingUnknotOrientation = 1 := by
  obtain ⟨h1, h2, h3⟩ := conway_coeff_unknot_diagrams
  refine ⟨?_, ?_, ?_⟩
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 2, monomial k (conway.coeff kink kinkOrientation k) = 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, h1.1, h1.2]
    simp
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 2, monomial k (conway.coeff kinkNeg kinkNegOrientation k) = 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, h2.1, h2.2]
    simp
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 3,
      monomial k (conway.coeff twoCrossingUnknot twoCrossingUnknotOrientation k) = 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h3.1, h3.2.1, h3.2.2]
    simp

/-- The Hopf link with two positive crossings has Conway polynomial `z`; with one component
reversed its two crossings are negative and its Conway polynomial is `-z`; changing one crossing
of the diagram gives a diagram of the unlink, whose Conway polynomial is `0`. -/
theorem conway_hopf :
    ((∀ c, hopf.sign hopfOrientation c = 1) ∧ conway hopf hopfOrientation = X) ∧
    ((∀ c, hopf.sign hopfOrientationNeg c = -1) ∧ conway hopf hopfOrientationNeg = -X) ∧
    ∀ c : Fin 2, conway (hopf.crossingChange c) (hopfOrientation.crossingChange c) = 0 := by
  obtain ⟨h4, h5, h6⟩ := conway_coeff_hopf
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, fun c => ?_⟩
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 3, monomial k (conway.coeff hopf hopfOrientation k) = X
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h4.1, h4.2.1, h4.2.2]
    simp [monomial_one_one_eq_X]
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 3, monomial k (conway.coeff hopf hopfOrientationNeg k) = -X
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h5.1, h5.2.1, h5.2.2]
    simp [monomial_neg, monomial_one_one_eq_X]
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 3,
      monomial k (conway.coeff (hopf.crossingChange c) (hopfOrientation.crossingChange c) k) = 0
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [h6 c k (Finset.mem_range.1 hk), monomial_zero_right]

/-- The left-handed trefoil, whose three crossings are negative, and the right-handed trefoil,
whose three crossings are positive, have Conway polynomial `1 + z ^ 2`, and so do these diagrams
with the opposite direction.  The figure-eight knot has Conway polynomial `1 - z ^ 2`, so the
Conway polynomial tells it from the trefoils. -/
theorem conway_knots :
    ((∀ c, trefoilLeft.sign trefoilLeftOrientation c = -1) ∧
      conway trefoilLeft trefoilLeftOrientation = 1 + X ^ 2) ∧
    ((∀ c, trefoilRight.sign trefoilRightOrientation c = 1) ∧
      conway trefoilRight trefoilRightOrientation = 1 + X ^ 2) ∧
    conway trefoilLeft trefoilLeftOrientationRev = 1 + X ^ 2 ∧
    conway trefoilRight trefoilRightOrientationRev = 1 + X ^ 2 ∧
    conway figureEight figureEightOrientation = 1 - X ^ 2 ∧
    conway figureEight figureEightOrientation ≠ conway trefoilLeft trefoilLeftOrientation := by
  obtain ⟨h7, h8, h9⟩ := conway_coeff_trefoil
  have h10 := conway_coeff_figureEight
  have hL : conway trefoilLeft trefoilLeftOrientation = 1 + X ^ 2 := by
    rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 4,
      monomial k (conway.coeff trefoilLeft trefoilLeftOrientation k) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2]
    simp [monomial_one_right_eq_X_pow]
  have hR : conway trefoilRight trefoilRightOrientation = 1 + X ^ 2 := by
    rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 4,
      monomial k (conway.coeff trefoilRight trefoilRightOrientation k) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2]
    simp [monomial_one_right_eq_X_pow]
  have hE : conway figureEight figureEightOrientation = 1 - X ^ 2 := by
    rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 5,
      monomial k (conway.coeff figureEight figureEightOrientation k) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h10.1, h10.2.1, h10.2.2.1, h10.2.2.2.1,
      h10.2.2.2.2]
    simp [monomial_neg, monomial_one_right_eq_X_pow, sub_eq_add_neg]
  refine ⟨⟨by decide, hL⟩, ⟨by decide, hR⟩, ?_, ?_, hE, ?_⟩
  · rw [← hL, conway_eq_sum_range, conway_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk => by rw [(h9 k (Finset.mem_range.1 hk)).1]
  · rw [← hR, conway_eq_sum_range, conway_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk => by rw [(h9 k (Finset.mem_range.1 hk)).2]
  · intro h
    have h2 : (conway figureEight figureEightOrientation).coeff 2 =
        (conway trefoilLeft trefoilLeftOrientation).coeff 2 := by rw [h]
    rw [coeff_conway _ _ 2 (by decide), coeff_conway _ _ 2 (by decide), h10.2.2.1, h7.2.2.1] at h2
    exact absurd h2 (by decide)

/-- An orientation of the standard diagram of the Whitehead link. -/
def whiteheadOrientation : whitehead.Orientation :=
  ⟨outOf ![0, 0, 0, 3, 3], by decide, by decide, fun i => i.elim0⟩

set_option maxRecDepth 100000 in
/-- The Whitehead link has Conway polynomial `z ^ 3`.  The knot `8_19`, the torus knot of type
`(3, 4)`, is fibred of genus `3`: its Conway polynomial is monic of degree `6`, and its constant
term is `1`. -/
theorem conway_whitehead_knot819 :
    conway whitehead whiteheadOrientation = X ^ 3 ∧
    (conway knot819 knot819Orientation).natDegree = 6 ∧
    (conway knot819 knot819Orientation).leadingCoeff = 1 ∧
    (conway knot819 knot819Orientation).coeff 0 = 1 := by
  have hw : conway.coeff whitehead whiteheadOrientation 0 = 0 ∧
      conway.coeff whitehead whiteheadOrientation 1 = 0 ∧
      conway.coeff whitehead whiteheadOrientation 2 = 0 ∧
      conway.coeff whitehead whiteheadOrientation 3 = 1 ∧
      conway.coeff whitehead whiteheadOrientation 4 = 0 ∧
      conway.coeff whitehead whiteheadOrientation 5 = 0 := by decide +kernel
  have h : conway.coeff knot819 knot819Orientation 0 = 1 ∧
      conway.coeff knot819 knot819Orientation 6 = 1 ∧
      conway.coeff knot819 knot819Orientation 7 = 0 ∧
      conway.coeff knot819 knot819Orientation 8 = 0 := by decide +kernel
  have h6 : (conway knot819 knot819Orientation).coeff 6 = 1 := by
    rw [coeff_conway _ _ 6 (by decide), h.2.1]
  have hdeg : (conway knot819 knot819Orientation).natDegree = 6 := by
    refine le_antisymm ((Polynomial.natDegree_le_iff_coeff_eq_zero).2 fun k hk => ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [h6]; exact one_ne_zero))
    by_cases hk8 : k ≤ 8
    · rw [coeff_conway _ _ k hk8]
      have hk' : k = 7 ∨ k = 8 := by omega
      rcases hk' with rfl | rfl
      · exact h.2.2.1
      · exact h.2.2.2
    · exact coeff_conway_of_lt _ _ k (by
        change 8 < k
        omega)
  refine ⟨?_, hdeg, ?_, ?_⟩
  · rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 6, monomial k (conway.coeff whitehead whiteheadOrientation k) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hw.1, hw.2.1,
      hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2]
    simp [monomial_one_right_eq_X_pow]
  · rw [Polynomial.leadingCoeff, hdeg, h6]
  · rw [coeff_conway _ _ 0 (by decide), h.1]

/-! ### The table of knots, mirror images and reversed orientations -/

/-- The diagram whose arcs are listed in a table: the arc at the dart `i` of the crossing `c` ends
at the dart `t c i`, and at every crossing the strand through the darts `1` and `3` is the over
strand.  The table is that of a diagram in the plane; where a table is written out, this is
checked by evaluation. -/
def ofTable {n : ℕ} (t : Fin n → Fin 4 → Fin n × ZMod 4)
    (h₁ : ∀ d : Fin n × ZMod 4, t (t d.1 d.2).1 (t d.1 d.2).2 = d)
    (h₂ : ∀ d : Fin n × ZMod 4, t d.1 d.2 ≠ d)
    (h₃ : IsPlanarPairing (fun d : Fin n × ZMod 4 => t d.1 d.2) := by decide +kernel) : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin n × ZMod 4 => t d.1 d.2) := ⟨h₃⟩
  ⟨n, fun d => t d.1 d.2, h₁, h₂, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The closure of the braid `σ₁ ^ 4` on two strands, a diagram of the torus link of type
`(2, 4)` with four crossings; the strands of the braid run upwards and the crossings are numbered
from the bottom. -/
def torusLink24 : PD :=
  ofTable ![![(3, 1), (1, 0), (1, 3), (3, 2)], ![(0, 1), (2, 0), (2, 3), (0, 2)],
    ![(1, 1), (3, 0), (3, 3), (1, 2)], ![(2, 1), (0, 0), (0, 3), (2, 2)]] (by decide) (by decide)

/-- The closure of the braid `σ₁ ^ 5` on two strands: the knot `5_1`. -/
def knot51 : PD :=
  ofTable ![![(4, 1), (1, 0), (1, 3), (4, 2)], ![(0, 1), (2, 0), (2, 3), (0, 2)],
    ![(1, 1), (3, 0), (3, 3), (1, 2)], ![(2, 1), (4, 0), (4, 3), (2, 2)],
    ![(3, 1), (0, 0), (0, 3), (3, 2)]] (by decide) (by decide)

/-- The closure of the braid `σ₁ ^ 3 σ₂ σ₁⁻¹ σ₂` on three strands, a diagram of the knot `5_2`
with six crossings. -/
def knot52 : PD :=
  ofTable ![![(5, 2), (1, 0), (1, 3), (4, 3)], ![(0, 1), (2, 0), (2, 3), (0, 2)],
    ![(1, 1), (3, 3), (4, 0), (1, 2)], ![(5, 1), (5, 0), (4, 1), (2, 1)],
    ![(2, 2), (3, 2), (5, 3), (0, 3)], ![(3, 1), (3, 0), (0, 0), (4, 2)]] (by decide) (by decide)

/-- The closure of the braid `σ₁ ^ 2 σ₂ σ₁⁻¹ σ₃⁻¹ σ₂ σ₃⁻¹` on four strands, a diagram of the knot
`6_1` with seven crossings. -/
def knot61 : PD :=
  ofTable ![![(5, 2), (1, 0), (1, 3), (3, 3)], ![(0, 1), (2, 3), (3, 0), (0, 2)],
    ![(6, 3), (4, 0), (3, 1), (1, 1)], ![(1, 2), (2, 2), (5, 3), (0, 3)],
    ![(2, 1), (6, 2), (6, 1), (5, 0)], ![(4, 3), (6, 0), (0, 0), (3, 2)],
    ![(5, 1), (4, 2), (4, 1), (2, 0)]] (by decide) (by decide)

/-- The closure of the braid `σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ ^ 3` on three strands: the knot `6_2`. -/
def knot62 : PD :=
  ofTable ![![(2, 3), (5, 2), (1, 3), (2, 0)], ![(5, 1), (3, 0), (2, 1), (0, 2)],
    ![(0, 3), (1, 2), (3, 3), (0, 0)], ![(1, 1), (4, 0), (4, 3), (2, 2)],
    ![(3, 1), (5, 0), (5, 3), (3, 2)], ![(4, 1), (1, 0), (0, 1), (4, 2)]] (by decide) (by decide)

/-- The closure of the braid `σ₁⁻² σ₂ σ₁⁻¹ σ₂ ^ 2` on three strands: the knot `6_3`. -/
def knot63 : PD :=
  ofTable ![![(3, 3), (5, 2), (1, 1), (1, 0)], ![(0, 3), (0, 2), (2, 3), (3, 0)],
    ![(5, 1), (4, 0), (3, 1), (1, 2)], ![(1, 3), (2, 2), (4, 3), (0, 0)],
    ![(2, 1), (5, 0), (5, 3), (3, 2)], ![(4, 1), (2, 0), (0, 1), (4, 2)]] (by decide) (by decide)

/-- The orientation of the closure of `σ₁ ^ 4` in which both strands of the braid run upwards:
the four crossings are positive. -/
def torusLink24Orientation : torusLink24.Orientation :=
  ⟨outOf ![1, 1, 1, 1], by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the closure of `σ₁ ^ 4` with one of the two components reversed: the four
crossings are negative. -/
def torusLink24OrientationRev : torusLink24.Orientation :=
  ⟨outOf ![0, 2, 0, 2], by decide, by decide, fun i => i.elim0⟩

/-- The orientation of a closed braid in which the strands run upwards, for `5_1`. -/
def knot51Orientation : knot51.Orientation :=
  ⟨outOf ![1, 1, 1, 1, 1], by decide, by decide, fun i => i.elim0⟩

/-- The orientation of a closed braid in which the strands run upwards, for `5_2`. -/
def knot52Orientation : knot52.Orientation :=
  ⟨outOf ![1, 1, 1, 1, 2, 1], by decide, by decide, fun i => i.elim0⟩

/-- The orientation of a closed braid in which the strands run upwards, for `6_1`. -/
def knot61Orientation : knot61.Orientation :=
  ⟨outOf ![1, 1, 1, 2, 2, 1, 2], by decide, by decide, fun i => i.elim0⟩

/-- The orientation of a closed braid in which the strands run upwards, for `6_2`. -/
def knot62Orientation : knot62.Orientation :=
  ⟨outOf ![2, 1, 2, 1, 1, 1], by decide, by decide, fun i => i.elim0⟩

/-- The orientation of a closed braid in which the strands run upwards, for `6_3`. -/
def knot63Orientation : knot63.Orientation :=
  ⟨outOf ![2, 2, 1, 2, 1, 1], by decide, by decide, fun i => i.elim0⟩

/-- The same directions of the strands, on the mirror image of the diagram. -/
def mirrorOrientation {D : PD} (o : D.Orientation) : D.mirror.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The orientation with the directions of all components reversed. -/
def reverseOrientation {D : PD} (o : D.Orientation) : D.Orientation :=
  ⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
    fun i => !o.loopDir i⟩

/-- The Conway polynomial of a diagram whose coefficients are listed. -/
theorem conway_eq_sum_of_coeff (D : PD) (o : D.Orientation) (l : List ℤ)
    (h : ∀ k ≤ D.numCrossings, conway.coeff D o k = l.getD k 0) :
    conway D o = ∑ k ∈ Finset.range (D.numCrossings + 1), monomial k (l.getD k 0) := by
  rw [conway_eq_sum_range]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (by rw [Finset.mem_range] at hk; omega)]

/-- Two diagrams with the same number of crossings and the same coefficients have the same Conway
polynomial. -/
theorem conway_eq_of_coeff_eq (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (hn : D'.numCrossings = D.numCrossings)
    (h : ∀ k ≤ D.numCrossings, conway.coeff D' o' k = conway.coeff D o k) :
    conway D' o' = conway D o := by
  rw [conway_eq_sum_range, conway_eq_sum_range, hn]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (by rw [Finset.mem_range] at hk; omega)]

/-- The coefficients of the Conway polynomial of the torus link of type `(2, 4)`: `0, 2, 0, 1, 0`
when its four crossings are positive, and `0, -2, 0, 0, 0` when one component is reversed. -/
theorem conway_coeff_torusLink24 :
    (conway.coeff torusLink24 torusLink24Orientation 0 = 0 ∧
      conway.coeff torusLink24 torusLink24Orientation 1 = 2 ∧
      conway.coeff torusLink24 torusLink24Orientation 2 = 0 ∧
      conway.coeff torusLink24 torusLink24Orientation 3 = 1 ∧
      conway.coeff torusLink24 torusLink24Orientation 4 = 0) ∧
    (conway.coeff torusLink24 torusLink24OrientationRev 0 = 0 ∧
      conway.coeff torusLink24 torusLink24OrientationRev 1 = -2 ∧
      conway.coeff torusLink24 torusLink24OrientationRev 2 = 0 ∧
      conway.coeff torusLink24 torusLink24OrientationRev 3 = 0 ∧
      conway.coeff torusLink24 torusLink24OrientationRev 4 = 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The torus link of type `(2, 4)`, the example of the source for the change of the orientation
of one component: with its four crossings positive it has `∇ = z ^ 3 + 2 z`, with one component
reversed `∇ = -2 z`; its mirror image has `∇ = -z ^ 3 - 2 z` and, with one component reversed,
`∇ = 2 z`. -/
theorem conway_torusLink24 :
    ((∀ c, torusLink24.sign torusLink24Orientation c = 1) ∧
      conway torusLink24 torusLink24Orientation = X ^ 3 + 2 * X) ∧
    ((∀ c, torusLink24.sign torusLink24OrientationRev c = -1) ∧
      conway torusLink24 torusLink24OrientationRev = -(2 * X)) ∧
    conway torusLink24.mirror (mirrorOrientation torusLink24Orientation) = -X ^ 3 - 2 * X ∧
    conway torusLink24.mirror (mirrorOrientation torusLink24OrientationRev) = 2 * X := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_, ?_⟩
  · rw [conway_eq_sum_of_coeff _ _ [0, 2, 0, 1, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 5, _ = _
    simp [Finset.sum_range_succ, monomial_one_right_eq_X_pow, ← C_mul_X_eq_monomial]
    ring
  · rw [conway_eq_sum_of_coeff _ _ [0, -2, 0, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 5, _ = _
    simp [Finset.sum_range_succ, ← C_mul_X_eq_monomial]
  · rw [conway_eq_sum_of_coeff _ _ [0, -2, 0, -1, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 5, _ = _
    simp [Finset.sum_range_succ, monomial_neg, monomial_one_right_eq_X_pow,
      ← C_mul_X_eq_monomial]
    ring
  · rw [conway_eq_sum_of_coeff _ _ [0, 2, 0, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 5, _ = _
    simp [Finset.sum_range_succ, ← C_mul_X_eq_monomial]

set_option maxRecDepth 100000 in
/-- Values of the table of the source, for the knots `5_1`, `5_2`, `6_1`, `6_2`, `6_3` and `8_19`;
with the trefoil and the figure-eight knot these are all the knots with at most six crossings.
For `6_2` the coefficient of `z ^ 4` is `-1`, as the source computes from its Gauss diagram. -/
theorem conway_table :
    conway knot51 knot51Orientation = 1 + 3 * X ^ 2 + X ^ 4 ∧
    conway knot52 knot52Orientation = 1 + 2 * X ^ 2 ∧
    conway knot61 knot61Orientation = 1 - 2 * X ^ 2 ∧
    conway knot62 knot62Orientation = 1 - X ^ 2 - X ^ 4 ∧
    conway knot63 knot63Orientation = 1 + X ^ 2 + X ^ 4 ∧
    conway knot819 knot819Orientation = 1 + 5 * X ^ 2 + 5 * X ^ 4 + X ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conway_eq_sum_of_coeff _ _ [1, 0, 3, 0, 1, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 6, _ = _
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  · rw [conway_eq_sum_of_coeff _ _ [1, 0, 2, 0, 0, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 7, _ = _
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  · rw [conway_eq_sum_of_coeff _ _ [1, 0, -2, 0, 0, 0, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 8, _ = _
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, sub_eq_add_neg]
  · rw [conway_eq_sum_of_coeff _ _ [1, 0, -1, 0, -1, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 7, _ = _
    simp [Finset.sum_range_succ, monomial_neg, monomial_one_right_eq_X_pow, sub_eq_add_neg]
  · rw [conway_eq_sum_of_coeff _ _ [1, 0, 1, 0, 1, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 7, _ = _
    simp [Finset.sum_range_succ, monomial_one_right_eq_X_pow]
  · rw [conway_eq_sum_of_coeff _ _ [1, 0, 5, 0, 5, 0, 1, 0, 0] (by decide +kernel)]
    change ∑ k ∈ Finset.range 9, _ = _
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

set_option maxRecDepth 100000 in
/-- The Conway polynomial of a knot does not change when the knot is replaced by its mirror image
or when its orientation is reversed: this holds for the diagrams above of the trefoil, of the
figure-eight knot and of the knots `5_1`, `5_2`, `6_2` and `6_3`. -/
theorem conway_mirror_reverse :
    ∀ K ∈ ([⟨trefoilRight, trefoilRightOrientation⟩, ⟨figureEight, figureEightOrientation⟩,
        ⟨knot51, knot51Orientation⟩, ⟨knot52, knot52Orientation⟩, ⟨knot62, knot62Orientation⟩,
        ⟨knot63, knot63Orientation⟩] : List (Σ D : PD, D.Orientation)),
      conway K.1.mirror (mirrorOrientation K.2) = conway K.1 K.2 ∧
        conway K.1 (reverseOrientation K.2) = conway K.1 K.2 := by
  intro K hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨conway_eq_of_coeff_eq _ _ _ _ rfl (by decide +kernel),
      conway_eq_of_coeff_eq _ _ _ _ rfl (by decide +kernel)⟩

/-! ### The starting arc -/

/-- **The starting arc is immaterial.**  For a planar diagram all of whose components pass
through crossings, the sum over the sets of `k` crossings that are ascending from an arc, of the
products of the local writhes, is the same for every arc of the diagram on which the walk
starts: it is the coefficient of `z ^ k` in the Conway polynomial. -/
theorem conway_coeff_start (D : PD) (o : D.Orientation) (hD : D.IsPlanar) (hl : D.loops = 0)
    (b : D.Dart) (hb : o.out b = true) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset D.Crossing).powersetCard k with conway.IsAscending D o S b,
      ∏ c ∈ S, D.sign o c) = conway.coeff D o k := by
  have hn : 0 < D.numCrossings := Fin.pos b.1
  -- the coefficient of `z ^ k` in the state sum from an arc
  have hcoeff : ∀ b' : D.Dart, (conway.stateSum (X : Polynomial ℤ) ⟨D, o⟩ b').coeff k =
      ∑ S ∈ (Finset.univ : Finset D.Crossing).powersetCard k with conway.IsAscending D o S b',
        ∏ c ∈ S, D.sign o c := by
    intro b'
    unfold conway.stateSum
    rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
    have he : (Finset.univ : Finset D.Crossing).powersetCard k =
        (Finset.univ : Finset (Finset D.Crossing)).filter fun S => S.card = k := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [he, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : conway.IsAscending D o S b'
    · simp only [hS, if_true]
      rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : S.card = k
      · simp [hk]
      · rw [if_neg hk, if_neg (fun h => hk h.symm)]
    · simp [hS]
  have h := congrArg (fun p : Polynomial ℤ => p.coeff k)
    (conway.stateSum_eq_stateSum (X : Polynomial ℤ) ⟨D, o⟩ hD hl b (conway.start D o hn) hb
      (conway.out_start D o hn))
  simp only [hcoeff] at h
  rw [h]
  unfold conway.coeff conway.Contributes
  refine Finset.sum_congr (Finset.filter_congr fun S _ => ?_) fun _ _ => rfl
  rw [dif_pos hn]
  exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩

/-! ### Conway's relations -/

/-- **The skein relation.**  For every skein triple `(L₊, L₋, L₀)` of planar diagrams,
`∇(L₊) - ∇(L₋) = z * ∇(L₀)`. -/
theorem conway_skein (P M Z : Σ D : PD, D.Orientation) (hP : P.1.IsPlanar)
    (hT : PD.IsSkeinTriple P M Z) : conway P.1 P.2 - conway M.1 M.2 = X * conway Z.1 Z.2 := by
  simpa using isHomflyPT_conway.skein P M Z Fact.out hT

/-- The right-handed trefoil is the diagram `L₊` of a skein triple at each of its crossings, so
the relation above is not empty; the diagram `L₋` of such a triple has Conway polynomial `1` and
its diagram `L₀` has Conway polynomial `z`. -/
theorem conway_smoothing_trefoilRight (c : Fin 3) :
    ∃ Z : Σ D : PD, D.Orientation,
      PD.IsSkeinTriple ⟨trefoilRight, trefoilRightOrientation⟩
        ⟨trefoilRight.crossingChange c, trefoilRightOrientation.crossingChange c⟩ Z ∧
      conway (trefoilRight.crossingChange c) (trefoilRightOrientation.crossingChange c) = 1 ∧
      conway Z.1 Z.2 = X := by
  obtain ⟨Z, hZ⟩ := trefoilRight.exists_isSkeinTriple_of_sign_eq_one trefoilRightOrientation c
    (conway_knots.2.1.1 c)
  have h : ∀ c : Fin 3,
      conway.coeff (trefoilRight.crossingChange c) (trefoilRightOrientation.crossingChange c) 0
        = 1 ∧
      conway.coeff (trefoilRight.crossingChange c) (trefoilRightOrientation.crossingChange c) 1
        = 0 ∧
      conway.coeff (trefoilRight.crossingChange c) (trefoilRightOrientation.crossingChange c) 2
        = 0 ∧
      conway.coeff (trefoilRight.crossingChange c) (trefoilRightOrientation.crossingChange c) 3
        = 0 := by
    decide
  have hM : conway (trefoilRight.crossingChange c) (trefoilRightOrientation.crossingChange c) =
      1 := by
    rw [conway_eq_sum_range]
    change ∑ k ∈ Finset.range 4, monomial k (conway.coeff (trefoilRight.crossingChange c)
      (trefoilRightOrientation.crossingChange c) k) = 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      (h c).1, (h c).2.1, (h c).2.2.1, (h c).2.2.2]
    simp
  refine ⟨Z, hZ, hM, ?_⟩
  have hs := conway_skein _ _ Z (by decide) hZ
  rw [conway_knots.2.1.2, hM] at hs
  have hX : (X : Polynomial ℤ) * X = X * conway Z.1 Z.2 := by
    rw [← hs]
    ring
  exact (mul_left_cancel₀ X_ne_zero hX).symm

/-- **Invariance.**  Two planar diagrams that differ by a relabelling, or by a Reidemeister move
with any directions of the strands, have the same Conway polynomial. -/
theorem conway_eq_of_move (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : PD.IsoCarrying D D' o.out o'.out ∨
      ∃ τ, PD.IsOrientedReidemeisterMove τ ⟨D, o⟩ ⟨D', o'⟩) :
    conway D o = conway D' o' :=
  isHomflyPT_conway.invariant ⟨D, o⟩ ⟨D', o'⟩ Fact.out Fact.out h

/-- **Conway's relations.**  The Conway polynomial satisfies the relations of the HOMFLY-PT
polynomial with the parameters `a = 1` and `z`: it is an invariant of oriented link diagrams, it
is `1` on the round circle, and `∇(L₊) - ∇(L₋) = z * ∇(L₀)`. -/
theorem conway_isHomflyPT :
    IsHomflyPT 1 (X : Polynomial ℤ) fun E : Σ D : PD, D.Orientation => conway E.1 E.2 :=
  isHomflyPT_conway

/-- **Conway's relations determine the polynomial.**  Let `P` be a function on oriented link
diagrams, with values in a commutative ring, that is invariant under the Reidemeister moves, is
`1` on the round circle and satisfies `P(L₊) - P(L₋) = z * P(L₀)`, where `z` is not a zero
divisor.  Then on every planar diagram other than the empty one `P` is the value at `z` of the
Conway polynomial. -/
theorem conway_unique {R : Type*} [CommRing R] {z : R} (hz : IsLeftRegular z)
    {P : (Σ D : PD, D.Orientation) → R} (hP : IsHomflyPT 1 z P) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    P ⟨D, o⟩ = (conway D o).eval₂ (Int.castRingHom R) z :=
  (eval₂_conway_eq hz hP D o hD hne).symm

/-- The Conway polynomial is the only polynomial invariant with Conway's relations: a function
`P` on oriented link diagrams with values in the polynomials over `ℤ` in `z` that is invariant
under the Reidemeister moves, is `1` on the round circle and satisfies
`P(L₊) - P(L₋) = z * P(L₀)` is the Conway polynomial on every planar diagram other than the
empty one. -/
theorem conway_unique_polynomial {P : (Σ D : PD, D.Orientation) → Polynomial ℤ}
    (hP : IsHomflyPT 1 (X : Polynomial ℤ) P) (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hne : 0 < D.numCrossings + D.loops) : P ⟨D, o⟩ = conway D o := by
  rw [conway_unique isRegular_X.left hP D o hD hne]
  have h : Int.castRingHom (Polynomial ℤ) = Polynomial.C := RingHom.ext_int _ _
  rw [h, Polynomial.eval₂_C_X]

/-! ### Knots and closed braids -/

/-- The Conway polynomial of a diagram of a knot has constant term `1` and only even powers of
`z`. -/
theorem conway_knot (D : PD) (o : D.Orientation) (h : D.numComponentsB = 1) :
    (conway D o).coeff 0 = 1 ∧ ∀ k, Odd k → (conway D o).coeff k = 0 :=
  ⟨coeff_zero_conway_of_numComponents_eq_one D o h, fun _ hk => coeff_conway_of_odd D o h hk⟩

/-- **Closed braids.**  The Conway polynomial of the closure diagram of a braid word is the
Conway polynomial `Burau.conwayPolynomial` of the braid, the function on braids that Conway's
relations for closed braids define. -/
theorem conway_closureDiagram {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool)) :
    conway (Braid.closureDiagram w) (Braid.closureOrientation w) =
      Burau.conwayPolynomial (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) :=
  isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w

/-- **The Alexander polynomial.**  Let `Δ` be the Alexander polynomial of the Burau
representation of a braid on `n + 1` strands.  When `n` has the parity of the exponent sum of
the braid, as it has when the closure of the braid is a knot, the Conway polynomial `∇` of the
closure diagram satisfies `∇(T - T⁻¹) = Δ(T ^ 2)`, that is `Δ(t) = ∇(t^(1/2) - t^(-1/2))`;
otherwise `∇(T - T⁻¹) = -T Δ(T ^ 2)`. -/
theorem aeval_conway_closureDiagram {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool)) :
    aeval (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (conway (Braid.closureDiagram w) (Braid.closureOrientation w)) =
      (if Even (((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))))
        then 1 else -LaurentPolynomial.T 1) *
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
          (Burau.alexander (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) := by
  rw [conway_closureDiagram]
  exact Burau.aeval_conwayPolynomial _

/-- The diagrams of the tests above are planar: the values computed above are the values on
these diagrams of every function with Conway's relations. -/
theorem conway_unique_diagrams :
    ∀ K ∈ ([⟨hopf, hopfOrientation⟩, ⟨hopf, hopfOrientationNeg⟩,
        ⟨trefoilLeft, trefoilLeftOrientation⟩, ⟨trefoilRight, trefoilRightOrientation⟩,
        ⟨figureEight, figureEightOrientation⟩, ⟨whitehead, whiteheadOrientation⟩,
        ⟨torusLink24, torusLink24Orientation⟩, ⟨torusLink24, torusLink24OrientationRev⟩,
        ⟨knot51, knot51Orientation⟩, ⟨knot52, knot52Orientation⟩, ⟨knot61, knot61Orientation⟩,
        ⟨knot62, knot62Orientation⟩, ⟨knot63, knot63Orientation⟩,
        ⟨knot819, knot819Orientation⟩] : List (Σ D : PD, D.Orientation)),
      K.1.IsPlanar ∧ ∀ P : (Σ D : PD, D.Orientation) → Polynomial ℤ,
        IsHomflyPT 1 (X : Polynomial ℤ) P → P K = conway K.1 K.2 := by
  intro K hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by decide +kernel, fun P hP =>
      conway_unique_polynomial hP _ _ (by decide +kernel) (by decide)⟩

end ConwaySanity

end LinkPoly
