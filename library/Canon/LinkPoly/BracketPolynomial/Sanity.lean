/-
Tests of the Kauffman bracket polynomial.
-/
import Canon.LinkPoly.BracketPolynomial
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# Tests of the Kauffman bracket polynomial

* The rules of the polynomial: it is `1` on the empty diagram, a circle without crossings
  multiplies it by `d = -A ^ 2 - A ^ (-2)`, so that the round circle has the value `d`, and at
  every crossing it is `A` times the polynomial of the `A`-smoothing plus `A⁻¹` times that of
  the `B`-smoothing; and these rules determine it.
* It is the bracket `LinkPoly.kauffmanBracket` of the library, and on a diagram with at least
  one component it is `d` times the state sum in which one circle of every state does not count,
  the polynomial that is `1` on a circle.
* Its behaviour under the Reidemeister moves: the second and the third move do not change it, a
  curl multiplies it by `-A ^ 3` or `-A ^ (-3)`; it is not invariant under the first move.
* Its values on the standard diagrams: unlinks, the diagrams of the unknot with one and with two
  crossings, the Hopf link, the two trefoils and the figure-eight knot.
-/

namespace LinkPoly

namespace BracketPolynomialSanity

open Diagram LaurentPolynomial KauffmanBracketSanity

/-! ### The state sum -/

/-- The polynomial is the Kauffman bracket of the library, in which every circle of a state
counts. -/
theorem bracketPolynomial_eq_kauffmanBracket (D : PD) : bracketPolynomial D = kauffmanBracket D :=
  rfl

/-- The polynomial as a sum of monomials: a state with `a` crossings smoothed the `A` way, `b`
crossings smoothed the `B` way and `c` circles contributes `A ^ (a - b) * d ^ c`. -/
theorem bracketPolynomial_eq_sum (D : PD) :
    bracketPolynomial D = ∑ s : D.State,
      T (((Finset.univ.filter fun c => s c = false).card : ℤ) -
          (Finset.univ.filter fun c => s c = true).card) *
        (-T 2 - T (-2)) ^ D.numCircles s :=
  kauffmanBracket_eq_sum D

/-- Substituting a unit of a commutative ring for the variable gives the state sum at that
unit. -/
theorem eval₂_bracketPolynomial {S : Type*} [CommRing S] (u : Sˣ) (D : PD) :
    eval₂ (Int.castRingHom S) u (bracketPolynomial D) = bracketPolynomialAt u D :=
  eval₂_kauffmanBracket u D

/-- The factor `d` as a Laurent polynomial. -/
theorem delta_eq :
    -(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 = -T 2 - T (-2) := by
  rw [inv_unit_T, IsUnit.unit_spec, T_pow, T_pow]
  norm_num

/-- The factor `d` is not zero. -/
theorem delta_ne_zero : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 :=
  delta_eq ▸ neg_sq_unit_T_sub_ne_zero

/-- The polynomial that is `1` on a circle: on a diagram with a crossing or a circle the bracket
polynomial is `d` times the state sum in which a state with `c` circles contributes
`A ^ (a - b) * d ^ (c - 1)`. -/
theorem bracketPolynomial_eq_delta_mul_sum (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    bracketPolynomial D = (-T 2 - T (-2)) * ∑ s : D.State,
      T (((Finset.univ.filter fun c => s c = false).card : ℤ) -
          (Finset.univ.filter fun c => s c = true).card) *
        (-T 2 - T (-2)) ^ (D.numCircles s - 1) := by
  have h1 := delta_mul_normBracket (isUnit_T (R := ℤ) 1).unit D h
  rw [delta_eq] at h1
  rw [bracketPolynomial_eq_kauffmanBracket, kauffmanBracket, ← h1, normBracket, inv_unit_T,
    IsUnit.unit_spec]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [T_pow, T_pow, T_pow, T_pow, ← T_add]
  congr 2
  ring

/-- On a diagram with a crossing or a circle the polynomial is `d` times exactly one Laurent
polynomial: its value in the normalisation that is `1` on a circle. -/
theorem eq_of_bracketPolynomial_eq_delta_mul {D : PD} {p q : ℤ[T;T⁻¹]}
    (hp : bracketPolynomial D = (-T 2 - T (-2)) * p)
    (hq : bracketPolynomial D = (-T 2 - T (-2)) * q) : p = q :=
  mul_left_cancel₀ delta_ne_zero (hp.symm.trans hq)

/-! ### The rules -/

/-- A diagram without crossings with `k` circles has the value `d ^ k`. -/
theorem bracketPolynomial_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) :
    bracketPolynomial D = (-T 2 - T (-2)) ^ D.loops := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  rw [bracketPolynomial_eq_sum, Fintype.sum_unique, numCircles_of_numCrossings_eq_zero D h]
  simp

/-- The empty diagram has the value `1`. -/
theorem bracketPolynomial_empty : bracketPolynomial Example.empty = 1 :=
  kauffmanBracket_empty

/-- The round circle has the value `d = -A ^ 2 - A ^ (-2)`, which is `d` times the value `1` of
the normalisation in which one circle does not count. -/
theorem bracketPolynomial_unknot : bracketPolynomial Example.unknot = -T 2 - T (-2) :=
  kauffmanBracket_unknot

/-- Two disjoint circles have the value `d ^ 2`. -/
theorem bracketPolynomial_unlink_two :
    bracketPolynomial (Example.unlink 2) = (-T 2 - T (-2)) ^ 2 :=
  kauffmanBracket_unlink 2

/-- The diagram of `k` disjoint circles has the value `d ^ k`. -/
theorem bracketPolynomial_unlink (k : ℕ) :
    bracketPolynomial (Example.unlink k) = (-T 2 - T (-2)) ^ k :=
  kauffmanBracket_unlink k

/-- The disjoint union with a circle: a further circle multiplies the polynomial of every
diagram, the empty one included, by `-(A ^ 2 + A ^ (-2))`. -/
theorem bracketPolynomial_addLoop (D : PD) :
    bracketPolynomial D.addLoop = -(T 2 + T (-2)) * bracketPolynomial D := by
  rw [neg_add, ← sub_eq_add_neg]
  exact kauffmanBracket_addLoop D

/-- The rule at a crossing: the polynomial of a diagram is `A` times the polynomial of the
diagram with the crossing `c` replaced by its `A`-smoothing plus `A⁻¹` times the polynomial of
the diagram with `c` replaced by its `B`-smoothing. -/
theorem bracketPolynomial_resolve (D : PD) (c : D.Crossing) :
    bracketPolynomial D = T 1 * bracketPolynomial (D.resolve c false) +
      T (-1) * bracketPolynomial (D.resolve c true) :=
  kauffmanBracket_resolve D c

/-- The rules determine the polynomial: a function on diagrams with the value `d ^ k` on every
diagram without crossings with `k` circles that satisfies the rule at every crossing is the
bracket polynomial. -/
theorem eq_bracketPolynomial (F : PD → ℤ[T;T⁻¹])
    (h0 : ∀ D : PD, D.numCrossings = 0 → F D = (-T 2 - T (-2)) ^ D.loops)
    (hs : ∀ (D : PD) (c : D.Crossing),
      F D = T 1 * F (D.resolve c false) + T (-1) * F (D.resolve c true)) (D : PD) :
    F D = bracketPolynomial D := by
  induction hn : D.numCrossings generalizing D with
  | zero => rw [h0 D hn, bracketPolynomial_of_numCrossings_eq_zero D hn]
  | succ n ih =>
    have c : D.Crossing := ⟨0, by omega⟩
    have hr : ∀ b, (D.resolve c b).numCrossings = n := fun b => by
      show D.numCrossings - 1 = n
      omega
    rw [hs D c, bracketPolynomial_resolve D c, ih _ (hr false), ih _ (hr true)]

/-! ### Reidemeister moves -/

/-- The polynomial does not depend on the labelling of the code. -/
theorem bracketPolynomial_eq_of_iso {D D' : PD} (h : D.Iso D') :
    bracketPolynomial D = bracketPolynomial D' :=
  kauffmanBracket_eq_of_iso h

/-- The polynomial of the mirror image is the polynomial with `A` and `A⁻¹` exchanged. -/
theorem bracketPolynomial_mirror (D : PD) :
    bracketPolynomial D.mirror = invert (bracketPolynomial D) :=
  kauffmanBracket_mirror D

/-- The second Reidemeister move does not change the polynomial. -/
theorem bracketPolynomial_of_isOmega2 {D D' : PD} (h : D.IsOmega2 D') :
    bracketPolynomial D' = bracketPolynomial D :=
  kauffmanBracket_of_isOmega2 h

/-- The third Reidemeister move does not change the polynomial. -/
theorem bracketPolynomial_of_isOmega3 {D D' : PD} (h : D.IsOmega3 D') :
    bracketPolynomial D' = bracketPolynomial D :=
  kauffmanBracket_of_isOmega3 h

/-- The first Reidemeister move: a curl with a positive crossing multiplies the polynomial by
`-A ^ 3`. -/
theorem bracketPolynomial_of_addsCurl_true {D D' : PD} (h : PD.AddsCurl true D D') :
    bracketPolynomial D' = -T 3 * bracketPolynomial D :=
  kauffmanBracket_of_addsCurl_true h

/-- The first Reidemeister move: a curl with a negative crossing multiplies the polynomial by
`-A ^ (-3)`. -/
theorem bracketPolynomial_of_addsCurl_false {D D' : PD} (h : PD.AddsCurl false D D') :
    bracketPolynomial D' = -T (-3) * bracketPolynomial D :=
  kauffmanBracket_of_addsCurl_false h

/-! ### Values -/

/-- The unknot with one positive crossing has the value `d * -A ^ 3`. -/
theorem bracketPolynomial_kink :
    bracketPolynomial Example.kink = (-T 2 - T (-2)) * -T 3 :=
  kauffmanBracket_kink.trans (mul_comm _ _)

/-- The unknot with one negative crossing has the value `d * -A ^ (-3)`. -/
theorem bracketPolynomial_kinkNeg :
    bracketPolynomial Example.kinkNeg = (-T 2 - T (-2)) * -T (-3) :=
  kauffmanBracket_kinkNeg.trans (mul_comm _ _)

/-- The diagram of the unknot with two crossings in which one strand passes over the other has
the value `d` of the round circle. -/
theorem bracketPolynomial_twoCrossingUnknot :
    bracketPolynomial Example.twoCrossingUnknot = -T 2 - T (-2) :=
  kauffmanBracket_twoCrossingUnknot

/-- The Hopf link has the value `d * (-A ^ 4 - A ^ (-4))`. -/
theorem bracketPolynomial_hopf :
    bracketPolynomial Example.hopf = (-T 2 - T (-2)) * (-T 4 - T (-4)) :=
  kauffmanBracket_hopf

/-- The left-handed trefoil has the value `d * (A ^ 7 - A ^ 3 - A ^ (-5))`. -/
theorem bracketPolynomial_trefoilLeft :
    bracketPolynomial Example.trefoilLeft = (-T 2 - T (-2)) * (T 7 - T 3 - T (-5)) :=
  kauffmanBracket_trefoilLeft

/-- The right-handed trefoil, of writhe `3`, has the value
`d * (A ^ (-7) - A ^ (-3) - A ^ 5)`. -/
theorem bracketPolynomial_trefoilRight :
    bracketPolynomial Example.trefoilRight = (-T 2 - T (-2)) * (T (-7) - T (-3) - T 5) :=
  kauffmanBracket_trefoilRight

/-- The figure-eight knot has the value `d * (A ^ 8 - A ^ 4 + 1 - A ^ (-4) + A ^ (-8))`. -/
theorem bracketPolynomial_figureEight :
    bracketPolynomial Example.figureEight =
      (-T 2 - T (-2)) * (T 8 - T 4 + 1 - T (-4) + T (-8)) :=
  kauffmanBracket_figureEight

/-- The polynomial is not invariant under the first Reidemeister move: the diagram of the unknot
with one crossing and the round circle have different values. -/
theorem bracketPolynomial_kink_ne_unknot :
    bracketPolynomial Example.kink ≠ bracketPolynomial Example.unknot :=
  kauffmanBracket_kink_ne_unknot

/-- The polynomial tells the two trefoils apart. -/
theorem bracketPolynomial_trefoilLeft_ne_trefoilRight :
    bracketPolynomial Example.trefoilLeft ≠ bracketPolynomial Example.trefoilRight :=
  kauffmanBracket_trefoilLeft_ne_trefoilRight

end BracketPolynomialSanity

end LinkPoly
