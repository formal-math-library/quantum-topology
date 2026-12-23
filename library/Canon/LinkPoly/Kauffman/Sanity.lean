/-
Tests of the Kauffman polynomial, of its Dubrovnik form and of the Q polynomial.
-/
import Canon.LinkPoly.Kauffman
import Canon.LinkPoly.Jones
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Lemmas.LinkPoly.NormalisedBracket
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.DubrovnikUnique
import Canon.Lemmas.LinkPoly.DubrovnikTwist
import Canon.Lemmas.Diagram.CircleCard

/-!
# Tests of the Kauffman polynomial

* Values that the rules force on the standard diagrams, in every commutative ring: the curls,
  the unlink of two components, the Hopf link and the left-handed trefoil, for Kauffman's
  invariant of regular isotopy, for its Dubrovnik form and for the Q polynomial; the polynomials
  of the oriented left-handed trefoil are those of the tables of the sources.
* A model: the Kauffman bracket divided by the value of a circle satisfies the rules of Kauffman's
  invariant at `a = -A ^ 3`, `z = A + A⁻¹` and those of the Dubrovnik form at `a = -A ^ 3`,
  `z = A - A⁻¹`, and the Jones polynomial is the corresponding polynomial of oriented diagrams.
* Things that fail the rules: the bracket itself, the model with `a` inverted, a constant.
* General properties: the polynomials of oriented diagrams do not change under oriented
  Reidemeister moves, the rules are carried along ring homomorphisms, the Q polynomial is
  Kauffman's invariant at `a = 1`, and a function satisfying both Kauffman's rules and the
  Dubrovnik rules forces `2 z = 2 a⁻¹`.
* Further values of the polynomials of oriented diagrams: on two circles, and on the Hopf link
  with both of its orientations, where the writhe enters; a constant fails the rules; the
  Kauffman polynomial at `a = 1` is the Q polynomial; on the trefoil the Dubrovnik form is the
  Kauffman polynomial at `(-i a, i z)`, and on the Hopf link it is minus that polynomial.
* The right-handed trefoil and the figure-eight knot: on the right-handed trefoil the values are
  those of the left-handed one with `a` inverted (and `z` negated for the Dubrovnik form); the
  Kauffman polynomial of the figure-eight knot is the entry of the knot `4₁` in the table of the
  source, its Q polynomial is `2 z ^ 3 + 4 z ^ 2 - 2 z - 3`, and its Dubrovnik form is again the
  Kauffman polynomial at `(-i a, i z)`.
* Existence and uniqueness: functions with Kauffman's rules exist exactly when
  `a + a⁻¹ = z (δ + 1)` for some `δ`, and those with the Dubrovnik rules exactly when `a - a⁻¹`
  is a multiple of `z`; when `z` is invertible the rules determine the function on every diagram
  other than the empty one, and so do those of the polynomials of oriented diagrams, in
  particular over the Laurent polynomials in `a` and `z`, and so do those of the Q polynomial;
  on every diagram of one component the Dubrovnik form is the Kauffman polynomial at
  `(-i a, i z)`.

The rules name the planarity of the codes they concern, which every code has: the last section
shows that each of the five conditions is equivalent to its rules stated for all codes.  The
proofs read the rules through `LinkPoly.isKauffmanLambda_iff`, `LinkPoly.isKauffmanF_iff`,
`LinkPoly.isDubrovnik_iff`, `LinkPoly.isDubrovnikF_iff` and `LinkPoly.isQPolynomial_iff`, which
state them in that form.
-/

namespace LinkPoly

namespace KauffmanSanity

open Diagram Diagram.Example

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-! ### Values of Kauffman's invariant of regular isotopy -/

/-- Kauffman's invariant of the round circle is `1`. -/
theorem lambda_unknot {Λ : PD → R} (h : IsKauffmanLambda a z Λ) : Λ unknot = 1 :=
  h.2.1 unknot rfl rfl

/-- The relation applied at one crossing of the diagram of the unknot with one positive crossing,
of the Hopf link and of the left-handed trefoil, together with the values on the two diagrams of
the unknot with one crossing. -/
theorem lambda_skein {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ kink = a ∧ Λ kinkNeg = ((a⁻¹ : Rˣ) : R) ∧
      z * Λ (unlink 2) = (a : R) + ((a⁻¹ : Rˣ) : R) - z ∧
      Λ hopf + Λ (unlink 2) = z * ((a : R) + ((a⁻¹ : Rˣ) : R)) ∧
      Λ trefoilLeft + ((a⁻¹ : Rˣ) : R) = z * ((a : R) * (a : R) + Λ hopf) := by
  have h := isKauffmanLambda_iff.1 h
  have key : Λ kink = a ∧ Λ kinkNeg = ((a⁻¹ : Rˣ) : R) ∧
      z * Λ (unlink 2) = (a : R) + 1 * ((a⁻¹ : Rˣ) : R) - 1 * z ∧
      Λ hopf + 1 * Λ (unlink 2) = z * ((a : R) + 1 * ((a⁻¹ : Rˣ) : R)) ∧
      Λ trefoilLeft + 1 * ((a⁻¹ : Rˣ) : R) = z * ((a : R) * (a : R) + 1 * Λ hopf) :=
    KauffmanWitness.skein_values Λ a ((a⁻¹ : Rˣ) : R) z 1 (fun D D' _ _ => h.1 D D') h.2.1
      (fun D D' _ _ => h.2.2.1 D D') (fun D D' _ _ => h.2.2.2.1 D D')
      fun Dp Dm D0 Di _ _ _ _ hq => by
        rw [one_mul, one_mul]
        exact h.2.2.2.2 Dp Dm D0 Di hq
  simpa only [one_mul] using key

/-- Kauffman's invariant of the diagram of the unknot with one positive crossing is `a`. -/
theorem lambda_kink {Λ : PD → R} (h : IsKauffmanLambda a z Λ) : Λ kink = a :=
  (lambda_skein h).1

/-- Kauffman's invariant of the diagram of the unknot with one negative crossing is `a⁻¹`. -/
theorem lambda_kinkNeg {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ kinkNeg = ((a⁻¹ : Rˣ) : R) :=
  (lambda_skein h).2.1

/-- Kauffman's invariant of two disjoint circles is `(a + a⁻¹) / z - 1`; the equation is
multiplied through by `z`. -/
theorem lambda_unlink_two {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    z * Λ (unlink 2) = (a : R) + ((a⁻¹ : Rˣ) : R) - z :=
  (lambda_skein h).2.2.1

/-- Kauffman's invariant of the Hopf link: `Λ(Hopf) + Λ(two circles) = z (a + a⁻¹)`. -/
theorem lambda_hopf {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ hopf + Λ (unlink 2) = z * ((a : R) + ((a⁻¹ : Rˣ) : R)) :=
  (lambda_skein h).2.2.2.1

/-- Kauffman's invariant of the standard diagram of the left-handed trefoil is
`(a + a⁻¹) z ^ 2 + (1 + a ^ 2) z - a - 2 a⁻¹`. -/
theorem lambda_trefoilLeft {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ trefoilLeft = ((a : R) + ((a⁻¹ : Rˣ) : R)) * z ^ 2 + (1 + (a : R) ^ 2) * z - (a : R) -
      2 * ((a⁻¹ : Rˣ) : R) := by
  linear_combination (lambda_skein h).2.2.2.2 + z * lambda_hopf h - lambda_unlink_two h

/-! ### Values of the Kauffman polynomial of oriented diagrams -/

/-- The Kauffman polynomial of the round circle is `1`. -/
theorem kauffmanF_unknot {F : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F)
    (o : unknot.Orientation) : F ⟨unknot, o⟩ = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  have hw : unknot.writhe o = 0 := rfl
  rw [hF unknot o, lambda_unknot hΛ, hw]
  simp

/-- The Kauffman polynomial of the diagram of the unknot with one positive crossing is `1`,
whichever way the diagram is oriented. -/
theorem kauffmanF_kink {F : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F)
    (o : kink.Orientation) : F ⟨kink, o⟩ = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  rw [hF kink o, lambda_kink hΛ, KauffmanBracketSanity.writhe_kink o,
    ← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]

/-- A function of unoriented diagrams that is unchanged by the second and third Reidemeister
moves and is multiplied by `a` and by `a⁻¹` by the two kinds of curls gives, after multiplication
by `a ^ (-w)` with `w` the writhe, a function of oriented diagrams that is unchanged by the
oriented Reidemeister moves. -/
theorem zpow_mul_eq_of_isOrientedMove {Λ : PD → R}
    (h1 : ∀ D D' : PD, (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (h2 : ∀ D D' : PD, D.AddsCurl true D' → Λ D' = a * Λ D)
    (h3 : ∀ D D' : PD, D.AddsCurl false D' → Λ D' = ((a⁻¹ : Rˣ) : R) * Λ D)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (hm : PD.IsOrientedMove τ X Y) :
    ((a ^ (-Y.1.writhe Y.2) : Rˣ) : R) * Λ Y.1 = ((a ^ (-X.1.writhe X.2) : Rˣ) : R) * Λ X.1 := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · have hw := PD.IsOrientedMove.writhe_curl hm
    have hc := PD.IsOrientedMove.addsCurl hm
    generalize (ccw != firstOver) = b at hw hc
    cases b
    · rw [h3 _ _ hc, hw, ← mul_assoc, ← Units.val_mul]
      congr 2
      simp only [Bool.false_eq_true, if_false]
      rw [neg_add, neg_neg, zpow_add, zpow_one, mul_inv_cancel_right]
    · rw [h2 _ _ hc, hw, ← mul_assoc, ← Units.val_mul]
      congr 2
      simp only [if_true]
      rw [neg_add, zpow_add, zpow_neg_one, inv_mul_cancel_right]
  · rw [PD.IsOrientedMove.writhe_bigon hm,
      ← h1 _ _ (Or.inr (Or.inl ⟨Or.inl (PD.IsOrientedMove.addsBigon hm), hm.2⟩))]
  · rw [PD.writhe_eq_of_isOrientedMove_triangle hm,
      ← h1 _ _ (Or.inr (Or.inr (Or.inl (PD.IsOrientedMove.flipsTriangle hm))))]

/-- The Kauffman polynomial of oriented diagrams does not change under an oriented Reidemeister
move of any of the three kinds: the factor `a ^ (-w)` cancels the effect of a curl. -/
theorem kauffmanF_eq_of_isOrientedMove {F : (Σ D : PD, D.Orientation) → R}
    (h : IsKauffmanF a z F) {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (hm : PD.IsOrientedMove τ X Y) : F Y = F X := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  rw [show F Y = _ from hF Y.1 Y.2, show F X = _ from hF X.1 X.2]
  have hΛ := isKauffmanLambda_iff.1 hΛ
  exact zpow_mul_eq_of_isOrientedMove hΛ.1 hΛ.2.2.1 hΛ.2.2.2.1 hm

/-! ### A model: the Kauffman bracket -/

/-- The Kauffman bracket at a unit `A` of a commutative ring, divided by the value
`-A ^ 2 - A⁻¹ ^ 2` of a circle: the sum over all states of a diagram of
`A ^ i * A⁻¹ ^ j * (-A ^ 2 - A⁻¹ ^ 2) ^ (k - 1)` for a state with `i` crossings smoothed one way,
`j` crossings smoothed the other way, and `k` circles. -/
def bracketModel (A : Rˣ) (D : PD) : R :=
  ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (D.numCircles s - 1)

/-- The Kauffman bracket divided by the value of a circle satisfies the rules of Kauffman's
invariant of regular isotopy with `a = -A ^ 3` and `z = A + A⁻¹`. -/
theorem isKauffmanLambda_bracketModel (A : Rˣ) :
    IsKauffmanLambda (-A ^ 3) ((A : R) + ((A⁻¹ : Rˣ) : R)) (bracketModel A) := by
  refine isKauffmanLambda_iff.2 ⟨fun D D' h => ?_, fun D h0 h1 => ?_, fun D D' h => ?_,
    fun D D' h => ?_, fun Dp Dm D0 Di h => normBracket_add_of_isKauffmanQuadruple A h⟩
  · exact normBracket_eq_of_moves A h
  · exact (normBracket_of_numCrossings_eq_zero A D h0).trans (by rw [h1, pow_zero])
  · exact (normBracket_of_addsCurl_true A h).trans
      (by rw [Units.val_neg, Units.val_pow_eq_pow_val]; rfl)
  · exact (normBracket_of_addsCurl_false A h).trans (by rw [val_inv_neg_pow_three]; rfl)

/-- The Jones polynomial is a Kauffman polynomial: at `t ^ (1 / 2) = A⁻¹ ^ 2` the Jones state sum
of oriented diagrams satisfies the rules of the Kauffman polynomial with `a = -A ^ 3` and
`z = A + A⁻¹`. -/
theorem isKauffmanF_jonesAt (A : Rˣ) :
    IsKauffmanF (-A ^ 3) ((A : R) + ((A⁻¹ : Rˣ) : R))
      (fun X : Σ D : PD, D.Orientation => jonesAt (A⁻¹ ^ 2) X.1 X.2) :=
  ⟨bracketModel A, isKauffmanLambda_bracketModel A,
    fun D o _ => jonesAt_eq_zpow_mul_normBracket A D o⟩

/-! ### Functions that fail the rules -/

/-- The Kauffman bracket itself takes the value `-A ^ 2 - A⁻¹ ^ 2` on a circle: unless this is
`1`, it satisfies the rules of Kauffman's invariant for no `a` and `z`. -/
theorem not_isKauffmanLambda_bracketAt (A : Rˣ)
    (hA : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 ≠ 1) : ¬ IsKauffmanLambda a z (bracketAt A) := by
  intro h
  apply hA
  have h1 := delta_mul_normBracket A unknot (Or.inr Nat.one_pos)
  have h0 : unknot.loops - 1 = 0 := rfl
  rw [normBracket_of_numCrossings_eq_zero A unknot rfl, lambda_unknot h, h0, pow_zero,
    mul_one] at h1
  exact h1

/-- The model has the handedness of the rules: with `a = (-A ^ 3)⁻¹` in place of `-A ^ 3` it
fails them, unless `A ^ 6 = 1`. -/
theorem not_isKauffmanLambda_bracketModel_inv (A : Rˣ) (hA : (A : R) ^ 6 ≠ 1) :
    ¬ IsKauffmanLambda (-A ^ 3)⁻¹ z (bracketModel A) := by
  intro h
  apply hA
  have h1 : bracketModel A kink = (-(A : R) ^ 3) := by
    rw [lambda_kink (isKauffmanLambda_bracketModel A)]
    simp
  have h2 := lambda_kink h
  rw [h1, val_inv_neg_pow_three] at h2
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  linear_combination (-(A : R) ^ 3) * h2 +
    ((A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 + (A : R) * ((A⁻¹ : Rˣ) : R) + 1) * hab

/-- A constant function fails the rules when `a ≠ 1`. -/
theorem not_isKauffmanLambda_const (ha : (a : R) ≠ 1) :
    ¬ IsKauffmanLambda a z (fun _ : PD => (1 : R)) :=
  fun h => ha (lambda_kink h).symm

/-! ### The Q polynomial -/

/-- The Q polynomial is Kauffman's invariant of regular isotopy at `a = 1`: a function satisfies
the rules of the Q polynomial exactly when it satisfies Kauffman's rules with `a = 1`. -/
theorem isQPolynomial_iff_isKauffmanLambda_one {Q : PD → R} :
    IsQPolynomial z Q ↔ IsKauffmanLambda 1 z Q := by
  rw [isQPolynomial_iff, isKauffmanLambda_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun D D' h => h1 D D' (h.imp_right fun h' => Or.inr h'), h2,
      fun D D' h => ?_, fun D D' h => ?_, h3⟩
    · rw [Units.val_one, one_mul]
      exact (h1 D D' (Or.inr (Or.inl (Or.inl ⟨true, h⟩)))).symm
    · rw [inv_one, Units.val_one, one_mul]
      exact (h1 D D' (Or.inr (Or.inl (Or.inl ⟨false, h⟩)))).symm
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have key : ∀ (b : Bool) (D D' : PD), PD.AddsCurl b D D' → Q D = Q D' := by
      intro b D D' h
      cases b
      · have := h4 D D' h
        rw [inv_one, Units.val_one, one_mul] at this
        exact this.symm
      · have := h3 D D' h
        rw [Units.val_one, one_mul] at this
        exact this.symm
    refine ⟨fun D D' h => ?_, h2, h5⟩
    rcases h with h | (⟨b, h⟩ | ⟨b, h⟩) | h
    · exact h1 D D' (Or.inl h)
    · exact key b D D' h
    · exact (key b D' D h).symm
    · exact h1 D D' (Or.inr h)

/-- The Q polynomial of the diagram of the unknot with one crossing is `1`. -/
theorem qPolynomial_kink {Q : PD → R} (h : IsQPolynomial z Q) : Q kink = 1 := by
  have := lambda_kink (isQPolynomial_iff_isKauffmanLambda_one.1 h)
  rwa [Units.val_one] at this

/-- The Q polynomial of two disjoint circles is `2 / z - 1`; the equation is multiplied through
by `z`. -/
theorem qPolynomial_unlink_two {Q : PD → R} (h : IsQPolynomial z Q) :
    z * Q (unlink 2) = 2 - z := by
  have := lambda_unlink_two (isQPolynomial_iff_isKauffmanLambda_one.1 h)
  rw [inv_one, Units.val_one] at this
  linear_combination this

/-- The Q polynomial of the Hopf link: `Q(Hopf) + Q(two circles) = 2 z`. -/
theorem qPolynomial_hopf {Q : PD → R} (h : IsQPolynomial z Q) :
    Q hopf + Q (unlink 2) = 2 * z := by
  have := lambda_hopf (isQPolynomial_iff_isKauffmanLambda_one.1 h)
  rw [inv_one, Units.val_one] at this
  linear_combination this

/-- The Q polynomial of the trefoil is `2 z ^ 2 + 2 z - 3`. -/
theorem qPolynomial_trefoilLeft {Q : PD → R} (h : IsQPolynomial z Q) :
    Q trefoilLeft = 2 * z ^ 2 + 2 * z - 3 := by
  have := lambda_trefoilLeft (isQPolynomial_iff_isKauffmanLambda_one.1 h)
  rw [inv_one, Units.val_one] at this
  linear_combination this

/-- At a unit `A` with `A ^ 3 = -1` the Kauffman bracket divided by the value of a circle
satisfies the rules of the Q polynomial with `z = A + A⁻¹`. -/
theorem isQPolynomial_bracketModel (A : Rˣ) (hA : (A : R) ^ 3 = -1) :
    IsQPolynomial ((A : R) + ((A⁻¹ : Rˣ) : R)) (bracketModel A) := by
  have hu : (-A ^ 3 : Rˣ) = 1 := by
    ext
    simp [hA]
  have := isKauffmanLambda_bracketModel A
  rw [hu] at this
  exact isQPolynomial_iff_isKauffmanLambda_one.2 this

/-- Unless `A ^ 3 = -1`, the Kauffman bracket divided by the value of a circle changes under the
first Reidemeister move, and satisfies the rules of the Q polynomial for no `z`. -/
theorem not_isQPolynomial_bracketModel (A : Rˣ) (hA : (A : R) ^ 3 ≠ -1) :
    ¬ IsQPolynomial z (bracketModel A) := by
  intro h
  apply hA
  have h1 : bracketModel A kink = (-(A : R) ^ 3) := by
    rw [lambda_kink (isKauffmanLambda_bracketModel A)]
    simp
  have h2 := qPolynomial_kink h
  rw [h1] at h2
  linear_combination -h2

/-! ### The Dubrovnik form -/

/-- The relation of the Dubrovnik polynomial applied at one crossing of the diagram of the unknot
with one positive crossing, of the Hopf link and of the left-handed trefoil, together with the
values on the two diagrams of the unknot with one crossing. -/
theorem dubrovnik_skein {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    Λ kink = a ∧ Λ kinkNeg = ((a⁻¹ : Rˣ) : R) ∧
      z * Λ (unlink 2) = (a : R) - ((a⁻¹ : Rˣ) : R) + z ∧
      Λ hopf - Λ (unlink 2) = z * ((a : R) - ((a⁻¹ : Rˣ) : R)) ∧
      Λ trefoilLeft - ((a⁻¹ : Rˣ) : R) = z * ((a : R) * (a : R) - Λ hopf) := by
  have h := isDubrovnik_iff.1 h
  have key : Λ kink = a ∧ Λ kinkNeg = ((a⁻¹ : Rˣ) : R) ∧
      z * Λ (unlink 2) = (a : R) + -1 * ((a⁻¹ : Rˣ) : R) - -1 * z ∧
      Λ hopf + -1 * Λ (unlink 2) = z * ((a : R) + -1 * ((a⁻¹ : Rˣ) : R)) ∧
      Λ trefoilLeft + -1 * ((a⁻¹ : Rˣ) : R) = z * ((a : R) * (a : R) + -1 * Λ hopf) :=
    KauffmanWitness.skein_values Λ a ((a⁻¹ : Rˣ) : R) z (-1) (fun D D' _ _ => h.1 D D') h.2.1
      (fun D D' _ _ => h.2.2.2.1 D D') (fun D D' _ _ => h.2.2.2.2.1 D D')
      fun Dp Dm D0 Di _ _ _ _ hq => by
        linear_combination h.2.2.2.2.2 Dp Dm D0 Di hq
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  refine ⟨k1, k2, ?_, ?_, ?_⟩
  · linear_combination k3
  · linear_combination k4
  · linear_combination k5

/-- The Dubrovnik polynomial of the diagram of the unknot with one positive crossing is `a`. -/
theorem dubrovnik_kink {Λ : PD → R} (h : IsDubrovnik a z Λ) : Λ kink = a :=
  (dubrovnik_skein h).1

/-- The Dubrovnik polynomial of the diagram of the unknot with one negative crossing is
`a⁻¹`. -/
theorem dubrovnik_kinkNeg {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    Λ kinkNeg = ((a⁻¹ : Rˣ) : R) :=
  (dubrovnik_skein h).2.1

/-- The Dubrovnik polynomial of `k + 1` disjoint circles is `((a - a⁻¹) / z + 1) ^ k`; the
equation is multiplied through by `z ^ k`. -/
theorem dubrovnik_unlink {Λ : PD → R} (h : IsDubrovnik a z Λ) (k : ℕ) :
    z ^ k * Λ (unlink (k + 1)) = ((a : R) - ((a⁻¹ : Rˣ) : R) + z) ^ k := by
  have h := isDubrovnik_iff.1 h
  induction k with
  | zero => simpa using h.2.1 (unlink 1) rfl rfl
  | succ k ih =>
    have h1 := h.2.2.1 (unlink (k + 1)) (by change 0 + (k + 1) ≠ 0; omega)
    change z * Λ (unlink (k + 1 + 1)) = _ at h1
    linear_combination z ^ k * h1 + ((a : R) - ((a⁻¹ : Rˣ) : R) + z) * ih

/-- The rule for an added circle agrees with the relation at the crossing of a curl: both give
the Dubrovnik polynomial `(a - a⁻¹) / z + 1` of two disjoint circles. -/
theorem dubrovnik_unlink_two {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    z * Λ (unlink 2) = (a : R) - ((a⁻¹ : Rˣ) : R) + z :=
  (dubrovnik_skein h).2.2.1

/-- The Dubrovnik polynomial of the Hopf link: `Λ(Hopf) - Λ(two circles) = z (a - a⁻¹)`. -/
theorem dubrovnik_hopf {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    Λ hopf - Λ (unlink 2) = z * ((a : R) - ((a⁻¹ : Rˣ) : R)) :=
  (dubrovnik_skein h).2.2.2.1

/-- The Dubrovnik polynomial of the standard diagram of the left-handed trefoil is
`2 a⁻¹ - a + a ^ 2 z - z + a⁻¹ z ^ 2 - a z ^ 2`. -/
theorem dubrovnik_trefoilLeft {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    Λ trefoilLeft = 2 * ((a⁻¹ : Rˣ) : R) - (a : R) + (a : R) ^ 2 * z - z +
      ((a⁻¹ : Rˣ) : R) * z ^ 2 - (a : R) * z ^ 2 := by
  linear_combination (dubrovnik_skein h).2.2.2.2 - z * dubrovnik_hopf h - dubrovnik_unlink_two h

/-- The Dubrovnik polynomial of the oriented left-handed trefoil, whichever way its standard
diagram is oriented: `2 a ^ 2 - a ^ 4 + a ^ 5 z - a ^ 3 z + a ^ 2 z ^ 2 - a ^ 4 z ^ 2`. -/
theorem dubrovnikF_trefoilLeft {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F)
    (o : trefoilLeft.Orientation) :
    F ⟨trefoilLeft, o⟩ = 2 * (a : R) ^ 2 - (a : R) ^ 4 + (a : R) ^ 5 * z - (a : R) ^ 3 * z +
      (a : R) ^ 2 * z ^ 2 - (a : R) ^ 4 * z ^ 2 := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have h3 : ((a ^ (-(-3 : ℤ)) : Rˣ) : R) = (a : R) ^ 3 := by
    rw [neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val]
  rw [hF trefoilLeft o, dubrovnik_trefoilLeft hΛ,
    KauffmanBracketSanity.writhe_trefoilLeft o, h3]
  linear_combination ((a : R) ^ 2 * z ^ 2 + 2 * (a : R) ^ 2) * hab

/-- The Kauffman bracket divided by the value of a circle satisfies the rules of the Dubrovnik
polynomial with `a = -A ^ 3` and `z = A - A⁻¹`. -/
theorem isDubrovnik_bracketModel (A : Rˣ) :
    IsDubrovnik (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R)) (bracketModel A) := by
  refine isDubrovnik_iff.2 ⟨fun D D' h => ?_, fun D h0 h1 => ?_, fun D hD => ?_,
    fun D D' h => ?_, fun D D' h => ?_,
    fun Dp Dm D0 Di h => normBracket_sub_of_isKauffmanQuadruple A h⟩
  · exact normBracket_eq_of_moves A h
  · exact (normBracket_of_numCrossings_eq_zero A D h0).trans (by rw [h1, pow_zero])
  · have h1 : bracketModel A D.addLoop =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * bracketModel A D :=
      normBracket_loops_succ A D (by omega)
    have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
    rw [h1, val_inv_neg_pow_three, Units.val_neg, Units.val_pow_eq_pow_val]
    linear_combination ((A : R) - ((A⁻¹ : Rˣ) : R)) * bracketModel A D * hab
  · exact (normBracket_of_addsCurl_true A h).trans
      (by rw [Units.val_neg, Units.val_pow_eq_pow_val]; rfl)
  · exact (normBracket_of_addsCurl_false A h).trans (by rw [val_inv_neg_pow_three]; rfl)

/-- The Jones polynomial is also a Dubrovnik polynomial: at `t ^ (1 / 2) = A⁻¹ ^ 2` the Jones
state sum of oriented diagrams satisfies the rules of the Dubrovnik polynomial of oriented
diagrams with `a = -A ^ 3` and `z = A - A⁻¹`. -/
theorem isDubrovnikF_jonesAt (A : Rˣ) :
    IsDubrovnikF (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R))
      (fun X : Σ D : PD, D.Orientation => jonesAt (A⁻¹ ^ 2) X.1 X.2) :=
  ⟨bracketModel A, isDubrovnik_bracketModel A,
    fun D o _ => jonesAt_eq_zpow_mul_normBracket A D o⟩

/-- Kauffman's rules and the Dubrovnik rules are different: a function that satisfies both with
the same `a` and `z` forces `2 z = 2 a⁻¹`. -/
theorem two_mul_eq_of_isKauffmanLambda_of_isDubrovnik {Λ : PD → R}
    (h : IsKauffmanLambda a z Λ) (h' : IsDubrovnik a z Λ) : 2 * z = 2 * ((a⁻¹ : Rˣ) : R) := by
  linear_combination lambda_unlink_two h - dubrovnik_unlink_two h'

/-- The Dubrovnik polynomial of oriented diagrams does not change under an oriented Reidemeister
move of any of the three kinds. -/
theorem dubrovnikF_eq_of_isOrientedMove {F : (Σ D : PD, D.Orientation) → R}
    (h : IsDubrovnikF a z F) {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (hm : PD.IsOrientedMove τ X Y) : F Y = F X := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  rw [show F Y = _ from hF Y.1 Y.2, show F X = _ from hF X.1 X.2]
  have hΛ := isDubrovnik_iff.1 hΛ
  exact zpow_mul_eq_of_isOrientedMove hΛ.1 hΛ.2.2.2.1 hΛ.2.2.2.2.1 hm

/-! ### Change of the ring of values -/

variable {S : Type*} [CommRing S]

/-- Kauffman's rules are carried along ring homomorphisms: the values of the polynomial in the
ring of Laurent polynomials in `a` and `z` give the values at every pair of a unit and an element
of every commutative ring. -/
theorem isKauffmanLambda_map (f : R →+* S) {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    IsKauffmanLambda (Units.map (f : R →* S) a) (f z) (fun D => f (Λ D)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isKauffmanLambda_iff.1 h
  refine isKauffmanLambda_iff.2 ⟨fun D D' hm => congrArg f (h1 D D' hm), fun D h0 hl => ?_,
    fun D D' hm => ?_, fun D D' hm => ?_, fun Dp Dm D0 Di hq => ?_⟩
  · rw [h2 D h0 hl, map_one]
  · rw [h3 D D' hm, map_mul]
    rfl
  · rw [h4 D D' hm, map_mul, ← map_inv]
    rfl
  · rw [← map_add, h5 Dp Dm D0 Di hq, map_mul, map_add]

/-- The rules of the Kauffman polynomial of oriented diagrams are carried along ring
homomorphisms. -/
theorem isKauffmanF_map (f : R →+* S) {F : (Σ D : PD, D.Orientation) → R}
    (h : IsKauffmanF a z F) :
    IsKauffmanF (Units.map (f : R →* S) a) (f z) (fun X => f (F X)) := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  refine ⟨fun D => f (Λ D), isKauffmanLambda_map f hΛ, fun D o _ => ?_⟩
  beta_reduce
  rw [hF D o, map_mul, ← map_zpow]
  rfl

/-- The Dubrovnik rules are carried along ring homomorphisms. -/
theorem isDubrovnik_map (f : R →+* S) {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    IsDubrovnik (Units.map (f : R →* S) a) (f z) (fun D => f (Λ D)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isDubrovnik_iff.1 h
  refine isDubrovnik_iff.2 ⟨fun D D' hm => congrArg f (h1 D D' hm), fun D h0 hl => ?_,
    fun D hne => ?_, fun D D' hm => ?_, fun D D' hm => ?_,
    fun Dp Dm D0 Di hq => ?_⟩
  · rw [h2 D h0 hl, map_one]
  · rw [← map_mul, h3 D hne, map_mul, map_add, map_sub, ← map_inv]
    rfl
  · rw [h4 D D' hm, map_mul]
    rfl
  · rw [h5 D D' hm, map_mul, ← map_inv]
    rfl
  · rw [← map_sub, h6 Dp Dm D0 Di hq, map_mul, map_sub]

/-- The rules of the Dubrovnik polynomial of oriented diagrams are carried along ring
homomorphisms. -/
theorem isDubrovnikF_map (f : R →+* S) {F : (Σ D : PD, D.Orientation) → R}
    (h : IsDubrovnikF a z F) :
    IsDubrovnikF (Units.map (f : R →* S) a) (f z) (fun X => f (F X)) := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  refine ⟨fun D => f (Λ D), isDubrovnik_map f hΛ, fun D o _ => ?_⟩
  beta_reduce
  rw [hF D o, map_mul, ← map_zpow]
  rfl

/-- The rules of the Q polynomial are carried along ring homomorphisms. -/
theorem isQPolynomial_map (f : R →+* S) {Q : PD → R} (h : IsQPolynomial z Q) :
    IsQPolynomial (f z) (fun D => f (Q D)) := by
  obtain ⟨h1, h2, h3⟩ := isQPolynomial_iff.1 h
  refine isQPolynomial_iff.2 ⟨fun D D' hm => congrArg f (h1 D D' hm), fun D h0 hl => ?_,
    fun Dp Dm D0 Di hq => ?_⟩
  · rw [h2 D h0 hl, map_one]
  · rw [← map_add, h3 Dp Dm D0 Di hq, map_mul, map_add]

/-! ### Further values of the polynomials of oriented diagrams -/

/-- The Kauffman polynomial of two disjoint circles, however they are oriented, is
`(a + a⁻¹) / z - 1`; the equation is multiplied through by `z`. -/
theorem kauffmanF_unlink_two {F : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F)
    (o : (unlink 2).Orientation) :
    z * F ⟨unlink 2, o⟩ = (a : R) + ((a⁻¹ : Rˣ) : R) - z := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  have hw : (unlink 2).writhe o = 0 := rfl
  rw [hF (unlink 2) o, hw, neg_zero, zpow_zero,
    Units.val_one, one_mul]
  exact lambda_unlink_two hΛ

/-- The Kauffman polynomial of the Hopf link depends on the orientation through the writhe: it is
`a⁻¹ ^ 2 * ((a + a⁻¹) (z - z⁻¹) + 1)` when both crossings are positive and
`a ^ 2 * ((a + a⁻¹) (z - z⁻¹) + 1)` when one component is reversed; the equations are multiplied
through by `z`. -/
theorem kauffmanF_hopf {F : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F) :
    z * F ⟨hopf, hopfOrientation⟩ = ((a⁻¹ : Rˣ) : R) ^ 2 *
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * (z ^ 2 - 1) + z) ∧
      z * F ⟨hopf, hopfOrientationNeg⟩ = (a : R) ^ 2 *
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * (z ^ 2 - 1) + z) := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  have hw : hopf.writhe hopfOrientation = 2 := by decide
  have hw' : hopf.writhe hopfOrientationNeg = -2 := by decide
  have h2 : ((a ^ (-(2 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have h2' : ((a ^ (-(-2 : ℤ)) : Rˣ) : R) = (a : R) ^ 2 := by
    rw [neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val]
  have key : z * Λ hopf = ((a : R) + ((a⁻¹ : Rˣ) : R)) * (z ^ 2 - 1) + z := by
    linear_combination z * lambda_hopf hΛ - lambda_unlink_two hΛ
  constructor
  · rw [hF hopf hopfOrientation, hw, h2]
    linear_combination ((a⁻¹ : Rˣ) : R) ^ 2 * key
  · rw [hF hopf hopfOrientationNeg, hw', h2']
    linear_combination (a : R) ^ 2 * key

/-- The Kauffman polynomial at `a = 1` is the Q polynomial: a function of oriented diagrams
satisfies the rules of the Kauffman polynomial with `a = 1` exactly when on the link diagrams it
is a Q polynomial of the underlying unoriented diagrams. -/
theorem isKauffmanF_one_iff {F : (Σ D : PD, D.Orientation) → R} :
    IsKauffmanF 1 z F ↔
      ∃ Q : PD → R, IsQPolynomial z Q ∧ ∀ (D : PD) (o : D.Orientation), F ⟨D, o⟩ = Q D := by
  rw [isKauffmanF_iff]
  constructor
  · rintro ⟨Λ, hΛ, hF⟩
    refine ⟨Λ, isQPolynomial_iff_isKauffmanLambda_one.2 hΛ, fun D o => ?_⟩
    rw [hF D o, one_zpow, Units.val_one, one_mul]
  · rintro ⟨Q, hQ, hF⟩
    refine ⟨Q, isQPolynomial_iff_isKauffmanLambda_one.1 hQ, fun D o => ?_⟩
    rw [hF D o, one_zpow, Units.val_one, one_mul]

/-- A constant fails the rules of the Kauffman polynomial of oriented diagrams, unless
`2 z = a + a⁻¹`: two disjoint circles do not have the polynomial `1` of one circle. -/
theorem not_isKauffmanF_const (haz : 2 * z ≠ (a : R) + ((a⁻¹ : Rˣ) : R)) :
    ¬ IsKauffmanF a z (fun _ : Σ D : PD, D.Orientation => (1 : R)) := by
  intro h
  apply haz
  have := kauffmanF_unlink_two h ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  linear_combination this

/-- The Dubrovnik polynomial of the round circle is `1`. -/
theorem dubrovnikF_unknot {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F)
    (o : unknot.Orientation) : F ⟨unknot, o⟩ = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  have hw : unknot.writhe o = 0 := rfl
  rw [hF unknot o, hΛ.2.1 unknot rfl rfl, hw]
  simp

/-- The Dubrovnik polynomial of the diagrams of the unknot with one crossing is `1`, whichever
way they are oriented: the power of `a` cancels the factor of the curl. -/
theorem dubrovnikF_kink {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F)
    (o : kink.Orientation) (o' : kinkNeg.Orientation) :
    F ⟨kink, o⟩ = 1 ∧ F ⟨kinkNeg, o'⟩ = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  constructor
  · rw [hF kink o, dubrovnik_kink hΛ,
      KauffmanBracketSanity.writhe_kink o, ← Units.val_mul, zpow_neg_one, inv_mul_cancel,
      Units.val_one]
  · rw [hF kinkNeg o', dubrovnik_kinkNeg hΛ,
      KauffmanBracketSanity.writhe_kinkNeg o', ← Units.val_mul, neg_neg, zpow_one,
      mul_inv_cancel, Units.val_one]

/-- The Dubrovnik polynomial of `k + 1` disjoint circles, however they are oriented, is
`((a - a⁻¹) / z + 1) ^ k`; the equation is multiplied through by `z ^ k`. -/
theorem dubrovnikF_unlink {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) (k : ℕ)
    (o : (unlink (k + 1)).Orientation) :
    z ^ k * F ⟨unlink (k + 1), o⟩ = ((a : R) - ((a⁻¹ : Rˣ) : R) + z) ^ k := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  have hw : (unlink (k + 1)).writhe o = 0 := rfl
  rw [hF (unlink (k + 1)) o, hw, neg_zero, zpow_zero, Units.val_one, one_mul]
  exact dubrovnik_unlink hΛ k

/-- The Dubrovnik polynomial of the Hopf link depends on the orientation through the writhe: it
is `a⁻¹ ^ 2 * ((a - a⁻¹) (z + z⁻¹) + 1)` when both crossings are positive and
`a ^ 2 * ((a - a⁻¹) (z + z⁻¹) + 1)` when one component is reversed; the equations are multiplied
through by `z`. -/
theorem dubrovnikF_hopf {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) :
    z * F ⟨hopf, hopfOrientation⟩ = ((a⁻¹ : Rˣ) : R) ^ 2 *
        (((a : R) - ((a⁻¹ : Rˣ) : R)) * (z ^ 2 + 1) + z) ∧
      z * F ⟨hopf, hopfOrientationNeg⟩ = (a : R) ^ 2 *
        (((a : R) - ((a⁻¹ : Rˣ) : R)) * (z ^ 2 + 1) + z) := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  have hw : hopf.writhe hopfOrientation = 2 := by decide
  have hw' : hopf.writhe hopfOrientationNeg = -2 := by decide
  have h2 : ((a ^ (-(2 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have h2' : ((a ^ (-(-2 : ℤ)) : Rˣ) : R) = (a : R) ^ 2 := by
    rw [neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val]
  have key : z * Λ hopf = ((a : R) - ((a⁻¹ : Rˣ) : R)) * (z ^ 2 + 1) + z := by
    linear_combination z * dubrovnik_hopf hΛ + dubrovnik_unlink_two hΛ
  constructor
  · rw [hF hopf hopfOrientation, hw, h2]
    linear_combination ((a⁻¹ : Rˣ) : R) ^ 2 * key
  · rw [hF hopf hopfOrientationNeg, hw', h2']
    linear_combination (a : R) ^ 2 * key

/-- A constant fails the rules of the Dubrovnik polynomial of oriented diagrams, unless
`a = a⁻¹`: two disjoint circles do not have the polynomial `1` of one circle. -/
theorem not_isDubrovnikF_const (ha : (a : R) ≠ ((a⁻¹ : Rˣ) : R)) :
    ¬ IsDubrovnikF a z (fun _ : Σ D : PD, D.Orientation => (1 : R)) := by
  intro h
  apply ha
  have := dubrovnikF_unlink h 1 ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  linear_combination -this

/-- The two forms of the polynomial of oriented diagrams are different: a function that satisfies
the rules of both with the same `a` and `z` forces `2 z = 2 a⁻¹`. -/
theorem two_mul_eq_of_isKauffmanF_of_isDubrovnikF {F : (Σ D : PD, D.Orientation) → R}
    (h : IsKauffmanF a z F) (h' : IsDubrovnikF a z F) : 2 * z = 2 * ((a⁻¹ : Rˣ) : R) := by
  have o : (unlink 2).Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0,
    fun d => d.1.elim0, fun _ => true⟩
  have h1 := kauffmanF_unlink_two h o
  have h2 := dubrovnikF_unlink h' 1 o
  linear_combination h1 - h2

/-- For a link of two components the two forms differ by a sign at `(-i a, i z)`: on the Hopf
link, a Dubrovnik polynomial with parameters `a`, `z` is minus a Kauffman polynomial with
parameters `-i a`, `i z`; the equation is multiplied through by `z`. -/
theorem dubrovnikF_hopf_eq_neg_kauffmanF {i : Rˣ} (hi : (i : R) ^ 2 = -1)
    {F F' : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F)
    (h' : IsKauffmanF (-(i * a)) ((i : R) * z) F') :
    z * F ⟨hopf, hopfOrientation⟩ = -(z * F' ⟨hopf, hopfOrientation⟩) := by
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hinv : (((-(i * a))⁻¹ : Rˣ) : R) = (i : R) * ((a⁻¹ : Rˣ) : R) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [Units.val_neg, Units.val_mul]
      linear_combination (-((a : R) * ((a⁻¹ : Rˣ) : R))) * hi + hab)
  have hD := (dubrovnikF_hopf h).1
  have hK := (kauffmanF_hopf h').1
  rw [hinv, Units.val_neg, Units.val_mul] at hK
  linear_combination hD - (i : R) * hK + (z * F' ⟨hopf, hopfOrientation⟩ +
    ((a⁻¹ : Rˣ) : R) ^ 2 * (((a : R) - ((a⁻¹ : Rˣ) : R)) *
      (z ^ 2 * (1 - (i : R) ^ 2 + (i : R) ^ 4) + (1 - (i : R) ^ 2)) + z * (1 - (i : R) ^ 2))) * hi

/-! ### The right-handed trefoil and the figure-eight knot -/

/-- The `B`-smoothing of the first crossing of the standard diagram of the right-handed trefoil
is the diagram of the unknot with one negative crossing with a second negative curl added. -/
theorem addsCurl_kinkNeg_trefoilRight_resolve_true :
    PD.AddsCurl false kinkNeg (trefoilRight.resolve (0 : Fin 3) true) := by
  refine ⟨(⟨0, by decide⟩, 2), ?_, ?_, fun _ => ⟨1, by decide⟩, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- The `B`-smoothing of the first crossing of the standard diagram of the figure-eight knot is
the standard diagram of the right-handed trefoil. -/
theorem iso_trefoilRight_figureEight_resolve_true :
    trefoilRight.Iso (figureEight.resolve (0 : Fin 4) true) := by
  refine ⟨?_, Equiv.refl (Fin 3), fun c => if c.1 = 2 then 3 else 1, ?_, ?_⟩ <;> decide

/-- The skein trees of the right-handed trefoil and of the figure-eight knot, for a function `Λ`
on diagrams that is unchanged by relabellings and by the second and third Reidemeister moves, is
multiplied by `a` by a positive curl and by `b` by a negative one, and satisfies
`Λ(D₊) + ε Λ(D₋) = z (Λ(D₀) + ε Λ(D∞))` at every crossing.  Changing the first crossing of
the trefoil gives the diagram of the unknot with one positive crossing with a strand pushed over
another, and its two smoothings are the Hopf link and the diagram of the unknot with one negative
crossing with a second negative curl added; changing the first crossing of the figure-eight knot
gives a diagram of the unknot with two negative curls with a strand pushed over another, and its
two smoothings are the Hopf link with a positive curl added and the right-handed trefoil. -/
theorem skein_figureEight (Λ : PD → R) (a b z ε : R)
    (hinv : ∀ D D' : PD, (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (hpos : ∀ D D' : PD, D.AddsCurl true D' → Λ D' = a * Λ D)
    (hneg : ∀ D D' : PD, D.AddsCurl false D' → Λ D' = b * Λ D)
    (hrel : ∀ Dp Dm D0 Di : PD,
      PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + ε * Λ Dm = z * (Λ D0 + ε * Λ Di)) :
    Λ trefoilRight + ε * Λ kink = z * (Λ hopf + ε * (b * Λ kinkNeg)) ∧
      Λ figureEight + ε * (b * Λ kinkNeg) = z * (a * Λ hopf + ε * Λ trefoilRight) := by
  constructor
  · have hq := hrel trefoilRight (trefoilRight.crossingChange (0 : Fin 3))
      (trefoilRight.resolve (0 : Fin 3) false) (trefoilRight.resolve (0 : Fin 3) true)
      ⟨(0 : Fin 3), rfl, rfl, rfl⟩
    have h1 := hinv kink _
      (Or.inr (Or.inl ⟨Or.inl (PD.IsOrientedMove.addsBigon
        isOrientedMove_kink_trefoilRightChanged), isOrientedMove_kink_trefoilRightChanged.2⟩))
    have h2 := hinv _ hopf (Or.inl isoCarrying_trefoilRightSmoothed.iso)
    have h3 := hneg kinkNeg _ addsCurl_kinkNeg_trefoilRight_resolve_true
    rw [← h1, h2, h3] at hq
    exact hq
  · have hq := hrel figureEight (figureEight.crossingChange (0 : Fin 4))
      (figureEight.resolve (0 : Fin 4) false) (figureEight.resolve (0 : Fin 4) true)
      ⟨(0 : Fin 4), rfl, rfl, rfl⟩
    have h1 := hinv (twoCrossingUnknot.crossingChange (0 : Fin 2)) _
      (Or.inr (Or.inl ⟨Or.inl (PD.IsOrientedMove.addsBigon
        isOrientedMove_twoCrossingUnknotChanged_figureEightChanged),
        isOrientedMove_twoCrossingUnknotChanged_figureEightChanged.2⟩))
    have h2 := hneg kinkNeg _
      (PD.IsOrientedMove.addsCurl isOrientedMove_kinkNeg_twoCrossingUnknotChanged)
    have h3 := hpos hopf _
      (PD.IsOrientedMove.addsCurl isOrientedMove_hopf_figureEightSmoothed)
    have h4 := hinv trefoilRight _ (Or.inl iso_trefoilRight_figureEight_resolve_true)
    rw [← h1, h2, h3, ← h4] at hq
    exact hq

/-- Kauffman's invariant of the standard diagram of the right-handed trefoil is that of the
left-handed one with `a⁻¹` in place of `a`:
`(a + a⁻¹) z ^ 2 + (1 + a⁻¹ ^ 2) z - a⁻¹ - 2 a`. -/
theorem lambda_trefoilRight {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ trefoilRight = ((a : R) + ((a⁻¹ : Rˣ) : R)) * z ^ 2 + (1 + ((a⁻¹ : Rˣ) : R) ^ 2) * z -
      ((a⁻¹ : Rˣ) : R) - 2 * (a : R) := by
  have hr := isKauffmanLambda_iff.1 h
  have key := (skein_figureEight Λ a ((a⁻¹ : Rˣ) : R) z 1 hr.1 hr.2.2.1 hr.2.2.2.1
    fun Dp Dm D0 Di hq => by
      rw [one_mul, one_mul]
      exact hr.2.2.2.2 Dp Dm D0 Di hq).1
  rw [lambda_kink h, lambda_kinkNeg h] at key
  linear_combination key + z * lambda_hopf h - lambda_unlink_two h

/-- The Dubrovnik polynomial of the standard diagram of the right-handed trefoil is that of the
left-handed one with `a⁻¹` in place of `a` and `-z` in place of `z`:
`2 a - a⁻¹ + z - a⁻¹ ^ 2 z + a z ^ 2 - a⁻¹ z ^ 2`. -/
theorem dubrovnik_trefoilRight {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    Λ trefoilRight = 2 * (a : R) - ((a⁻¹ : Rˣ) : R) + z - ((a⁻¹ : Rˣ) : R) ^ 2 * z +
      (a : R) * z ^ 2 - ((a⁻¹ : Rˣ) : R) * z ^ 2 := by
  have hr := isDubrovnik_iff.1 h
  have key := (skein_figureEight Λ a ((a⁻¹ : Rˣ) : R) z (-1) hr.1 hr.2.2.2.1 hr.2.2.2.2.1
    fun Dp Dm D0 Di hq => by
      linear_combination hr.2.2.2.2.2 Dp Dm D0 Di hq).1
  rw [dubrovnik_kink h, dubrovnik_kinkNeg h] at key
  linear_combination key + z * dubrovnik_hopf h + dubrovnik_unlink_two h

/-- The Dubrovnik polynomial of the standard diagram of the figure-eight knot, which has writhe
`0`: `(a⁻¹ ^ 2 - 1 + a ^ 2) + (a⁻¹ - a) z + (a⁻¹ ^ 2 - 2 + a ^ 2) z ^ 2 + (a⁻¹ - a) z ^ 3`. -/
theorem dubrovnik_figureEight {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    Λ figureEight = (((a⁻¹ : Rˣ) : R) ^ 2 - 1 + (a : R) ^ 2) +
      (((a⁻¹ : Rˣ) : R) - (a : R)) * z + (((a⁻¹ : Rˣ) : R) ^ 2 - 2 + (a : R) ^ 2) * z ^ 2 +
      (((a⁻¹ : Rˣ) : R) - (a : R)) * z ^ 3 := by
  have hr := isDubrovnik_iff.1 h
  have key := (skein_figureEight Λ a ((a⁻¹ : Rˣ) : R) z (-1) hr.1 hr.2.2.2.1 hr.2.2.2.2.1
    fun Dp Dm D0 Di hq => by
      linear_combination hr.2.2.2.2.2 Dp Dm D0 Di hq).2
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  rw [dubrovnik_kinkNeg h, dubrovnik_trefoilRight h] at key
  linear_combination key + (a : R) * (z * dubrovnik_hopf h + dubrovnik_unlink_two h) +
    (-z ^ 2 - 1) * hab

set_option maxRecDepth 1000000 in
/-- The Dubrovnik polynomial of the figure-eight knot, whichever way its standard diagram is
oriented: `(a⁻² - 1 + a ^ 2) + (a⁻¹ - a) z + (a⁻² - 2 + a ^ 2) z ^ 2 + (a⁻¹ - a) z ^ 3`. -/
theorem dubrovnikF_figureEight {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F)
    (o : figureEight.Orientation) :
    F ⟨figureEight, o⟩ = (((a⁻¹ : Rˣ) : R) ^ 2 - 1 + (a : R) ^ 2) +
      (((a⁻¹ : Rˣ) : R) - (a : R)) * z + (((a⁻¹ : Rˣ) : R) ^ 2 - 2 + (a : R) ^ 2) * z ^ 2 +
      (((a⁻¹ : Rˣ) : R) - (a : R)) * z ^ 3 := by
  obtain ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  have hw : figureEight.writhe o = 0 :=
    KauffmanBracketSanity.writhe_of_table figureEight (· = 0) (by decide) o
  rw [hF figureEight o, dubrovnik_figureEight hΛ, hw, neg_zero, zpow_zero,
    Units.val_one, one_mul]

/-! ### Existence and uniqueness -/

/-- Existence: a function with the rules of Kauffman's invariant of regular isotopy with the
parameters `a` and `z` exists exactly when `a + a⁻¹ = z (δ + 1)` for some `δ`; such a `δ` is the
value of the function on two disjoint circles. -/
theorem exists_isKauffmanLambda_iff (a : Rˣ) (z : R) :
    (∃ Λ, IsKauffmanLambda a z Λ) ↔ ∃ δ, z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R) := by
  constructor
  · rintro ⟨Λ, h⟩
    exact ⟨Λ (unlink 2), by linear_combination lambda_unlink_two h⟩
  · rintro ⟨δ, hδ⟩
    exact exists_isKauffmanLambda a z δ hδ

/-- No function satisfies Kauffman's rules with `z = 0` unless `a + a⁻¹ = 0`. -/
theorem not_exists_isKauffmanLambda_zero (a : Rˣ) (ha : (a : R) + ((a⁻¹ : Rˣ) : R) ≠ 0) :
    ¬ ∃ Λ, IsKauffmanLambda a (0 : R) Λ := by
  rw [exists_isKauffmanLambda_iff]
  rintro ⟨δ, hδ⟩
  rw [zero_mul] at hδ
  exact ha hδ.symm

/-- Existence and uniqueness of Kauffman's invariant of regular isotopy: when `z` is invertible
there is a function that satisfies the rules, and every function that satisfies them agrees with
it on every diagram other than the empty one. -/
theorem exists_isKauffmanLambda_of_isUnit (a : Rˣ) {z : R} (hz : IsUnit z) :
    ∃ Λ, IsKauffmanLambda a z Λ ∧ ∀ Λ', IsKauffmanLambda a z Λ' → ∀ D : PD,
      0 < D.numCrossings + D.loops → Λ' D = Λ D := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨Λ, h⟩ := (exists_isKauffmanLambda_iff a (u : R)).mpr
    ⟨((u⁻¹ : Rˣ) : R) * ((a : R) + ((a⁻¹ : Rˣ) : R)) - 1, by
      have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
      linear_combination ((a : R) + ((a⁻¹ : Rˣ) : R)) * hu⟩
  exact ⟨Λ, h, fun Λ' h' D hne =>
    h'.eq_of_isPlanar u.isUnit.isRegular.left h D D.isPlanar hne⟩

/-- Existence and uniqueness of the Kauffman polynomial of oriented diagrams: when `z` is
invertible there is a function that satisfies its rules, and every function that satisfies them
agrees with it on every diagram other than the empty one. -/
theorem exists_isKauffmanF_of_isUnit (a : Rˣ) {z : R} (hz : IsUnit z) :
    ∃ F, IsKauffmanF a z F ∧ ∀ F', IsKauffmanF a z F' → ∀ (D : PD) (o : D.Orientation),
      0 < D.numCrossings + D.loops → F' ⟨D, o⟩ = F ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, -⟩ := exists_isKauffmanLambda_of_isUnit a hz
  have hF : IsKauffmanF a z fun X => ((a ^ (-X.1.writhe X.2) : Rˣ) : R) * Λ X.1 :=
    ⟨Λ, hΛ, fun D o _ => rfl⟩
  obtain ⟨u, rfl⟩ := hz
  exact ⟨_, hF, fun F' h' D o hne =>
    h'.eq_of_isPlanar u.isUnit.isRegular.left hF D o D.isPlanar hne⟩

/-- Existence: a function with the rules of the Dubrovnik form with the parameters `a` and `z`
exists exactly when `a - a⁻¹` is a multiple of `z`. -/
theorem exists_isDubrovnik_iff (a : Rˣ) (z : R) :
    (∃ Λ, IsDubrovnik a z Λ) ↔ ∃ δ, z * δ = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  constructor
  · rintro ⟨Λ, h⟩
    exact ⟨Λ (unlink 2) - 1, by linear_combination dubrovnik_unlink_two h⟩
  · rintro ⟨δ, hδ⟩
    exact exists_isDubrovnik a z δ hδ

/-- No function satisfies the Dubrovnik rules with `z = 0` unless `a = a⁻¹`. -/
theorem not_exists_isDubrovnik_zero (a : Rˣ) (ha : (a : R) ≠ ((a⁻¹ : Rˣ) : R)) :
    ¬ ∃ Λ, IsDubrovnik a (0 : R) Λ := by
  rw [exists_isDubrovnik_iff]
  rintro ⟨δ, hδ⟩
  rw [zero_mul] at hδ
  exact ha (sub_eq_zero.mp hδ.symm)

/-- Existence and uniqueness of the Dubrovnik form of Kauffman's invariant of regular isotopy:
when `z` is invertible there is a function that satisfies the rules, and every function that
satisfies them agrees with it on every diagram other than the empty one. -/
theorem exists_isDubrovnik_of_isUnit (a : Rˣ) {z : R} (hz : IsUnit z) :
    ∃ Λ, IsDubrovnik a z Λ ∧ ∀ Λ', IsDubrovnik a z Λ' → ∀ D : PD,
      0 < D.numCrossings + D.loops → Λ' D = Λ D := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨Λ, h⟩ := (exists_isDubrovnik_iff a (u : R)).mpr
    ⟨((u⁻¹ : Rˣ) : R) * ((a : R) - ((a⁻¹ : Rˣ) : R)), by rw [← mul_assoc, u.mul_inv, one_mul]⟩
  exact ⟨Λ, h, fun Λ' h' D hne =>
    h'.eq_of_isPlanar u.isUnit.isRegular.left h D D.isPlanar hne⟩

/-- Existence and uniqueness of the Dubrovnik polynomial of oriented diagrams: when `z` is
invertible there is a function that satisfies its rules, and every function that satisfies them
agrees with it on every diagram other than the empty one. -/
theorem exists_isDubrovnikF_of_isUnit (a : Rˣ) {z : R} (hz : IsUnit z) :
    ∃ F, IsDubrovnikF a z F ∧ ∀ F', IsDubrovnikF a z F' → ∀ (D : PD) (o : D.Orientation),
      0 < D.numCrossings + D.loops → F' ⟨D, o⟩ = F ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, -⟩ := exists_isDubrovnik_of_isUnit a hz
  have hF : IsDubrovnikF a z fun X => ((a ^ (-X.1.writhe X.2) : Rˣ) : R) * Λ X.1 :=
    ⟨Λ, hΛ, fun D o _ => rfl⟩
  obtain ⟨u, rfl⟩ := hz
  exact ⟨_, hF, fun F' h' D o hne =>
    h'.eq_of_isPlanar u.isUnit.isRegular.left hF D o D.isPlanar hne⟩

/-- Existence and uniqueness of the Q polynomial: when `z` is invertible there is a function that
satisfies its rules, and every function that satisfies them agrees with it on every diagram other
than the empty one. -/
theorem exists_isQPolynomial_of_isUnit {z : R} (hz : IsUnit z) :
    ∃ Q, IsQPolynomial z Q ∧ ∀ Q', IsQPolynomial z Q' → ∀ D : PD,
      0 < D.numCrossings + D.loops → Q' D = Q D := by
  obtain ⟨Λ, hΛ, huniq⟩ := exists_isKauffmanLambda_of_isUnit (1 : Rˣ) hz
  exact ⟨Λ, isQPolynomial_iff_isKauffmanLambda_one.2 hΛ, fun Q' h' D hne =>
    huniq Q' (isQPolynomial_iff_isKauffmanLambda_one.1 h') D hne⟩

section Laurent

open LaurentPolynomial

/-- **The Kauffman polynomial and its Dubrovnik form.**  With values in the Laurent polynomials
in `a` and `z` over the integers, `a` the constant `C (T 1)` and `z` the variable `T 1`, there is
a function that satisfies the rules of the Kauffman polynomial and a function that satisfies
those of its Dubrovnik form, and every function that satisfies the rules of one of them agrees
with it on every diagram other than the empty one. -/
theorem exists_isKauffmanF_isDubrovnikF_laurent (a : (ℤ[T;T⁻¹][T;T⁻¹])ˣ)
    (_ : (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1)) :
    (∃ F, IsKauffmanF a (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) F ∧
      ∀ F', IsKauffmanF a (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) F' → ∀ (D : PD) (o : D.Orientation),
        0 < D.numCrossings + D.loops → F' ⟨D, o⟩ = F ⟨D, o⟩) ∧
    ∃ F, IsDubrovnikF a (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) F ∧
      ∀ F', IsDubrovnikF a (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) F' → ∀ (D : PD) (o : D.Orientation),
        0 < D.numCrossings + D.loops → F' ⟨D, o⟩ = F ⟨D, o⟩ :=
  ⟨exists_isKauffmanF_of_isUnit a (isUnit_T 1), exists_isDubrovnikF_of_isUnit a (isUnit_T 1)⟩

/-- **The Q polynomial.**  With values in the Laurent polynomials in `z` over the integers, `z`
the variable `T 1`, there is a function that satisfies the rules of the Q polynomial, and every
function that satisfies them agrees with it on every diagram other than the empty one. -/
theorem exists_isQPolynomial_laurent :
    ∃ Q, IsQPolynomial (T 1 : ℤ[T;T⁻¹]) Q ∧ ∀ Q', IsQPolynomial (T 1 : ℤ[T;T⁻¹]) Q' →
      ∀ D : PD, 0 < D.numCrossings + D.loops → Q' D = Q D :=
  exists_isQPolynomial_of_isUnit (isUnit_T 1)

end Laurent

/-- **On knots the Dubrovnik form is the Kauffman polynomial at `(-i a, i z)`**, where
`i ^ 2 = -1` and `z` is regular: a Dubrovnik polynomial with parameters `a`, `z` and a Kauffman
polynomial with parameters `-i a`, `i z` take the same value on every diagram with one
component, whichever way it is directed. -/
theorem dubrovnikF_eq_kauffmanF_of_numComponents_eq_one {i : Rˣ} (hi : (i : R) ^ 2 = -1)
    (hz : IsLeftRegular z) {F F' : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F)
    (h' : IsKauffmanF (-(i * a)) ((i : R) * z) F') (D : PD) (o : D.Orientation)
    (h1 : D.numComponentsB = 1) : F ⟨D, o⟩ = F' ⟨D, o⟩ := by
  have hi' : ((-i : Rˣ) : R) * ((-i : Rˣ) : R) = -1 := by
    rw [Units.val_neg]
    linear_combination hi
  obtain ⟨G, hG, hGF⟩ := h.exists_isKauffmanF_twist (-i) hi'
  have hne : 0 < D.numCrossings + D.loops := by
    by_contra hcon
    have h0 : D.numComponentsB = 0 := (PD.numComponents_eq_zero_iff D).2 ⟨by omega, by omega⟩
    omega
  have ha : -i * a = -(i * a) := neg_mul i a
  have hzz : -(((-i : Rˣ) : R) * z) = (i : R) * z := by
    rw [Units.val_neg]
    ring
  rw [ha, hzz] at hG
  have hreg : IsLeftRegular ((i : R) * z) := i.isUnit.isRegular.left.mul hz
  rw [← hGF D o D.isPlanar h1]
  exact hG.eq_of_isPlanar hreg h' D o D.isPlanar hne

/-! ### The hypotheses of planarity

Every code `Diagram.PD` is the code of a diagram in the plane, so the hypotheses of planarity
`Diagram.IsPlanarPairing` in the rules hold for every code: each of the five conditions is
equivalent to the same rules stated for all codes, without these hypotheses. -/

/-- Kauffman's invariant of regular isotopy is characterised by its rules on all codes: the
hypotheses of planarity hold for every code. -/
theorem isKauffmanLambda_iff_forall_codes {Λ : PD → R} :
    IsKauffmanLambda a z Λ ↔
      (∀ D D' : PD, (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
      (∀ D D' : PD, D.AddsCurl true D' → Λ D' = a * Λ D) ∧
      (∀ D D' : PD, D.AddsCurl false D' → Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
      ∀ Dp Dm D0 Di : PD,
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + Λ Dm = z * (Λ D0 + Λ Di) :=
  isKauffmanLambda_iff

/-- The Kauffman polynomial of oriented diagrams is given on all codes by Kauffman's invariant of
regular isotopy and the writhe: the hypothesis of planarity holds for every code. -/
theorem isKauffmanF_iff_forall_codes {F : (Σ D : PD, D.Orientation) → R} :
    IsKauffmanF a z F ↔ ∃ Λ : PD → R, IsKauffmanLambda a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D :=
  isKauffmanF_iff

/-- The Dubrovnik form of Kauffman's invariant is characterised by its rules on all codes: the
hypotheses of planarity hold for every code. -/
theorem isDubrovnik_iff_forall_codes {Λ : PD → R} :
    IsDubrovnik a z Λ ↔
      (∀ D D' : PD, (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
      (∀ D : PD, D.numCrossings + D.loops ≠ 0 →
        z * Λ D.addLoop = (a - (a⁻¹ : Rˣ) + z) * Λ D) ∧
      (∀ D D' : PD, D.AddsCurl true D' → Λ D' = a * Λ D) ∧
      (∀ D D' : PD, D.AddsCurl false D' → Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
      ∀ Dp Dm D0 Di : PD,
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp - Λ Dm = z * (Λ D0 - Λ Di) :=
  isDubrovnik_iff

/-- The Dubrovnik form of the Kauffman polynomial of oriented diagrams is given on all codes by
the Dubrovnik form of Kauffman's invariant and the writhe: the hypothesis of planarity holds for
every code. -/
theorem isDubrovnikF_iff_forall_codes {F : (Σ D : PD, D.Orientation) → R} :
    IsDubrovnikF a z F ↔ ∃ Λ : PD → R, IsDubrovnik a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D :=
  isDubrovnikF_iff

/-- The Q polynomial is characterised by its rules on all codes: the hypotheses of planarity hold
for every code. -/
theorem isQPolynomial_iff_forall_codes {Q : PD → R} :
    IsQPolynomial z Q ↔
      (∀ D D' : PD, (D.Iso D' ∨ D.IsReidemeisterMove D') → Q D = Q D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Q D = 1) ∧
      ∀ Dp Dm D0 Di : PD,
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Q Dp + Q Dm = z * (Q D0 + Q Di) :=
  isQPolynomial_iff

end KauffmanSanity

end LinkPoly
