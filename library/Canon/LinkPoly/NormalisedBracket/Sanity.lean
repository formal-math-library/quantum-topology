/-
Tests of the normalised Kauffman bracket.
-/
import Canon.LinkPoly.NormalisedBracket
import Canon.LinkPoly.Jones
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Moves
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.LinkPoly.Bigon
import Canon.Lemmas.LinkPoly.BracketTriangle
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# Tests of the normalised Kauffman bracket

* The explicit form: `f[K] = (-1) ^ w * A ^ (-3 * w) * ⟨K⟩` for the writhe `w`; a diagram of
  writhe `0` has `f[K] = ⟨K⟩`.
* What the normalisation is for: `f` is unchanged by every oriented Reidemeister move, of the
  first kind too, although the bracket itself is not; it does not change when all strands are
  reversed.
* Kauffman's theorem: `f[K]` is `δ = -A ^ 2 - A ^ (-2)` times the Jones polynomial of `K` with
  `A ^ (-2)` substituted for `t ^ (1 / 2)`.
* Values: the circle, the two diagrams of the unknot with one crossing, the Hopf link with its two
  classes of orientations, the two trefoils and the figure-eight knot.  The two trefoils are
  told apart, and so are the two orientations of the Hopf link.
-/

namespace LinkPoly

namespace NormalisedBracketSanity

open Diagram LaurentPolynomial KauffmanBracketSanity

/-! ### The explicit form -/

/-- The integer powers of the unit `-A ^ 3` of the ring of Laurent polynomials. -/
theorem coe_neg_T_three_zpow (w : ℤ) :
    (((-(isUnit_T (R := ℤ) 3).unit) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (-1) ^ w.natAbs * T (3 * w) := by
  have hu : ((-(isUnit_T (R := ℤ) 3).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 3 := by
    rw [Units.val_neg, IsUnit.unit_spec]
  have hi : (((-(isUnit_T (R := ℤ) 3).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-3) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hu, neg_mul_neg, ← T_add]
    rfl
  induction w using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, hu, show ((n : ℤ) + 1).natAbs = n + 1 from rfl,
      Int.natAbs_natCast, pow_succ, mul_add, T_add, mul_one]
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hi, show (-(n : ℤ) - 1).natAbs = n + 1 by omega,
      Int.natAbs_neg, Int.natAbs_natCast, pow_succ, mul_sub, sub_eq_add_neg, T_add, mul_one]
    ring

/-- The explicit form of the normalised bracket: for the writhe `w`, the factor
`(-A ^ 3) ^ (-w)` is the sign `(-1) ^ w` times `A ^ (-3 * w)`. -/
theorem normalisedKauffmanBracket_eq (D : PD) (o : D.Orientation) :
    normalisedKauffmanBracket D o =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D := by
  rw [normalisedKauffmanBracket, coe_neg_T_three_zpow, Int.natAbs_neg, mul_neg, neg_mul]

/-- On a diagram of writhe `0` the normalised bracket is the bracket. -/
theorem normalisedKauffmanBracket_of_writhe_eq_zero (D : PD) (o : D.Orientation)
    (h : D.writhe o = 0) : normalisedKauffmanBracket D o = kauffmanBracket D := by
  rw [normalisedKauffmanBracket_eq, h]
  simp

/-! ### Invariance -/

/-- The unit `-A ^ 3` as a Laurent polynomial. -/
theorem coe_neg_unit_T_three :
    ((-(isUnit_T (R := ℤ) 3).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 3 := by
  rw [Units.val_neg, IsUnit.unit_spec]

/-- The inverse of the unit `-A ^ 3` as a Laurent polynomial. -/
theorem coe_inv_neg_unit_T_three :
    (((-(isUnit_T (R := ℤ) 3).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-3) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [coe_neg_unit_T_three, neg_mul_neg, ← T_add]
  rfl

/-- An oriented Reidemeister move of the first kind does not change the normalised bracket: the
curl multiplies the bracket by `-A ^ 3` or by `-A ^ (-3)` and changes the writhe by `1` or
by `-1`. -/
theorem normalisedKauffmanBracket_of_curl {X Y : Σ D : PD, D.Orientation} {ccw firstOver : Bool}
    (h : PD.IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    normalisedKauffmanBracket Y.1 Y.2 = normalisedKauffmanBracket X.1 X.2 := by
  have hc := PD.IsOrientedMove.addsCurl h
  have hw := PD.IsOrientedMove.writhe_curl h
  unfold normalisedKauffmanBracket
  cases hp : (ccw != firstOver)
  · rw [hp] at hc hw
    rw [kauffmanBracket_of_addsCurl_false hc, hw, ← coe_inv_neg_unit_T_three, ← mul_assoc,
      ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 3
    simp
  · rw [hp] at hc hw
    rw [kauffmanBracket_of_addsCurl_true hc, hw, ← coe_neg_unit_T_three, ← mul_assoc,
      ← Units.val_mul, ← zpow_add_one]
    congr 3
    simp

/-- An oriented Reidemeister move of the second kind does not change the normalised bracket. -/
theorem normalisedKauffmanBracket_of_bigon {X Y : Σ D : PD, D.Orientation}
    {parallel firstPositive : Bool}
    (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    normalisedKauffmanBracket Y.1 Y.2 = normalisedKauffmanBracket X.1 X.2 := by
  rw [normalisedKauffmanBracket, normalisedKauffmanBracket, PD.IsOrientedMove.writhe_bigon h,
    kauffmanBracket_of_addsBigon (PD.IsOrientedMove.addsBigon h)]

/-- An oriented Reidemeister move of the third kind does not change the normalised bracket. -/
theorem normalisedKauffmanBracket_of_triangle {X Y : Σ D : PD, D.Orientation}
    {τ : Bool × Bool × Bool} (h : PD.IsOrientedMove (.inr (.inr τ)) X Y) :
    normalisedKauffmanBracket Y.1 Y.2 = normalisedKauffmanBracket X.1 X.2 := by
  rw [normalisedKauffmanBracket, normalisedKauffmanBracket,
    PD.writhe_eq_of_isOrientedMove_triangle h, kauffmanBracket_eq_of_isOrientedMove_triangle h]

/-- **Invariance.**  Two oriented diagrams that differ by an oriented Reidemeister move, of any
of the three kinds and of any oriented form, have the same normalised bracket. -/
theorem normalisedKauffmanBracket_eq_of_isOrientedReidemeisterMove
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (h : PD.IsOrientedReidemeisterMove τ X Y) :
    normalisedKauffmanBracket X.1 X.2 = normalisedKauffmanBracket Y.1 Y.2 := by
  have key : ∀ {X Y : Σ D : PD, D.Orientation}, PD.IsOrientedMove τ X Y →
      normalisedKauffmanBracket Y.1 Y.2 = normalisedKauffmanBracket X.1 X.2 := by
    intro X Y hm
    rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | τ
    · exact normalisedKauffmanBracket_of_curl hm
    · exact normalisedKauffmanBracket_of_bigon hm
    · exact normalisedKauffmanBracket_of_triangle hm
  exact h.elim (fun hm => (key hm.1).symm) fun hm => key hm.1

/-- Reversing every strand does not change the normalised bracket. -/
theorem normalisedKauffmanBracket_eq_of_out_eq_not (D : PD) {o o' : D.Orientation}
    (h : ∀ d, o'.out d = !o.out d) :
    normalisedKauffmanBracket D o' = normalisedKauffmanBracket D o := by
  rw [normalisedKauffmanBracket, normalisedKauffmanBracket, PD.writhe_eq_of_out_eq_not D h]

/-! ### The Jones polynomial -/

/-- **Kauffman's theorem.**  For an oriented diagram with a crossing or a loop, the normalised
bracket is `δ = -A ^ 2 - A ^ (-2)` times the Jones polynomial with `A ^ (-2)` substituted for its
variable `t ^ (1 / 2)`. -/
theorem delta_mul_eval₂_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      normalisedKauffmanBracket D o := by
  rw [normalisedKauffmanBracket_eq, ← delta_mul_eval₂_jonesSum D o h]
  rfl

/-! ### Values -/

/-- The circle without crossings, with either direction: `f = δ`. -/
theorem normalisedKauffmanBracket_unknot (b : Bool) :
    normalisedKauffmanBracket (Example.unknotOriented b).1 (Example.unknotOriented b).2 =
      -T 2 - T (-2) := by
  rw [normalisedKauffmanBracket_of_writhe_eq_zero _ _ rfl]
  exact kauffmanBracket_unknot

/-- The diagram of the unknot with one positive crossing, with either direction: `f = δ`, the
value on the circle, although the bracket is `-A ^ 3 * δ`. -/
theorem normalisedKauffmanBracket_kink (o : Example.kink.Orientation) :
    normalisedKauffmanBracket Example.kink o = -T 2 - T (-2) := by
  rw [normalisedKauffmanBracket_eq, writhe_kink o, kauffmanBracket_kink]
  norm_num only [Int.natAbs_one, pow_one, neg_mul, mul_neg, neg_neg, one_mul, ← mul_assoc,
    ← T_add, T_zero, Int.reduceMul, Int.reduceNeg, Int.reduceAdd]

/-- The diagram of the unknot with one negative crossing, with either direction: `f = δ`. -/
theorem normalisedKauffmanBracket_kinkNeg (o : Example.kinkNeg.Orientation) :
    normalisedKauffmanBracket Example.kinkNeg o = -T 2 - T (-2) := by
  rw [normalisedKauffmanBracket_eq, writhe_kinkNeg o, kauffmanBracket_kinkNeg]
  norm_num only [Int.natAbs_neg, Int.natAbs_one, pow_one, neg_mul, mul_neg, neg_neg, one_mul,
    ← mul_assoc, ← T_add, T_zero, Int.reduceMul, Int.reduceNeg, Int.reduceAdd]

/-- The right-handed trefoil, of writhe `3`, with either direction:
`f = δ * (-A ^ (-16) + A ^ (-12) + A ^ (-4))`, which is `δ` times the Jones polynomial
`-t ^ 4 + t ^ 3 + t` at `t = A ^ (-4)`. -/
theorem normalisedKauffmanBracket_trefoilRight (o : Example.trefoilRight.Orientation) :
    normalisedKauffmanBracket Example.trefoilRight o =
      (-T 2 - T (-2)) * (-T (-16) + T (-12) + T (-4)) := by
  rw [normalisedKauffmanBracket_eq, writhe_trefoilRight o, kauffmanBracket_trefoilRight]
  norm_num only [show (3 : ℤ).natAbs = 3 from rfl, pow_succ, pow_zero, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add, T_zero, Int.reduceMul, Int.reduceNeg,
    Int.reduceAdd]
  abel

/-- The left-handed trefoil, of writhe `-3`, with either direction:
`f = δ * (-A ^ 16 + A ^ 12 + A ^ 4)`. -/
theorem normalisedKauffmanBracket_trefoilLeft (o : Example.trefoilLeft.Orientation) :
    normalisedKauffmanBracket Example.trefoilLeft o =
      (-T 2 - T (-2)) * (-T 16 + T 12 + T 4) := by
  rw [normalisedKauffmanBracket_eq, writhe_trefoilLeft o, kauffmanBracket_trefoilLeft]
  norm_num only [show (-3 : ℤ).natAbs = 3 from rfl, pow_succ, pow_zero, neg_mul, mul_neg, neg_neg,
    one_mul, mul_one, mul_add, add_mul, mul_sub, sub_mul, ← T_add, T_zero, Int.reduceMul,
    Int.reduceNeg, Int.reduceAdd]
  abel

/-- The Hopf link with the orientation for which both crossings are positive, of writhe `2`:
`f = δ * (-A ^ (-2) - A ^ (-10))`. -/
theorem normalisedKauffmanBracket_hopf :
    normalisedKauffmanBracket Example.hopf Example.hopfOrientation =
      (-T 2 - T (-2)) * (-T (-2) - T (-10)) := by
  have hw : Example.hopf.writhe Example.hopfOrientation = 2 := by decide
  rw [normalisedKauffmanBracket_eq, hw, kauffmanBracket_hopf]
  norm_num only [show (2 : ℤ).natAbs = 2 from rfl, pow_succ, pow_zero, neg_mul, mul_neg, neg_neg,
    one_mul, mul_one, mul_add, add_mul, mul_sub, sub_mul, ← T_add, T_zero, Int.reduceMul,
    Int.reduceNeg, Int.reduceAdd]

/-- The Hopf link with one component reversed, so that both crossings are negative and the
writhe is `-2`: `f = δ * (-A ^ 10 - A ^ 2)`.  The bracket is the same as for the other
orientation; the normalised bracket is not. -/
theorem normalisedKauffmanBracket_hopf_neg :
    normalisedKauffmanBracket Example.hopf Example.hopfOrientationNeg =
      (-T 2 - T (-2)) * (-T 10 - T 2) := by
  have hw : Example.hopf.writhe Example.hopfOrientationNeg = -2 := by decide
  rw [normalisedKauffmanBracket_eq, hw, kauffmanBracket_hopf]
  norm_num only [show (-2 : ℤ).natAbs = 2 from rfl, pow_succ, pow_zero, neg_mul, mul_neg, neg_neg,
    one_mul, mul_one, mul_add, add_mul, mul_sub, sub_mul, ← T_add, T_zero, Int.reduceMul,
    Int.reduceNeg, Int.reduceAdd]

/-- The figure-eight knot, of writhe `0`: `f` is the bracket
`δ * (A ^ 8 - A ^ 4 + 1 - A ^ (-4) + A ^ (-8))`. -/
theorem normalisedKauffmanBracket_figureEight :
    normalisedKauffmanBracket Example.figureEight Example.figureEightOrientation =
      (-T 2 - T (-2)) * (T 8 - T 4 + 1 - T (-4) + T (-8)) := by
  rw [normalisedKauffmanBracket_of_writhe_eq_zero _ _ (by decide), kauffmanBracket_figureEight]

/-! ### What the normalised bracket tells apart, and what it does not -/

/-- The value of a Laurent polynomial at `A = 2` in the integers modulo `101`. -/
noncomputable def atTwo (p : ℤ[T;T⁻¹]) : ZMod 101 := eval₂ (Int.castRingHom (ZMod 101)) two p

/-- The first Reidemeister move changes the bracket and keeps the normalised bracket: the
diagram of the unknot with one crossing against the circle. -/
theorem normalisedKauffmanBracket_kink_eq_unknot (o : Example.kink.Orientation) (b : Bool) :
    normalisedKauffmanBracket Example.kink o =
        normalisedKauffmanBracket (Example.unknotOriented b).1 (Example.unknotOriented b).2 ∧
      kauffmanBracket Example.kink ≠ kauffmanBracket (Example.unknotOriented b).1 :=
  ⟨(normalisedKauffmanBracket_kink o).trans (normalisedKauffmanBracket_unknot b).symm,
    kauffmanBracket_kink_ne_unknot⟩

/-- The normalised bracket tells the two trefoils apart, whatever their directions. -/
theorem normalisedKauffmanBracket_trefoilLeft_ne_trefoilRight
    (o : Example.trefoilLeft.Orientation) (o' : Example.trefoilRight.Orientation) :
    normalisedKauffmanBracket Example.trefoilLeft o ≠
      normalisedKauffmanBracket Example.trefoilRight o' := by
  rw [normalisedKauffmanBracket_trefoilLeft, normalisedKauffmanBracket_trefoilRight]
  intro h
  have h2 := congrArg atTwo h
  simp only [atTwo, map_sub, map_neg, map_mul, map_add, eval₂_T] at h2
  revert h2
  decide

/-- The normalised bracket depends on the orientation of a link: the two orientations of the
Hopf link diagram, which differ on one component, have different values. -/
theorem normalisedKauffmanBracket_hopf_ne :
    normalisedKauffmanBracket Example.hopf Example.hopfOrientation ≠
      normalisedKauffmanBracket Example.hopf Example.hopfOrientationNeg := by
  rw [normalisedKauffmanBracket_hopf, normalisedKauffmanBracket_hopf_neg]
  intro h
  have h2 := congrArg atTwo h
  simp only [atTwo, map_sub, map_neg, map_mul, eval₂_T] at h2
  revert h2
  decide

/-- The trefoil is not the unknot: its normalised bracket is not that of the circle. -/
theorem normalisedKauffmanBracket_trefoilRight_ne_unknot
    (o : Example.trefoilRight.Orientation) (b : Bool) :
    normalisedKauffmanBracket Example.trefoilRight o ≠
      normalisedKauffmanBracket (Example.unknotOriented b).1 (Example.unknotOriented b).2 := by
  rw [normalisedKauffmanBracket_trefoilRight, normalisedKauffmanBracket_unknot]
  intro h
  have h2 := congrArg atTwo h
  simp only [atTwo, map_sub, map_neg, map_mul, map_add, eval₂_T] at h2
  revert h2
  decide

end NormalisedBracketSanity

end LinkPoly
