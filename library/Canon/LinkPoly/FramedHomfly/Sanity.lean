/-
Tests of the framed HOMFLY polynomial.
-/
import Canon.LinkPoly.FramedHomfly
import Canon.LinkPoly.Homfly.Sanity
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.LinkPoly.KinkMove
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.SkeinWrithe

/-!
# Tests of the framed HOMFLY polynomial

* The framed HOMFLY polynomial exists for all units `x`, `v`, `z` of a commutative ring.
* Its values: `1` on the empty diagram, `(v⁻¹ - v) / z` on the round circle, the square of this
  on two circles, and `x v⁻¹ (v⁻¹ - v) / z` on the diagram of the unknot with one positive
  crossing, whose blackboard framing is `1`.
* The two relations of the source: `x⁻¹ X(L₊) - x X(L₋) = z X(L₀)` for every skein triple, and a
  curl added by a first Reidemeister move multiplies `X` by `x v⁻¹` or by its inverse, according
  to the sign of the curl.
* A constant is not the framed HOMFLY polynomial; for `x = v` the dependence on the framing
  disappears, and `X` is the HOMFLY polynomial in the normalisation of the source.
-/

namespace LinkPoly

namespace FramedHomflySanity

open Diagram KauffmanWitness

variable {R : Type*} [CommRing R] {x v z : Rˣ} {X : (Σ D : PD, D.Orientation) → R}

/-! ### Existence -/

/-- The framed HOMFLY polynomial exists for all units `x`, `v`, `z` of a commutative ring, in
particular for the three variables of the Laurent polynomials in `x`, `v`, `z`. -/
theorem exists_isFramedHomfly (x v z : Rˣ) : ∃ X, IsFramedHomfly x v z X := by
  have hδ : (z : R) * ((((v⁻¹ : Rˣ) : R) - v) * ((z⁻¹ : Rˣ) : R)) =
      ((v⁻¹ : Rˣ) : R) - (((v⁻¹)⁻¹ : Rˣ) : R) := by
    rw [inv_inv]
    linear_combination (((v⁻¹ : Rˣ) : R) - v) * z.mul_inv
  obtain ⟨P, hP⟩ := exists_isHomflyPT v⁻¹ (z : R) _ hδ
  exact ⟨fun E => if E.1.numCrossings + E.1.loops = 0 then 1 else
      (((x * v⁻¹) ^ E.1.writhe E.2 : Rˣ) : R) *
        ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) * P E),
    P, hP, fun D o h0 => if_pos h0, fun D o hne => if_neg hne⟩

/-! ### Values -/

/-- The framed HOMFLY polynomial of the empty link is `1`. -/
theorem empty_eq (h : IsFramedHomfly x v z X) (D : PD) (o : D.Orientation)
    (h0 : D.numCrossings + D.loops = 0) : X ⟨D, o⟩ = 1 := by
  obtain ⟨P, -, hE, -⟩ := h
  exact hE D o h0

/-- The framed HOMFLY polynomial of the unknot with framing zero, drawn as a round circle, is
`(v⁻¹ - v) / z`. -/
theorem unknot_eq (h : IsFramedHomfly x v z X) (D : PD) (o : D.Orientation)
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    X ⟨D, o⟩ = (((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) := by
  obtain ⟨P, hP, -, hX⟩ := h
  rw [hX D o (by omega),
    PD.writhe_of_numCrossings_eq_zero D o h0, zpow_zero, Units.val_one, one_mul,
    hP.unknot ⟨D, o⟩ h0 h1, mul_one]

/-- The framed HOMFLY polynomial of two circles without crossings is the square of that of one
circle. -/
theorem unlink_two_eq (h : IsFramedHomfly x v z X) (D : PD) (o : D.Orientation)
    (h0 : D.numCrossings = 0) (h2 : D.loops = 2) :
    X ⟨D, o⟩ = ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R)) ^ 2 := by
  obtain ⟨P, hP, -, hX⟩ := h
  have hval := HomflySanity.unlink_two_value hP ⟨D, o⟩ h0 h2
  rw [inv_inv] at hval
  rw [hX D o (by omega),
    PD.writhe_of_numCrossings_eq_zero D o h0, zpow_zero, Units.val_one, one_mul]
  linear_combination (((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) * ((z⁻¹ : Rˣ) : R) * hval -
    (((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) * P ⟨D, o⟩ * z.inv_mul

/-- The framed HOMFLY polynomial of the diagram of the unknot with one positive crossing, whose
blackboard framing is `1`, is `x v⁻¹ (v⁻¹ - v) / z`. -/
theorem kink_eq (h : IsFramedHomfly x v z X) :
    X ⟨kink, kinkOrientation⟩ =
      (x : R) * ((v⁻¹ : Rˣ) : R) * ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R)) := by
  obtain ⟨P, hP, -, hX⟩ := h
  have hP1 : P ⟨kink, kinkOrientation⟩ = 1 :=
    (hP.invariant ⟨unknot, unlinkOrientation 1 fun _ => true⟩ ⟨kink, kinkOrientation⟩
      Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_kink _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (hP.unknot _ rfl rfl)
  rw [hX kink kinkOrientation (by decide), writhe_kinkOrientation, zpow_one,
    hP1, mul_one, Units.val_mul]

/-! ### The two relations -/

/-- The skein relation of the framed HOMFLY polynomial: `x⁻¹ X(L₊) - x X(L₋) = z X(L₀)`. -/
theorem IsFramedHomfly.skein (h : IsFramedHomfly x v z X) {Dp Dm D0 : Σ D : PD, D.Orientation}
    (hs : PD.IsSkeinTriple Dp Dm D0) :
    ((x⁻¹ : Rˣ) : R) * X Dp - (x : R) * X Dm = (z : R) * X D0 := by
  obtain ⟨P, hP, -, hX⟩ := h
  have h1 := hP.skein Dp Dm D0 Fact.out hs
  rw [inv_inv] at h1
  have hwm := hs.writhe_minus
  have hwz := hs.writhe_zero
  have hnp : 0 < Dp.1.numCrossings + Dp.1.loops := by
    obtain ⟨c, -⟩ := hs
    have := c.pos
    omega
  have hnm : 0 < Dm.1.numCrossings + Dm.1.loops := by
    obtain ⟨c, -, rfl, -⟩ := hs
    have := c.pos
    change 0 < Dp.1.numCrossings + _
    omega
  have hn0 : 0 < D0.1.numCrossings + D0.1.loops := by
    obtain ⟨c, -, -, o', -, rfl⟩ := hs
    exact PD.resolve_pos _ c _
  have e2 : (x * v⁻¹) ^ (Dp.1.writhe Dp.2 - 2) =
      (x * v⁻¹) ^ Dp.1.writhe Dp.2 * (x⁻¹ * v) * (x⁻¹ * v) := by
    rw [zpow_sub, mul_assoc, zpow_ofNat, sq, mul_inv, mul_inv, inv_inv]
  have e1 : (x * v⁻¹) ^ (Dp.1.writhe Dp.2 - 1) = (x * v⁻¹) ^ Dp.1.writhe Dp.2 * (x⁻¹ * v) := by
    rw [zpow_sub, zpow_one, mul_inv, inv_inv]
  rw [hX Dp.1 Dp.2 hnp.ne', hX Dm.1 Dm.2 hnm.ne', hX D0.1 D0.2 hn0.ne', hwm, hwz, e2, e1]
  simp only [Units.val_mul]
  linear_combination ((x⁻¹ : Rˣ) : R) * (v : R) * (((x * v⁻¹) ^ Dp.1.writhe Dp.2 : Rˣ) : R) *
      ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R)) * h1 -
    ((x⁻¹ : Rˣ) : R) * (((x * v⁻¹) ^ Dp.1.writhe Dp.2 : Rˣ) : R) *
      ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R)) * P Dp * v.mul_inv -
    ((x⁻¹ : Rˣ) : R) * (v : R) ^ 2 * (((x * v⁻¹) ^ Dp.1.writhe Dp.2 : Rˣ) : R) *
      ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R)) * P Dm * x.mul_inv

/-- A curl added by a first Reidemeister move multiplies the framed HOMFLY polynomial by `x v⁻¹`
when the curl is positive and by the inverse of `x v⁻¹` when it is negative. -/
theorem IsFramedHomfly.curl (h : IsFramedHomfly x v z X) {ccw firstOver : Bool}
    (E E' : Σ D : PD, D.Orientation)
    (hne : E.1.numCrossings + E.1.loops ≠ 0)
    (hm : PD.IsOrientedMove (.inl (ccw, firstOver)) E E') :
    X E' = (((x * v⁻¹) ^ (if (ccw != firstOver) = true then (1 : ℤ) else -1) : Rˣ) : R) *
      X E := by
  obtain ⟨P, hP, -, hX⟩ := h
  have hne' : E'.1.numCrossings + E'.1.loops ≠ 0 := by
    obtain ⟨d, -⟩ := hm
    have := d.1.pos
    omega
  rw [hX E'.1 E'.2 hne', hX E.1 E.2 hne, hm.writhe_curl,
    ← hP.eq_of_isOrientedMove hm, zpow_add, Units.val_mul]
  ring

/-! ### A function that is not the polynomial, and the case `x = v` -/

/-- The constant `1` is not the framed HOMFLY polynomial unless `(v⁻¹ - v) / z = 1`. -/
theorem not_isFramedHomfly_one (hδ : (((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) ≠ 1) :
    ¬ IsFramedHomfly x v z fun _ => 1 := fun h =>
  hδ (unknot_eq h unknot (unlinkOrientation 1 fun _ => true) rfl rfl).symm

/-- For `x = v` the framed HOMFLY polynomial does not depend on the framing: it is the HOMFLY
polynomial with `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, multiplied by `(v⁻¹ - v) / z`. -/
theorem IsFramedHomfly.exists_isHomflyPT_of_self (h : IsFramedHomfly v v z X) :
    ∃ P, IsHomflyPT v⁻¹ (z : R) P ∧ ∀ (D : PD) (o : D.Orientation),
      D.numCrossings + D.loops ≠ 0 →
      X ⟨D, o⟩ = (((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) * P ⟨D, o⟩ := by
  obtain ⟨P, hP, -, hX⟩ := h
  refine ⟨P, hP, fun D o hne => ?_⟩
  rw [hX D o hne, mul_inv_cancel, one_zpow, Units.val_one, one_mul]

end FramedHomflySanity

end LinkPoly
