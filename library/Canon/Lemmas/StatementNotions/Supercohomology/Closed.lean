import Canon.Lemmas.StatementNotions.Supercohomology.Faces
import Canon.StatementNotions.SupercohomologyStack

/-!
# The prescribed coboundary of the phases is a cocycle

The phases of a twisted supercohomology cocycle bound a 5-cochain with values in the fourth roots
of unity.  It is a cocycle, since the alternating sum of its exponents vanishes as a polynomial in
the values of the lower layers.
-/

namespace StatementNotions.Supersimplex

open Supercocycle BitExpr

/-- The eighth root of unity with a given exponent. -/
noncomputable def root (k : ZMod 8) : ℂˣ := eighthRoot ^ k.val

theorem eighthRoot_sq : eighthRoot ^ 2 = imaginaryUnit := by
  refine Units.ext ((Complex.exp_nat_mul _ 2).symm.trans ?_)
  rw [show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem imaginaryUnit_sq : imaginaryUnit ^ 2 = -1 := Units.ext Complex.I_sq

theorem eighthRoot_zpow (k : ℤ) : eighthRoot ^ k = root k := by
  have h : eighthRoot ^ 8 = 1 := by
    rw [show 8 = 2 * (2 * 2) from rfl, pow_mul, eighthRoot_sq, pow_mul, imaginaryUnit_sq,
      neg_one_sq]
  rw [root, ← zpow_natCast, ZMod.val_intCast, zpow_eq_zpow_emod' k h]

theorem root_add (j k : ZMod 8) : root (j + k) = root j * root k := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [← Int.cast_add, ← eighthRoot_zpow, ← eighthRoot_zpow, ← eighthRoot_zpow, zpow_add]

theorem root_zero : root 0 = 1 := pow_zero _

theorem root_sub (j k : ZMod 8) : root (j - k) = root j / root k := by
  rw [eq_div_iff_mul_eq', ← root_add, sub_add_cancel]

theorem neg_one_pow_val (z : ZMod 2) : (-1) ^ z.val = root (2 * (2 * lift z)) := by
  rw [← imaginaryUnit_sq, ← eighthRoot_sq, ← pow_mul, ← pow_mul, ← zpow_natCast, eighthRoot_zpow]
  congr 1
  revert z
  unfold lift
  decide

theorem imaginaryUnit_pow_val (z : ZMod 2) : imaginaryUnit ^ z.val = root (2 * lift z) := by
  rw [← eighthRoot_sq, ← pow_mul, ← zpow_natCast, eighthRoot_zpow]
  congr 1
  revert z
  unfold lift
  decide

theorem neg_imaginaryUnit_pow_val (z : ZMod 2) :
    (-imaginaryUnit) ^ z.val = root (-(2 * lift z)) := by
  have h : -imaginaryUnit = imaginaryUnit⁻¹ :=
    eq_inv_of_mul_eq_one_left ((neg_mul _ _).trans (by rw [← sq, imaginaryUnit_sq, neg_neg]))
  rw [h, inv_pow, imaginaryUnit_pow_val, ← zero_sub, root_sub, root_zero, one_div]

theorem neg_one_pow_val_add (y z : ZMod 2) :
    (-1 : ℂˣ) ^ (y + z).val = (-1) ^ y.val * (-1) ^ z.val := by
  rw [neg_one_pow_val, neg_one_pow_val, neg_one_pow_val, ← root_add]
  congr 1
  revert y z
  unfold lift
  decide

variable {ι : Type} {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2}

/-- The exponent of the prescribed coboundary of the phases. -/
def exponent (t : ι → ι → ι → ZMod 2) (β : ι → ι → ι → ι → ZMod 2)
    (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) : ZMod 8 :=
  2 * (2 * lift (t a b c * β c d e f + cupOneSelf β a b c d e f + cupTwo β q a b c d e f +
      t a b d * q b c d e f + q a c d e f * q a b c d f +
      t a c d * (q a b c e f + q a b c d f + q a b c d e))) +
    2 * lift (q a b c e f * q a b c d e) -
    2 * lift ((q b c d e f + q a c d e f + q a b d e f) * q a b c d f)

theorem phaseCoboundary_eq_root (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    phaseCoboundary t β q a b c d e f = root (exponent t β q a b c d e f) := by
  rw [phaseCoboundary, ← neg_one_pow_val_add, neg_one_pow_val, imaginaryUnit_pow_val,
    neg_imaginaryUnit_pow_val, ← root_add, ← root_add, ← sub_eq_add_neg, ← add_assoc, exponent]

set_option maxRecDepth 100000 in
/-- The exponents of the prescribed coboundary of the phases form a cocycle. -/
theorem exponent_closed (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let E := exponent t β (fermionCoboundary t n)
    E (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) - E (v 0) (v 2) (v 3) (v 4) (v 5) (v 6) +
      E (v 0) (v 1) (v 3) (v 4) (v 5) (v 6) - E (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) +
      E (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) - E (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) +
      E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = 0 := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | _ => β
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_tetrahedron x v 2 hβ rfl h0 h1
  simp only [exponent, cupOneSelf, cupTwo, fermionCoboundary, lift_add, lift_mul, h0, h1, h2,
    sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_zero _ (by decide +kernel)

/-- The prescribed coboundary of the phases is a cocycle. -/
theorem phaseCoboundary_closed (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (a b c d e f g : ι) :
    phaseCoboundary t β (fermionCoboundary t n) b c d e f g /
      phaseCoboundary t β (fermionCoboundary t n) a c d e f g *
      phaseCoboundary t β (fermionCoboundary t n) a b d e f g /
      phaseCoboundary t β (fermionCoboundary t n) a b c e f g *
      phaseCoboundary t β (fermionCoboundary t n) a b c d f g /
      phaseCoboundary t β (fermionCoboundary t n) a b c d e g *
      phaseCoboundary t β (fermionCoboundary t n) a b c d e f = 1 := by
  simp only [phaseCoboundary_eq_root, ← root_sub, ← root_add]
  exact (congrArg root (exponent_closed ht hn hβ ![a, b, c, d, e, f, g])).trans root_zero

end StatementNotions.Supersimplex
