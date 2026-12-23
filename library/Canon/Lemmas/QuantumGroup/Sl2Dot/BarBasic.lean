/-
Values of the bar involution on the generators and on divided powers.
-/
import Canon.QuantumGroup.Sl2Dot.Bar

/-!
# The bar involution on generators

Values of `QuantumGroup.Sl2Dot.barExt` on the generators `E`, `F` and the idempotents of `Uext`,
and its compatibility with divided powers.  The element of `Uext` under `bar x` is the image
under `barExt` of the element under `x`.
-/

namespace QuantumGroup.Sl2Dot

/-- The bar involution of the scalars sends `q` to `q⁻¹`. -/
theorem barField_q : barField q = q⁻¹ :=
  liftRingHom_eval₂_q_inv_q

/-- The bar involution fixes `E`. -/
theorem barExt_E : barExt E = E :=
  semilinearEnd_E _ _ _

/-- The bar involution fixes `F`. -/
theorem barExt_F : barExt F = F :=
  semilinearEnd_F _ _ _

/-- The bar involution fixes every idempotent `1_n`. -/
theorem barExt_idem (n : ℤ) : barExt (idem n) = idem n :=
  semilinearEnd_idem _ _ _ n

/-- The bar involution commutes with divided powers. -/
theorem barExt_divPow (x : Uext) (a : ℕ) : barExt (dividedPowerB qUnit x a) = dividedPowerB qUnit (barExt x) a :=
  semilinearEnd_divPow _ _ _ barField_q x a

/-- The element of `Uext` under `bar x` is the image under `barExt` of the element under `x`. -/
theorem incl_bar (x : integralForm) :
    Udot.incl (bar x : Udot) = barExt (Udot.incl (x : Udot)) :=
  rfl

end QuantumGroup.Sl2Dot
