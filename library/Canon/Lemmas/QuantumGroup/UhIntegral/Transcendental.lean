/-
The parameter of the h-adic quantum group is transcendental.
-/
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.LusztigWords

/-!
# The parameter `q = e^{t h}` is transcendental

Over a field `k` of characteristic zero, a power series whose linear coefficient is not zero is
transcendental over `k`: if a polynomial `P` of least degree vanishes at it, the derivative of
`P` vanishes at it as well.  For `t` with nonzero constant coefficient this applies to the
parameter `q = e^{t h}` of the `h`-adic quantum group, so the field `ℚ(X)` of rational functions
embeds in the field of fractions of `k⟦X⟧` with `X ↦ q`.

## Main results

* `PowerSeries.transcendental_of_coeff_one_ne_zero`: the criterion.
* `QuantumGroup.UhB.transcendental_qFrac`: the image of `q` in the field of fractions of `k⟦X⟧`
  is transcendental over `ℚ`.
* `QuantumGroup.UhB.genericHom k t ht`: the homomorphism of fields `ℚ(X) → Frac k⟦X⟧` with
  `X⁻¹ ↦ q`, so that the generic parameter `v = X⁻¹` of Lusztig's algebra goes to `q`.
-/

open PowerSeries

/-- A power series over a field of characteristic zero whose linear coefficient is not zero is
transcendental over the field. -/
theorem PowerSeries.transcendental_of_coeff_one_ne_zero {k : Type*} [Field k] [CharZero k]
    (f : k⟦X⟧) (hf : coeff 1 f ≠ 0) : Transcendental k f := by
  have hunit : IsUnit (d⁄dX k f) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simpa using hf
  have key : ∀ n : ℕ, ∀ p : Polynomial k, p.natDegree ≤ n → Polynomial.aeval f p = 0 → p = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hp h
      rw [Polynomial.eq_C_of_natDegree_le_zero hp] at h ⊢
      rw [Polynomial.aeval_C] at h
      rw [(algebraMap k k⟦X⟧).injective (h.trans (map_zero _).symm), map_zero]
    | succ n ih =>
      intro p hp h
      have h1 := congrArg (d⁄dX k) h
      rw [Derivation.map_aeval, map_zero, smul_eq_mul] at h1
      have h2 : Polynomial.aeval f (Polynomial.derivative p) = 0 :=
        (hunit.mul_left_eq_zero).mp h1
      have h3 := ih (Polynomial.derivative p)
        ((Polynomial.natDegree_derivative_le p).trans (by omega)) h2
      have h4 := Polynomial.derivative_eq_zero.mp h3
      exact ih p (by omega) h
  intro halg
  obtain ⟨p, hp0, hp⟩ := halg
  exact hp0 (key p.natDegree p le_rfl hp)

namespace QuantumGroup

namespace UhB

variable (k : Type*) [Field k] [Algebra ℚ k] (t : k⟦X⟧)

/-- For `t` with nonzero constant coefficient, the image of `q = e^{t h}` in the field of
fractions of `k⟦X⟧` is transcendental over `ℚ`. -/
theorem transcendental_qFrac (ht : constantCoeff t ≠ 0) :
    Transcendental ℚ ((qFrac k t : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) := by
  have : CharZero k := algebraRat.charZero k
  have h1 : Transcendental k ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) :=
    PowerSeries.transcendental_of_coeff_one_ne_zero _ (by rwa [q_coeff_one])
  have h2 : Transcendental ℚ ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) :=
    h1.restrictScalars (algebraMap ℚ k).injective
  exact (transcendental_algebraMap_iff (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧))).mpr h2

/-- The homomorphism of fields from `ℚ(X)` to the field of fractions of `k⟦X⟧` that sends the
variable `X` to the inverse `e^{-t h}` of `q = e^{t h}`, for `t` with nonzero constant
coefficient: the generic parameter `v = X⁻¹` of Lusztig's algebra goes to `q`. -/
noncomputable def genericHom (ht : constantCoeff t ≠ 0) : RatFunc ℚ →+* FractionRing k⟦X⟧ :=
  RatFunc.liftRingHom
    (Polynomial.aeval ((qFrac k (-t) : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧)).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp
        (transcendental_qFrac k (-t) (by rwa [map_neg, neg_ne_zero]))))

variable {k t}

/-- The homomorphism `ℚ(X) → Frac k⟦X⟧` sends the variable to `e^{-t h}`. -/
theorem genericHom_X (ht : constantCoeff t ≠ 0) :
    genericHom k t ht RatFunc.X = ((qFrac k (-t) : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) := by
  rw [genericHom, ← RatFunc.algebraMap_X, ← div_one (algebraMap (Polynomial ℚ) (RatFunc ℚ) _),
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
  simp

/-- The homomorphism `ℚ(X) → Frac k⟦X⟧` sends the parameter `v = X⁻¹` of Lusztig's algebra to
the image of `q = e^{t h}`. -/
theorem map_genericHom_vParameter (ht : constantCoeff t ≠ 0) :
    Units.map (genericHom k t ht : RatFunc ℚ →* FractionRing k⟦X⟧) LusztigFree.vParameter =
      qFrac k t := by
  rw [LusztigFree.vParameter, map_inv, inv_eq_iff_eq_inv, ← qFrac_neg]
  ext
  rw [Units.coe_map, Units.val_mk0]
  exact genericHom_X ht

end UhB

end QuantumGroup
