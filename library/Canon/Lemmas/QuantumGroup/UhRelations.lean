/-
Relations in the h-adic quantum group: series identities, functional calculus, the elements
`K_i`, and the values of the coproduct and of the antipode on generators.
-/
import Canon.QuantumGroup.UhLift
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Relations in `U_h(𝔤)`

This file collects the computations behind the Hopf structure of `QuantumGroup.UhB k C t`, in
five parts: identities between the exponential and hyperbolic sine series over a commutative
ring; the values of such series at elements of complete algebras; the relations of the
elements `K_i = e^{d_i t h H_i}` with the generators; the proof that the values of the
coproduct and of the antipode on the generators satisfy the defining relations; and the
identification of the algebras at the parameters `t` and `-t`, which exchanges `K_i` and
`K_i⁻¹`.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

namespace UhB

section SeriesIdentities

/-!
## The exponential and hyperbolic sine series of `U_h(𝔤)`

The relation between `E_i` and `F_i` in `QuantumGroup.UhB` is written with the series
`Z(T) = sinh(X T s) / sinh(X s)`, and the elements `K_i` are the values of the series
`e^{X T s}`; both have coefficients in the polynomial ring `k[T]`.  This file proves the
identities between them that the Hopf structure needs, as identities of power series over a
commutative ring: the functional equation of the exponential, the addition formula
`Z(T₁ + T₂) = Z(T₁) e^{-X T₂ s} + e^{X T₁ s} Z(T₂)`, the parity of `Z`, and
`(e^{X s} - e^{-X s}) Z(T) = e^{X T s} - e^{-X T s}`.
-/

section Rescale

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The series `sinhc` is `sinh(X) / X`: twice `X * sinhc` is `e^X - e^{-X}`. -/
theorem two_mul_X_mul_sinhc : 2 * (X * sinhc A) = exp A - evalNegHom (exp A) := by
  ext n
  rw [map_sub, evalNegHom, coeff_rescale, coeff_exp]
  rcases n with _ | m
  · simp
  · have h2 : (2 : A⟦X⟧) = C (2 : A) := (map_ofNat C 2).symm
    rw [h2, coeff_C_mul, pow_succ, coeff_succ_X_mul, sinhc, coeff_mk]
    rcases Nat.even_or_odd m with hm | hm
    · rw [if_pos hm, hm.neg_one_pow, one_mul, neg_one_mul, sub_neg_eq_add, ← two_mul, one_div]
    · rw [if_neg (Nat.not_even_iff_odd.2 hm), hm.neg_one_pow]
      simp

/-- The rescaled form of `two_mul_X_mul_sinhc`: `2 a X sinhc(a X) = e^{aX} - e^{-aX}`. -/
theorem two_mul_rescale_sinhc (a : A) :
    2 * (C a * X * rescale a (sinhc A)) = rescale a (exp A) - rescale (-a) (exp A) := by
  have h := congrArg (rescale a) (two_mul_X_mul_sinhc (A := A))
  rw [map_mul, map_mul, rescale_X, map_sub, evalNegHom, rescale_rescale, neg_one_mul] at h
  rw [← h, map_ofNat]

/-- The series `sinhc` is even. -/
theorem rescale_neg_sinhc (a : A) : rescale (-a) (sinhc A) = rescale a (sinhc A) := by
  ext n
  rw [coeff_rescale, coeff_rescale, sinhc, coeff_mk]
  split_ifs with hn
  · rw [hn.neg_pow]
  · simp

/-- The addition formula `sinh((a+b)X) = sinh(aX) e^{-bX} + e^{aX} sinh(bX)`, divided by `X`. -/
theorem add_mul_rescale_sinhc (a b : A) :
    C (a + b) * rescale (a + b) (sinhc A) =
      C a * rescale a (sinhc A) * rescale (-b) (exp A) +
        rescale a (exp A) * (C b * rescale b (sinhc A)) := by
  have key : 2 * (X * (C (a + b) * rescale (a + b) (sinhc A))) =
      2 * (X * (C a * rescale a (sinhc A) * rescale (-b) (exp A) +
        rescale a (exp A) * (C b * rescale b (sinhc A)))) := by
    have e1 := two_mul_rescale_sinhc (a + b)
    have e2 := two_mul_rescale_sinhc a
    have e3 := two_mul_rescale_sinhc b
    have l : 2 * (X * (C (a + b) * rescale (a + b) (sinhc A))) =
        rescale (a + b) (exp A) - rescale (-(a + b)) (exp A) := by rw [← e1]; ring
    have r : 2 * (X * (C a * rescale a (sinhc A) * rescale (-b) (exp A) +
        rescale a (exp A) * (C b * rescale b (sinhc A)))) =
        (rescale a (exp A) - rescale (-a) (exp A)) * rescale (-b) (exp A) +
          rescale a (exp A) * (rescale b (exp A) - rescale (-b) (exp A)) := by
      rw [← e2, ← e3]; ring
    rw [l, r, sub_mul, mul_sub, exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add,
      exp_mul_exp_eq_exp_add]
    rw [show -(a + b) = -a + -b by ring]
    ring
  have h2 : (2 : A⟦X⟧) = C (2 : A) := (map_ofNat C 2).symm
  have hu : IsUnit (2 : A) := by
    refine IsUnit.of_mul_eq_one (algebraMap ℚ A (1 / 2)) ?_
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  have key2 := (isUnit_iff_constantCoeff.2 (by rw [h2]; simpa using hu) :
    IsUnit (2 : A⟦X⟧)).mul_left_cancel key
  exact X_mul_cancel key2

end Rescale

section Subst

/-- Substituting `c` in the rescaled series `P(aX)` is substituting `a c` in `P`. -/
theorem rescale_subst {A : Type*} [CommRing A] {c : A⟦X⟧} (P : A⟦X⟧) (a : A)
    (hc : constantCoeff c = 0) : (rescale a P).subst c = P.subst (C a * c) := by
  have hs : HasSubst c := HasSubst.of_constantCoeff_zero' hc
  have hX : HasSubst (a • (X : A⟦X⟧)) := HasSubst.smul_X' a
  rw [rescale_eq_subst, subst_comp_subst_apply hX hs, subst_smul hs, subst_X hs, smul_eq_C_mul]

variable {A : Type*} [CommRing A] [Algebra ℚ A] {c : A⟦X⟧}

/-- `e^{(a+b)c} = e^{ac} e^{bc}` for a power series `c` without constant term. -/
theorem exp_subst_add_mul (a b : A) (hc : constantCoeff c = 0) :
    (exp A).subst (C (a + b) * c) = (exp A).subst (C a * c) * (exp A).subst (C b * c) := by
  have hs : HasSubst c := HasSubst.of_constantCoeff_zero' hc
  rw [← rescale_subst _ _ hc, ← rescale_subst _ _ hc, ← rescale_subst _ _ hc, ← subst_mul hs,
    exp_mul_exp_eq_exp_add]

/-- `2 a c sinhc(a c) = e^{ac} - e^{-ac}` for a power series `c` without constant term. -/
theorem two_mul_sinhc_subst (a : A) (hc : constantCoeff c = 0) :
    2 * (C a * c * (sinhc A).subst (C a * c)) =
      (exp A).subst (C a * c) - (exp A).subst (-(C a * c)) := by
  have hs : HasSubst c := HasSubst.of_constantCoeff_zero' hc
  have hC : ∀ x : A, (C x : A⟦X⟧).subst c = C x := fun x => subst_C x
  have h2 : (2 : A⟦X⟧).subst c = 2 := by
    rw [← coe_substAlgHom hs, map_ofNat]
  have e := congrArg (subst c) (two_mul_rescale_sinhc a)
  rw [subst_mul hs, subst_mul hs, subst_mul hs, subst_sub hs, subst_X hs, h2] at e
  simp only [rescale_subst _ _ hc, hC] at e
  rw [← neg_mul, ← map_neg]
  exact e

/-- The series `sinhc` is even. -/
theorem sinhc_subst_neg (a : A) (hc : constantCoeff c = 0) :
    (sinhc A).subst (-(C a * c)) = (sinhc A).subst (C a * c) := by
  rw [← neg_mul, ← map_neg, ← rescale_subst _ _ hc, rescale_neg_sinhc, rescale_subst _ _ hc]

/-- The addition formula for `sinh`, with a power series `c` without constant term
substituted. -/
theorem add_mul_sinhc_subst (a b : A) (hc : constantCoeff c = 0) :
    C (a + b) * (sinhc A).subst (C (a + b) * c) =
      C a * (sinhc A).subst (C a * c) * (exp A).subst (-(C b * c)) +
        (exp A).subst (C a * c) * (C b * (sinhc A).subst (C b * c)) := by
  have hs : HasSubst c := HasSubst.of_constantCoeff_zero' hc
  have hC : ∀ x : A, (C x : A⟦X⟧).subst c = C x := fun x => subst_C x
  have e := congrArg (subst c) (add_mul_rescale_sinhc a b)
  rw [subst_mul hs, subst_add hs, subst_mul hs, subst_mul hs, subst_mul hs, subst_mul hs] at e
  simp only [rescale_subst _ _ hc, hC] at e
  rw [← neg_mul, ← map_neg]
  exact e

/-- The constant coefficient of `sinhc(c)` is `1`. -/
theorem constantCoeff_sinhc_subst (hc : constantCoeff c = 0) :
    constantCoeff ((sinhc A).subst c) = 1 := by
  have hs : HasSubst c := HasSubst.of_constantCoeff_zero' hc
  have h0 : constantCoeff (sinhc A - 1) = 0 := by
    rw [map_sub, sinhc, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  have h1 : (sinhc A).subst c = 1 + (sinhc A - 1).subst c := by
    rw [subst_sub hs, ← coe_substAlgHom hs, map_one]
    ring
  rw [h1, map_add, map_one]
  have := constantCoeff_subst_eq_zero (R := A) hc (sinhc A - 1) h0
  rw [show constantCoeff ((sinhc A - 1).subst c) = 0 from this, add_zero]

end Subst

section Natural

/-- The series `sinhc` is preserved by change of coefficients. -/
theorem map_sinhc {A A' : Type*} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A']
    (f : A →+* A') : PowerSeries.map f (sinhc A) = sinhc A' := by
  ext n
  rw [coeff_map, sinhc, sinhc, coeff_mk, coeff_mk]
  split_ifs
  · exact f.map_rat_algebraMap _
  · exact map_zero f

theorem constantCoeff_X_mul_map {k A' : Type*} [CommRing k] [CommRing A'] (s : k⟦X⟧)
    (σ : k →+* A') : constantCoeff (X * PowerSeries.map σ s) = 0 := by
  simp

/-- The exponent `X · T · s` under a change of coefficients `ψ` of the polynomial ring. -/
theorem map_cartanArg {k A' : Type*} [CommRing k] [CommRing A'] (ψ : Polynomial k →+* A')
    (s : k⟦X⟧) : PowerSeries.map ψ (cartanArg k s) =
      C (ψ Polynomial.X) * (X * PowerSeries.map (ψ.comp Polynomial.C) s) := by
  rw [cartanArg, map_mul, map_mul, map_X, map_C, PowerSeries.map_comp, RingHom.comp_apply]
  ring

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A' : Type*} [CommRing A'] [Algebra ℚ A']
  (ψ : Polynomial k →+* A') (s : k⟦X⟧)

/-- The series `e^{X T s}` under a change of coefficients `ψ` of the polynomial ring. -/
theorem map_exp_subst_cartanArg :
    PowerSeries.map ψ ((exp (Polynomial k)).subst (cartanArg k s)) =
      (exp A').subst (C (ψ Polynomial.X) * (X * PowerSeries.map (ψ.comp Polynomial.C) s)) := by
  have hs : HasSubst (cartanArg k s) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_cartanArg k s)
  have h := map_subst hs (h := ψ) (exp (Polynomial k))
  rw [map_exp] at h
  rw [← map_cartanArg]
  exact h

/-- The series `e^{-X T s}` under a change of coefficients `ψ` of the polynomial ring. -/
theorem map_exp_subst_neg_cartanArg :
    PowerSeries.map ψ ((exp (Polynomial k)).subst (-cartanArg k s)) =
      (exp A').subst
        (-(C (ψ Polynomial.X) * (X * PowerSeries.map (ψ.comp Polynomial.C) s))) := by
  have hs : HasSubst (-cartanArg k s) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_neg, constantCoeff_cartanArg, neg_zero])
  have h := map_subst hs (h := ψ) (exp (Polynomial k))
  rw [map_exp] at h
  rw [← map_cartanArg, ← map_neg]
  exact h

/-- The series `sinh(X T s) / sinh(X s)` under a change of coefficients `ψ` of the polynomial
ring. -/
theorem map_cartanSeries :
    PowerSeries.map ψ (cartanSeries k s) =
      C (ψ Polynomial.X) *
        (sinhc A').subst (C (ψ Polynomial.X) * (X * PowerSeries.map (ψ.comp Polynomial.C) s)) *
          PowerSeries.map (ψ.comp Polynomial.C) (invOfUnit ((sinhc k).subst (X * s)) 1) := by
  have hs : HasSubst (cartanArg k s) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_cartanArg k s)
  have h := map_subst hs (h := ψ) (sinhc (Polynomial k))
  rw [map_sinhc] at h
  have h' : PowerSeries.map ψ ((sinhc (Polynomial k)).subst (cartanArg k s)) =
      (sinhc A').subst (PowerSeries.map ψ (cartanArg k s)) := h
  rw [← map_cartanArg, cartanSeries, map_mul, map_mul, map_C, h']
  rfl

end Natural

section Addition

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A' : Type*} [CommRing A'] [Algebra ℚ A']
  (ψ₁ ψ₂ ψ : Polynomial k →+* A') (s : k⟦X⟧)

/-- The functional equation `e^{X (T₁ + T₂) s} = e^{X T₁ s} e^{X T₂ s}`: here `ψ` sends the
variable to the sum of its images under `ψ₁` and `ψ₂`, the three maps agreeing on
constants. -/
theorem map_exp_subst_cartanArg_add (h₁ : ψ₁.comp Polynomial.C = ψ.comp Polynomial.C)
    (h₂ : ψ₂.comp Polynomial.C = ψ.comp Polynomial.C)
    (hX : ψ Polynomial.X = ψ₁ Polynomial.X + ψ₂ Polynomial.X) :
    PowerSeries.map ψ ((exp (Polynomial k)).subst (cartanArg k s)) =
      PowerSeries.map ψ₁ ((exp (Polynomial k)).subst (cartanArg k s)) *
        PowerSeries.map ψ₂ ((exp (Polynomial k)).subst (cartanArg k s)) := by
  rw [map_exp_subst_cartanArg, map_exp_subst_cartanArg, map_exp_subst_cartanArg, h₁, h₂, hX]
  exact exp_subst_add_mul _ _ (constantCoeff_X_mul_map s _)

/-- The addition formula `Z(T₁ + T₂) = Z(T₁) e^{-X T₂ s} + e^{X T₁ s} Z(T₂)` for the series
`Z(T) = sinh(X T s) / sinh(X s)`. -/
theorem map_cartanSeries_add (h₁ : ψ₁.comp Polynomial.C = ψ.comp Polynomial.C)
    (h₂ : ψ₂.comp Polynomial.C = ψ.comp Polynomial.C)
    (hX : ψ Polynomial.X = ψ₁ Polynomial.X + ψ₂ Polynomial.X) :
    PowerSeries.map ψ (cartanSeries k s) =
      PowerSeries.map ψ₁ (cartanSeries k s) *
          PowerSeries.map ψ₂ ((exp (Polynomial k)).subst (-cartanArg k s)) +
        PowerSeries.map ψ₁ ((exp (Polynomial k)).subst (cartanArg k s)) *
          PowerSeries.map ψ₂ (cartanSeries k s) := by
  rw [map_cartanSeries, map_cartanSeries, map_cartanSeries, map_exp_subst_cartanArg,
    map_exp_subst_neg_cartanArg, h₁, h₂, hX,
    add_mul_sinhc_subst _ _ (constantCoeff_X_mul_map s _)]
  ring

/-- The series `Z(T) = sinh(X T s) / sinh(X s)` is odd in `T`. -/
theorem map_cartanSeries_neg (h₁ : ψ₁.comp Polynomial.C = ψ.comp Polynomial.C)
    (hX : ψ Polynomial.X = -ψ₁ Polynomial.X) :
    PowerSeries.map ψ (cartanSeries k s) = -PowerSeries.map ψ₁ (cartanSeries k s) := by
  rw [map_cartanSeries, map_cartanSeries, h₁, hX, map_neg, neg_mul (C (ψ₁ Polynomial.X)),
    neg_mul (C (ψ₁ Polynomial.X)), sinhc_subst_neg _ (constantCoeff_X_mul_map s _)]
  ring

/-- Replacing `T` by `-T` in `e^{X T s}` gives `e^{-X T s}`. -/
theorem map_exp_subst_cartanArg_neg (h₁ : ψ₁.comp Polynomial.C = ψ.comp Polynomial.C)
    (hX : ψ Polynomial.X = -ψ₁ Polynomial.X) :
    PowerSeries.map ψ ((exp (Polynomial k)).subst (cartanArg k s)) =
      PowerSeries.map ψ₁ ((exp (Polynomial k)).subst (-cartanArg k s)) := by
  rw [map_exp_subst_cartanArg, map_exp_subst_neg_cartanArg, h₁, hX, map_neg, neg_mul]

end Addition

section Quotient

variable {k : Type*} [CommRing k] [Algebra ℚ k] (s : k⟦X⟧)

/-- The series `Z(T) = sinh(X T s) / sinh(X s)` is the quotient of `e^{X T s} - e^{-X T s}` by
`e^{X s} - e^{-X s}`. -/
theorem map_C_mul_cartanSeries :
    PowerSeries.map Polynomial.C ((exp k).subst (X * s) - (exp k).subst (-(X * s))) *
        cartanSeries k s =
      (exp (Polynomial k)).subst (cartanArg k s) -
        (exp (Polynomial k)).subst (-cartanArg k s) := by
  have hc : constantCoeff (X * PowerSeries.map (Polynomial.C : k →+* Polynomial k) s) = 0 :=
    constantCoeff_X_mul_map s _
  have hc' : constantCoeff (X * s) = 0 := by simp
  have e1 : cartanArg k s =
      C (Polynomial.X : Polynomial k) * (X * PowerSeries.map Polynomial.C s) := by
    rw [cartanArg]
    ring
  have e2 := two_mul_sinhc_subst (Polynomial.X : Polynomial k) hc
  have e3 := two_mul_sinhc_subst (1 : k) hc'
  rw [map_one, one_mul] at e3
  have e4 : (sinhc k).subst (X * s) * invOfUnit ((sinhc k).subst (X * s)) 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_sinhc_subst hc')
  have e5 := congrArg (PowerSeries.map (Polynomial.C : k →+* Polynomial k)) e4
  rw [map_mul, map_one] at e5
  rw [e1, ← e2, ← e3, cartanSeries, ← e1, map_mul, map_mul, map_mul, map_X, map_ofNat]
  rw [e1]
  calc 2 * (X * PowerSeries.map Polynomial.C s *
          PowerSeries.map Polynomial.C ((sinhc k).subst (X * s))) *
        (C Polynomial.X *
            (sinhc (Polynomial k)).subst
              (C (Polynomial.X : Polynomial k) * (X * PowerSeries.map Polynomial.C s)) *
          PowerSeries.map Polynomial.C (invOfUnit ((sinhc k).subst (X * s)) 1))
      = 2 * (C Polynomial.X * (X * PowerSeries.map Polynomial.C s) *
          (sinhc (Polynomial k)).subst
            (C (Polynomial.X : Polynomial k) * (X * PowerSeries.map Polynomial.C s))) *
          (PowerSeries.map Polynomial.C ((sinhc k).subst (X * s)) *
            PowerSeries.map Polynomial.C (invOfUnit ((sinhc k).subst (X * s)) 1)) := by ring
    _ = _ := by rw [e5, mul_one]

end Quotient

section Expansion

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The exponential series is `1 + X` up to a multiple of `X ^ 2`. -/
theorem exists_exp_eq_one_add_X_add : ∃ u : A⟦X⟧, exp A = 1 + X + X ^ 2 * u := by
  have hdvd : (X : A⟦X⟧) ^ 2 ∣ exp A - (1 + X) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rcases m with _ | _ | m
    · simp
    · simp [coeff_exp, coeff_one, coeff_X]
    · omega
  obtain ⟨u, hu⟩ := hdvd
  exact ⟨u, by rw [← hu]; ring⟩

/-- `sinhc(0) = 1`. -/
theorem sinhc_subst_zero : (sinhc A).subst (0 : A⟦X⟧) = 1 := by
  have h := rescale_subst (c := (X : A⟦X⟧)) (sinhc A) 0 (by simp)
  rw [rescale_zero_apply, map_zero, zero_mul] at h
  rw [← h]
  have h1 : constantCoeff (sinhc A) = 1 := by simp [sinhc]
  rw [h1]
  exact subst_C (a := (X : A⟦X⟧)) (1 : A)

end Expansion

end SeriesIdentities

section Evaluation

/-!
## The functional calculus behind `U_h(𝔤)`

For an element `b` of a complete `k⟦X⟧`-algebra and a power series `P` in `X` with coefficients
in `k[T]`, `QuantumGroup.UhB.cartanEval k b P` is the value `P(b)`.  This file transports the
identities of the first part to such values: `P(b)` commutes with
what commutes with `b`, the exponential of a sum of commuting elements is the product of the
exponentials, and the series `Z(T) = sinh(X T s) / sinh(X s)` satisfies
`Z(b₁ + b₂) = Z(b₁) e^{-X s b₂} + e^{X s b₁} Z(b₂)` for commuting `b₁`, `b₂`.
-/

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

section Poly

/-- A polynomial in `b` commutes with everything that commutes with `b`. -/
theorem polyHom_commute {b x : B} (hbx : Commute b x) (p : Polynomial k) :
    Commute (polyHom k b p) x := by
  induction p using Polynomial.induction_on with
  | C c => rw [polyHom_C]; exact Algebra.commutes' _ _
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, polyHom_X]
    exact h.mul_left hbx

/-- If `b x = x (b + a)` for a scalar `a`, then `p(b) x = x p(b + a)` for every polynomial. -/
theorem polyHom_mul_of_shift {b x : B} {a : k}
    (hbx : b * x = x * (b + algebraMap k⟦X⟧ B (C a))) (p : Polynomial k) :
    polyHom k b p * x = x * polyHom k (b + algebraMap k⟦X⟧ B (C a)) p := by
  induction p using Polynomial.induction_on with
  | C c => rw [polyHom_C, polyHom_C]; exact Algebra.commutes _ _
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial n c h =>
    have e1 : ∀ b' : B, polyHom k b' (Polynomial.C c * Polynomial.X ^ (n + 1)) =
        polyHom k b' (Polynomial.C c * Polynomial.X ^ n) * b' := fun b' => by
      rw [pow_succ, ← mul_assoc, map_mul, polyHom_X]
    rw [e1, e1, mul_assoc, hbx, ← mul_assoc, h, mul_assoc]

/-- Evaluation at a scalar. -/
theorem polyHom_algebraMap (a : k) :
    polyHom k (algebraMap k⟦X⟧ B (C a)) =
      ((algebraMap k⟦X⟧ B).comp C).comp (Polynomial.evalRingHom a) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp

/-- Evaluation at `-b` is evaluation at `b` after the substitution `T ↦ -T`. -/
theorem polyHom_neg (b : B) :
    polyHom k (-b) = (polyHom k b).comp (Polynomial.compRingHom (-Polynomial.X)) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp

/-- Evaluation of polynomials in two variables with coefficients in `k` at two commuting
elements of a `k⟦X⟧`-algebra: the inner variable goes to `b₁` and the outer one to `b₂`. -/
noncomputable def polyHom₂ (b₁ b₂ : B) (hb : Commute b₁ b₂) :
    Polynomial (Polynomial k) →+* B :=
  Polynomial.eval₂RingHom' (polyHom k b₁) b₂ (polyHom_commute hb)

theorem polyHom₂_comp_C (b₁ b₂ : B) (hb : Commute b₁ b₂) :
    (polyHom₂ b₁ b₂ hb).comp Polynomial.C = polyHom k b₁ := by
  ext p
  · simp [polyHom₂]
  · simp [polyHom₂]

theorem polyHom₂_comp_map (b₁ b₂ : B) (hb : Commute b₁ b₂) :
    (polyHom₂ b₁ b₂ hb).comp (Polynomial.mapRingHom Polynomial.C) = polyHom k b₂ := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [polyHom₂]
  · simp [polyHom₂]

theorem polyHom₂_comp_add (b₁ b₂ : B) (hb : Commute b₁ b₂) :
    (polyHom₂ b₁ b₂ hb).comp (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
      (Polynomial.C Polynomial.X + Polynomial.X)) = polyHom k (b₁ + b₂) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [polyHom₂]
  · simp [polyHom₂]

/-- Evaluation of a polynomial at an element of the opposite algebra. -/
theorem polyHom_op (b : B) (p : Polynomial k) :
    polyHom k (MulOpposite.op b) p = MulOpposite.op (polyHom k b p) := by
  have key : polyHom k (MulOpposite.op b) =
      (polyHom k b).toOpposite (fun x y => (Commute.all x y).map (polyHom k b)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · rw [polyHom_C, RingHom.toOpposite_apply, Function.comp_apply, polyHom_C,
        MulOpposite.algebraMap_apply]
    · rw [polyHom_X, RingHom.toOpposite_apply, Function.comp_apply, polyHom_X]
  rw [key, RingHom.toOpposite_apply, Function.comp_apply]

end Poly

section Series

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

theorem cartanEval_apply (b : B) (P : (Polynomial k)⟦X⟧) :
    cartanEval k b P = Hadic.hsum (X : k⟦X⟧) (fun n => polyHom k b (coeff n P)) :=
  rfl

/-- The value `P(b)` commutes with everything that commutes with `b`. -/
theorem cartanEval_commute {b x : B} (hbx : Commute b x) (P : (Polynomial k)⟦X⟧) :
    Commute (cartanEval k b P) x := by
  change cartanEval k b P * x = x * cartanEval k b P
  rw [cartanEval_apply, Hadic.hsum_mul, Hadic.mul_hsum]
  exact Hadic.hsum_congr _ fun n => (polyHom_commute hbx _).eq

/-- If `b x = x (b + a)` for a scalar `a`, then `P(b) x = x P(b + a)`. -/
theorem cartanEval_mul_of_shift {b x : B} {a : k}
    (hbx : b * x = x * (b + algebraMap k⟦X⟧ B (C a))) (P : (Polynomial k)⟦X⟧) :
    cartanEval k b P * x = x * cartanEval k (b + algebraMap k⟦X⟧ B (C a)) P := by
  rw [cartanEval_apply, cartanEval_apply, Hadic.hsum_mul, Hadic.mul_hsum]
  exact Hadic.hsum_congr _ fun n => polyHom_mul_of_shift hbx _

/-- A series with constant polynomial coefficients takes the same value everywhere. -/
theorem cartanEval_map_C (b : B) (r : k⟦X⟧) :
    cartanEval k b (PowerSeries.map Polynomial.C r) = algebraMap k⟦X⟧ B r :=
  Hadic.seriesEval_map_algebraMap (A := Polynomial k) (polyHom k b) (fun c => polyHom_C b c) r

/-- The value of a series at a scalar. -/
theorem cartanEval_algebraMap (a : k) (P : (Polynomial k)⟦X⟧) :
    cartanEval k (algebraMap k⟦X⟧ B (C a)) P =
      algebraMap k⟦X⟧ B (PowerSeries.map (Polynomial.evalRingHom a) P) := by
  rw [cartanEval, polyHom_algebraMap, ← Hadic.seriesEval_map]
  have h := Hadic.seriesEval_map_algebraMap (A := k) ((algebraMap k⟦X⟧ B).comp C)
    (fun c => rfl) (PowerSeries.map (Polynomial.evalRingHom a) P)
  rwa [Algebra.algebraMap_self, PowerSeries.map_id] at h

/-- The value at `-b` is the value at `b` of the series with `T` replaced by `-T`. -/
theorem cartanEval_neg (b : B) (P : (Polynomial k)⟦X⟧) :
    cartanEval k (-b) P =
      cartanEval k b (PowerSeries.map (Polynomial.compRingHom (-Polynomial.X)) P) := by
  rw [cartanEval, polyHom_neg, ← Hadic.seriesEval_map, cartanEval]

theorem seriesEval_polyHom₂_map_C (b₁ b₂ : B) (hb : Commute b₁ b₂) (P : (Polynomial k)⟦X⟧) :
    Hadic.seriesEval (X : k⟦X⟧) (polyHom₂ b₁ b₂ hb) (PowerSeries.map Polynomial.C P) =
      cartanEval k b₁ P := by
  rw [Hadic.seriesEval_map, polyHom₂_comp_C, cartanEval]

theorem seriesEval_polyHom₂_map_map (b₁ b₂ : B) (hb : Commute b₁ b₂)
    (P : (Polynomial k)⟦X⟧) :
    Hadic.seriesEval (X : k⟦X⟧) (polyHom₂ b₁ b₂ hb)
      (PowerSeries.map (Polynomial.mapRingHom Polynomial.C) P) = cartanEval k b₂ P := by
  rw [Hadic.seriesEval_map, polyHom₂_comp_map, cartanEval]

theorem seriesEval_polyHom₂_map_add (b₁ b₂ : B) (hb : Commute b₁ b₂)
    (P : (Polynomial k)⟦X⟧) :
    Hadic.seriesEval (X : k⟦X⟧) (polyHom₂ b₁ b₂ hb)
      (PowerSeries.map (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X)) P) = cartanEval k (b₁ + b₂) P := by
  rw [Hadic.seriesEval_map, polyHom₂_comp_add, cartanEval]

/-- Evaluation of a series at an element of the opposite algebra. -/
theorem cartanEval_op (b : B) (P : (Polynomial k)⟦X⟧) :
    cartanEval k (MulOpposite.op b) P = MulOpposite.op (cartanEval k b P) := by
  have key : cartanEval k (MulOpposite.op b) =
      (cartanEval k b).toOpposite (fun x y => (Commute.all x y).map (cartanEval k b)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ (Hadic.seriesEval_X _ _) ?_
      fun p => ?_
    · rw [RingHom.toOpposite_apply, Function.comp_apply, cartanEval, Hadic.seriesEval_X,
        MulOpposite.op_smul, MulOpposite.op_one]
    · rw [RingHom.toOpposite_apply, Function.comp_apply, cartanEval, Hadic.seriesEval_C,
        cartanEval, Hadic.seriesEval_C, polyHom_op]
  rw [key, RingHom.toOpposite_apply, Function.comp_apply]

end Series

section Exp

variable [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (s : k⟦X⟧)

/-- `e^{X s (b₁ + b₂)} = e^{X s b₁} e^{X s b₂}` for commuting elements of a complete algebra. -/
theorem cartanEval_add_exp {b₁ b₂ : B} (hb : Commute b₁ b₂) :
    cartanEval k (b₁ + b₂) ((exp (Polynomial k)).subst (cartanArg k s)) =
      cartanEval k b₁ ((exp (Polynomial k)).subst (cartanArg k s)) *
        cartanEval k b₂ ((exp (Polynomial k)).subst (cartanArg k s)) := by
  rw [← seriesEval_polyHom₂_map_add b₁ b₂ hb, ← seriesEval_polyHom₂_map_C b₁ b₂ hb,
    ← seriesEval_polyHom₂_map_map b₁ b₂ hb, ← map_mul]
  congr 1
  refine map_exp_subst_cartanArg_add _ _ _ s ?_ ?_ ?_
  · ext c
    simp
  · ext c
    simp
  · simp

/-- The addition formula `Z(b₁ + b₂) = Z(b₁) e^{-X s b₂} + e^{X s b₁} Z(b₂)` for commuting
elements of a complete algebra, where `Z(T) = sinh(X T s) / sinh(X s)`. -/
theorem cartanEval_add_cartanSeries {b₁ b₂ : B} (hb : Commute b₁ b₂) :
    cartanEval k (b₁ + b₂) (cartanSeries k s) =
      cartanEval k b₁ (cartanSeries k s) *
          cartanEval k b₂ ((exp (Polynomial k)).subst (-cartanArg k s)) +
        cartanEval k b₁ ((exp (Polynomial k)).subst (cartanArg k s)) *
          cartanEval k b₂ (cartanSeries k s) := by
  rw [← seriesEval_polyHom₂_map_add b₁ b₂ hb, ← seriesEval_polyHom₂_map_C b₁ b₂ hb,
    ← seriesEval_polyHom₂_map_map b₁ b₂ hb, ← seriesEval_polyHom₂_map_C b₁ b₂ hb,
    ← seriesEval_polyHom₂_map_map b₁ b₂ hb, ← map_mul, ← map_mul, ← map_add]
  congr 1
  refine map_cartanSeries_add _ _ _ s ?_ ?_ ?_
  · ext c
    simp
  · ext c
    simp
  · simp

/-- The series `Z(T) = sinh(X T s) / sinh(X s)` is odd. -/
theorem cartanEval_neg_cartanSeries (b : B) :
    cartanEval k (-b) (cartanSeries k s) = -cartanEval k b (cartanSeries k s) := by
  rw [cartanEval_neg, ← map_neg]
  congr 1
  have h := map_cartanSeries_neg (RingHom.id (Polynomial k))
    (Polynomial.compRingHom (-Polynomial.X)) s (by ext c; simp) (by simp)
  rwa [PowerSeries.map_id] at h

/-- `e^{X s (-b)} = e^{-X s b}`. -/
theorem cartanEval_neg_exp (b : B) :
    cartanEval k (-b) ((exp (Polynomial k)).subst (cartanArg k s)) =
      cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s)) := by
  rw [cartanEval_neg]
  congr 1
  have h := map_exp_subst_cartanArg_neg (RingHom.id (Polynomial k))
    (Polynomial.compRingHom (-Polynomial.X)) s (by ext c; simp) (by simp)
  rwa [PowerSeries.map_id] at h

/-- `e^{X s b} e^{-X s b} = 1`. -/
theorem cartanEval_exp_mul_neg (b : B) :
    cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s)) *
      cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s)) = 1 := by
  rw [← map_mul, exp_subst_mul_neg (constantCoeff_cartanArg k s), map_one]

/-- The value of `e^{X T s}` at a scalar `a` is the scalar `e^{X a s}`. -/
theorem cartanEval_algebraMap_exp (a : k) :
    cartanEval k (algebraMap k⟦X⟧ B (C a)) ((exp (Polynomial k)).subst (cartanArg k s)) =
      algebraMap k⟦X⟧ B ((exp k).subst (C a * (X * s))) := by
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  rw [cartanEval_algebraMap, map_exp_subst_cartanArg, h, PowerSeries.map_id]
  simp

/-- The value of `Z(T) = sinh(X T s) / sinh(X s)` at `0` is `0`. -/
theorem cartanEval_zero_cartanSeries :
    cartanEval k (0 : B) (cartanSeries k s) = 0 := by
  rw [cartanSeries, map_mul, map_mul, cartanEval, Hadic.seriesEval_C, polyHom_X, zero_mul,
    zero_mul]

/-- `(e^{X s} - e^{-X s}) Z(b) = e^{X s b} - e^{-X s b}` for the series
`Z(T) = sinh(X T s) / sinh(X s)`. -/
theorem smul_cartanEval_cartanSeries (b : B) :
    ((exp k).subst (X * s) - (exp k).subst (-(X * s))) • cartanEval k b (cartanSeries k s) =
      cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s)) -
        cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s)) := by
  rw [Algebra.smul_def, ← cartanEval_map_C b, ← map_mul, map_C_mul_cartanSeries, map_sub]

end Exp

end Evaluation

section CartanPart

/-!
## Relations in `U_h(𝔤)` involving `K_i`

The elements `K_i = e^{d_i t h H_i}` of `QuantumGroup.UhB k C t` commute with the `H_j` and with
each other, and satisfy `K_i E_j = q_i^{a_ij} E_j K_i` and `K_i F_j = q_i^{-a_ij} F_j K_i`,
where `q_i = q ^ d_i`.  The relation between `E_i` and `F_i` takes its usual form
`(q_i - q_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`.  The integer powers of the unit `q = e^{t h}`
are the series `e^{m t h}`.
-/

section Q

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- `e^{0} = 1`. -/
theorem exp_subst_zero : (exp k).subst (0 : k⟦X⟧) = 1 := by
  have h := rescale_subst (c := (X : k⟦X⟧)) (exp k) 0 (by simp)
  rw [rescale_zero_apply, constantCoeff_exp, map_zero, zero_mul] at h
  rw [← h]
  exact subst_C (a := (X : k⟦X⟧)) (1 : k)

theorem q_val : ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) = (exp k).subst (X * t) :=
  rfl

theorem q_inv_val : (((q k t)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = (exp k).subst (-(X * t)) :=
  rfl

/-- The integer powers of `q = e^{X t}` are the series `e^{m X t}`. -/
theorem q_zpow_val (m : ℤ) :
    ((q k t ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) = (exp k).subst (C (m : k) * (X * t)) := by
  have hc : constantCoeff (X * t) = 0 := by simp
  induction m using Int.induction_on with
  | zero => simp [exp_subst_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, q_val, Int.cast_add, Int.cast_one,
      exp_subst_add_mul _ _ hc, map_one, one_mul]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, q_inv_val, Int.cast_sub, Int.cast_one, sub_eq_add_neg,
      exp_subst_add_mul _ _ hc, map_neg, map_one, neg_one_mul]

/-- The powers of `q ^ n` are the series `e^{m X (n t)}`. -/
theorem q_pow_zpow_val (n : ℕ) (m : ℤ) :
    (((q k t ^ n) ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) = (exp k).subst (C (m : k) * (X * (n • t))) := by
  rw [← zpow_natCast, ← zpow_mul, q_zpow_val]
  congr 1
  rw [Int.cast_mul, Int.cast_natCast, map_mul, nsmul_eq_mul, map_natCast]
  ring

theorem q_pow_val (n : ℕ) :
    ((q k t ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) = (exp k).subst (X * (n • t)) := by
  have h := q_pow_zpow_val k t n 1
  rwa [zpow_one, Int.cast_one, map_one, one_mul] at h

theorem q_pow_inv_val (n : ℕ) :
    (((q k t ^ n)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = (exp k).subst (-(X * (n • t))) := by
  have h := q_pow_zpow_val k t n (-1)
  rwa [zpow_neg_one, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul] at h

/-- The unit `q = e^{t h}` has constant coefficient `1`. -/
theorem q_coeff_zero : coeff 0 (q k t : k⟦X⟧) = 1 := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add k
  have hs : HasSubst (X * t : k⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [q_val, hu, subst_add hs, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs,
    ← coe_substAlgHom hs, map_one, coe_substAlgHom hs]
  simp [mul_pow, mul_assoc]

/-- The coefficient of `h` in the unit `q = e^{t h}` is the constant coefficient of `t`. -/
theorem q_coeff_one : coeff 1 (q k t : k⟦X⟧) = constantCoeff t := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add k
  have hs : HasSubst (X * t : k⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [q_val, hu, subst_add hs, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs,
    ← coe_substAlgHom hs, map_one, coe_substAlgHom hs]
  have h2 : (X * t : k⟦X⟧) ^ 2 * subst (X * t) u = X ^ 2 * (t ^ 2 * subst (X * t) u) := by ring
  rw [h2, map_add, map_add, coeff_X_pow_mul', if_neg (by decide), coeff_one, if_neg (by decide),
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  simp

/-- `e^{(-t) h} = (e^{t h})⁻¹`. -/
theorem q_neg_eq : q k (-t) = (q k t)⁻¹ := by
  ext1
  rw [q_inv_val, q_val, mul_neg]

/-- `e^{(n t) h} = (e^{t h})^n`. -/
theorem q_nsmul_eq (n : ℕ) : q k (n • t) = q k t ^ n := by
  ext1
  rw [q_pow_val, q_val]

end Q

section Shift

variable {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (s : k⟦X⟧)

/-- If `[b, x] = a x` for an integer `a`, then `e^{X s b} x = e^{a X s} x e^{X s b}`. -/
theorem cartanEval_exp_mul_of_sub_eq_zsmul {b x : B} {a : ℤ} (hbx : b * x - x * b = a • x) :
    cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s)) * x =
      (exp k).subst (C (a : k) * (X * s)) •
        (x * cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s))) := by
  have hbx' : b * x = x * (b + algebraMap k⟦X⟧ B (C (a : k))) := by
    rw [mul_add, map_intCast, map_intCast, ← zsmul_eq_mul', ← hbx]
    abel
  rw [cartanEval_mul_of_shift hbx',
    cartanEval_add_exp s (Algebra.commutes' (C (a : k)) b).symm, cartanEval_algebraMap_exp,
    Algebra.smul_def, ← mul_assoc, ← mul_assoc, Algebra.commutes _ (x * _)]

/-- If `[b, x] = a x` for an integer `a`, then `e^{-X s b} x = e^{-a X s} x e^{-X s b}`. -/
theorem cartanEval_exp_neg_mul_of_sub_eq_zsmul {b x : B} {a : ℤ}
    (hbx : b * x - x * b = a • x) :
    cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s)) * x =
      (exp k).subst (C ((-a : ℤ) : k) * (X * s)) •
        (x * cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s))) := by
  have h : -b * x - x * -b = (-a) • x := by
    rw [neg_mul, mul_neg, neg_smul, ← hbx]
    abel
  have h2 := cartanEval_exp_mul_of_sub_eq_zsmul s h
  rwa [cartanEval_neg_exp] at h2

end Shift

section K

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- `K_i` is the value of the exponential series at `H_i`. -/
theorem K_eq_cartanEval (i : I) : (K k C t i : UhB k C t) =
    cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • t))) := by
  rw [K_val, cartan_eq_cartanEval]

/-- `K_i⁻¹` is the value of the inverse exponential series at `H_i`. -/
theorem K_inv_eq_cartanEval (i : I) : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
    cartanEval k (H k C t i) ((exp (Polynomial k)).subst (-cartanArg k (C.d i • t))) := by
  rw [K_inv_val, cartan_eq_cartanEval]

/-- `K_i` commutes with `H_j`. -/
theorem K_commute_H (i j : I) : Commute (K k C t i : UhB k C t) (H k C t j) := by
  rw [K_eq_cartanEval]
  exact cartanEval_commute (H_mul_H k C t i j) _

/-- `K_i` commutes with `K_j`. -/
theorem K_commute_K (i j : I) : Commute (K k C t i : UhB k C t) (K k C t j) := by
  rw [K_eq_cartanEval k C t j]
  exact (cartanEval_commute (K_commute_H k C t i j).symm _).symm

/-- `K_i E_j = q_i^{a_ij} E_j K_i`. -/
theorem K_mul_E (i j : I) : (K k C t i : UhB k C t) * E k C t j =
    (((q k t ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * K k C t i) := by
  rw [K_eq_cartanEval, q_pow_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul _ (H_mul_E_sub k C t i j)

/-- `K_i F_j = q_i^{-a_ij} F_j K_i`. -/
theorem K_mul_F (i j : I) : (K k C t i : UhB k C t) * F k C t j =
    (((q k t ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * K k C t i) := by
  rw [K_eq_cartanEval, q_pow_zpow_val]
  refine cartanEval_exp_mul_of_sub_eq_zsmul _ ?_
  rw [H_mul_F_sub, neg_smul]

/-- `K_i⁻¹ E_j = q_i^{-a_ij} E_j K_i⁻¹`. -/
theorem K_inv_mul_E (i j : I) : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t j =
    (((q k t ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (E k C t j * ((K k C t i)⁻¹ : (UhB k C t)ˣ)) := by
  rw [K_inv_eq_cartanEval, q_pow_zpow_val]
  exact cartanEval_exp_neg_mul_of_sub_eq_zsmul _ (H_mul_E_sub k C t i j)

/-- `K_i⁻¹ F_j = q_i^{a_ij} F_j K_i⁻¹`. -/
theorem K_inv_mul_F (i j : I) : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t j =
    (((q k t ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t j * ((K k C t i)⁻¹ : (UhB k C t)ˣ)) := by
  rw [K_inv_eq_cartanEval, q_pow_zpow_val]
  have h : H k C t i * F k C t j - F k C t j * H k C t i = (-C.cartan i j) • F k C t j := by
    rw [H_mul_F_sub, neg_smul]
  have h2 := cartanEval_exp_neg_mul_of_sub_eq_zsmul (C.d i • t) h
  rwa [neg_neg] at h2

/-- The relation between `E_i` and `F_i` in its usual form:
`(q_i - q_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`. -/
theorem smul_E_mul_F_sub (i : I) :
    (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C t i * F k C t i - F k C t i * E k C t i) =
      (K k C t i : UhB k C t) - (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [E_mul_F_sub, cartan_eq_cartanEval, q_pow_val, q_pow_inv_val, K_eq_cartanEval,
    K_inv_eq_cartanEval]
  exact smul_cartanEval_cartanSeries _ _

end K

end CartanPart

section TensorSquare

/-!
## The coproduct of `U_h(𝔤)` on generators

In the tensor square of `QuantumGroup.UhB k C t` over `k⟦X⟧` the elements

* `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i`

satisfy the relations between the `H`s, between `H`s and `E`s or `F`s, between `E_i` and `F_j`
for `i ≠ j`, and the quantum Serre relations; the commutator of the first two for the same
index is `[E_i, F_i] ⊗ K_i⁻¹ + K_i ⊗ [E_i, F_i]`.  After mapping to a complete algebra this
commutator is the value of the series `sinh(X T d_i t) / sinh(X d_i t)` at the image of
`H_i ⊗ 1 + 1 ⊗ H_i`, so that all defining relators of `U_h(𝔤)` vanish on the images
(`QuantumGroup.UhB.preEval_eq_zero_of_tensor`).  This is the input of the universal property
for the coproduct.

The last section does the same for the antipode: the elements `-K_i⁻¹ E_i`, `-F_i K_i`, `-H_i`
satisfy the defining relations in the opposite algebra
(`QuantumGroup.UhB.preEval_eq_zero_of_antipode`).
-/

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The element `E_i ⊗ 1 + K_i ⊗ E_i` of the tensor square of `U_h(𝔤)`. -/
noncomputable def tensE (i : I) : UhB k C t ⊗[k⟦X⟧] UhB k C t :=
  E k C t i ⊗ₜ[k⟦X⟧] 1 + (K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i

/-- The element `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of the tensor square of `U_h(𝔤)`. -/
noncomputable def tensF (i : I) : UhB k C t ⊗[k⟦X⟧] UhB k C t :=
  F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) + 1 ⊗ₜ[k⟦X⟧] F k C t i

/-- The element `H_i ⊗ 1 + 1 ⊗ H_i` of the tensor square of `U_h(𝔤)`. -/
noncomputable def tensH (i : I) : UhB k C t ⊗[k⟦X⟧] UhB k C t :=
  H k C t i ⊗ₜ[k⟦X⟧] 1 + 1 ⊗ₜ[k⟦X⟧] H k C t i

theorem tensH_mul_tensH (i j : I) :
    tensH k C t i * tensH k C t j = tensH k C t j * tensH k C t i := by
  simp only [tensH, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    H_mul_H k C t i j]
  abel

theorem tensH_mul_tensE_sub (i j : I) :
    tensH k C t i * tensE k C t j - tensE k C t j * tensH k C t i =
      C.cartan i j • tensE k C t j := by
  have h1 : H k C t i * E k C t j = E k C t j * H k C t i + C.cartan i j • E k C t j := by
    rw [← H_mul_E_sub]; abel
  have h2 : H k C t i * (K k C t j : UhB k C t) = K k C t j * H k C t i :=
    (K_commute_H k C t j i).eq.symm
  simp only [tensH, tensE, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

theorem tensH_mul_tensF_sub (i j : I) :
    tensH k C t i * tensF k C t j - tensF k C t j * tensH k C t i =
      -(C.cartan i j • tensF k C t j) := by
  have h1 : H k C t i * F k C t j = F k C t j * H k C t i - C.cartan i j • F k C t j := by
    rw [sub_eq_add_neg, ← H_mul_F_sub]; abel
  have h2 : H k C t i * (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      ((K k C t j)⁻¹ : (UhB k C t)ˣ) * H k C t i :=
    ((K_commute_H k C t j i).units_inv_left).eq.symm
  simp only [tensH, tensF, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h1, h2, smul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-- The commutator of the images of `E_i` and `F_i` in the tensor square. -/
theorem tensE_mul_tensF_sub (i : I) :
    tensE k C t i * tensF k C t i - tensF k C t i * tensE k C t i =
      (E k C t i * F k C t i - F k C t i * E k C t i) ⊗ₜ[k⟦X⟧]
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        (K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] (E k C t i * F k C t i - F k C t i * E k C t i) := by
  have h3 : ((K k C t i : UhB k C t) * F k C t i) ⊗ₜ[k⟦X⟧]
        (E k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) =
      (F k C t i * (K k C t i : UhB k C t)) ⊗ₜ[k⟦X⟧]
        ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
    rw [K_mul_F, K_inv_mul_E, TensorProduct.smul_tmul]
  simp only [tensE, tensF, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h3, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- The powers `q_i^{a_ij}` are symmetric in `i` and `j`. -/
theorem q_pow_cartan_symm (i j : I) :
    (q k t ^ C.d i) ^ C.cartan i j = (q k t ^ C.d j) ^ C.cartan j i := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, C.symm i j]

theorem tensE_mul_tensF_of_ne {i j : I} (hij : i ≠ j) :
    tensE k C t i * tensF k C t j = tensF k C t j * tensE k C t i := by
  have h3 : ((K k C t i : UhB k C t) * F k C t j) ⊗ₜ[k⟦X⟧]
        (E k C t i * (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) =
      (F k C t j * (K k C t i : UhB k C t)) ⊗ₜ[k⟦X⟧]
        ((((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
    rw [K_mul_F, K_inv_mul_E, TensorProduct.smul_tmul, zpow_neg, zpow_neg,
      q_pow_cartan_symm k C t i j]
  simp only [tensE, tensF, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h3, E_mul_F_of_ne k C t hij]
  abel

/-- For `i ≠ j` the exponent of the quantum Serre relation is `-a i j + 1`. -/
theorem serreExp_eq_succ {i j : I} (hij : i ≠ j) :
    ∃ m : ℕ, C.serreExp i j = m + 1 ∧ (m : ℤ) = -C.cartan i j := by
  have h := C.cartan_nonpos i j hij
  refine ⟨(-C.cartan i j).toNat, ?_, Int.toNat_of_nonneg (neg_nonneg.mpr h)⟩
  unfold CartanDatum.serreExp
  omega

/-- The images of the `E_i` in the tensor square satisfy the quantum Serre relations. -/
theorem qSerre_tensE {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (tensE k C t i) (tensE k C t j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq_succ C hij
  have hS := qSerre_E k C t hij
  rw [hm] at hS ⊢
  have hxy : ((K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i) * (E k C t i ⊗ₜ[k⟦X⟧] 1) =
      (((q k t ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t i ⊗ₜ[k⟦X⟧] 1) * ((K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      C.cartan_diag, TensorProduct.smul_tmul', mul_one, one_mul]
  have hxw : ((K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i) * (E k C t j ⊗ₜ[k⟦X⟧] 1) =
      (((q k t ^ C.d i) ^ (-(m : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t j ⊗ₜ[k⟦X⟧] 1) * ((K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      hm', neg_neg, TensorProduct.smul_tmul', mul_one, one_mul]
  have hyz : (E k C t i ⊗ₜ[k⟦X⟧] 1) * ((K k C t j : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t j) =
      (((q k t ^ C.d i) ^ (m : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (((K k C t j : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t j) * (E k C t i ⊗ₜ[k⟦X⟧] 1)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      ← q_pow_cartan_symm k C t i j, TensorProduct.smul_tmul', smul_smul, ← Units.val_mul,
      ← zpow_add, hm', neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_one, one_mul]
  unfold tensE
  rw [add_comm (E k C t i ⊗ₜ[k⟦X⟧] 1), add_comm (E k C t j ⊗ₜ[k⟦X⟧] 1),
    qSerre_add_add (q k t ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k⟦X⟧ (q k t ^ C.d i) (m + 1) ((K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i)
      ((K k C t j : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t j) = 0 := by
    have e1 : ∀ l : I, (K k C t l : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t l =
        (Algebra.TensorProduct.includeRight :
            UhB k C t →ₐ[k⟦X⟧] UhB k C t ⊗[k⟦X⟧] UhB k C t) (E k C t l) *
          ((K k C t l : UhB k C t) ⊗ₜ[k⟦X⟧] (1 : UhB k C t)) := fun l => by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1 i, e1 j]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, (K_commute_K k C t i j).eq]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k⟦X⟧ (q k t ^ C.d i) (m + 1) (E k C t i ⊗ₜ[k⟦X⟧] (1 : UhB k C t))
      (E k C t j ⊗ₜ[k⟦X⟧] (1 : UhB k C t)) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeLeft :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t ⊗[k⟦X⟧] UhB k C t) (q k t ^ C.d i) (m + 1) (E k C t i)
      (E k C t j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

/-- The images of the `F_i` in the tensor square satisfy the quantum Serre relations. -/
theorem qSerre_tensF {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (tensF k C t i) (tensF k C t j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq_succ C hij
  have hS := qSerre_F k C t hij
  rw [hm] at hS ⊢
  have hxy : (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t i) =
      (((q k t ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t i) *
          (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_inv_mul_F,
      C.cartan_diag, TensorProduct.tmul_smul, mul_one, one_mul]
  have hxw : (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t j) =
      (((q k t ^ C.d i) ^ (-(m : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t j) *
          (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_inv_mul_F,
      hm', neg_neg, TensorProduct.tmul_smul, mul_one, one_mul]
  have hyz : ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t i) *
        (F k C t j ⊗ₜ[k⟦X⟧] (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) =
      (((q k t ^ C.d i) ^ (m : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((F k C t j ⊗ₜ[k⟦X⟧] (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
          ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_inv_mul_F,
      ← q_pow_cartan_symm k C t i j, TensorProduct.tmul_smul, smul_smul, ← Units.val_mul,
      ← zpow_add, hm', neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_one, one_mul]
  unfold tensF
  rw [qSerre_add_add (q k t ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k⟦X⟧ (q k t ^ C.d i) (m + 1)
      (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (F k C t j ⊗ₜ[k⟦X⟧] (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) = 0 := by
    have e1 : ∀ l : I, F k C t l ⊗ₜ[k⟦X⟧] (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        (Algebra.TensorProduct.includeLeft :
            UhB k C t →ₐ[k⟦X⟧] UhB k C t ⊗[k⟦X⟧] UhB k C t) (F k C t l) *
          ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := fun l => by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1 i, e1 j]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ((K_commute_K k C t i j).units_inv_left.units_inv_right).eq]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k⟦X⟧ (q k t ^ C.d i) (m + 1) ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t i)
      ((1 : UhB k C t) ⊗ₜ[k⟦X⟧] F k C t j) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeRight :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t ⊗[k⟦X⟧] UhB k C t) (q k t ^ C.d i) (m + 1) (F k C t i)
      (F k C t j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

variable {k C t}

/-- The elements `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the
tensor square of `U_h(𝔤)`, mapped to a complete algebra by an algebra map, satisfy the
defining relations of `U_h(𝔤)`: every relator vanishes on them. -/
theorem preEval_eq_zero_of_tensor {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (Φ : UhB k C t ⊗[k⟦X⟧] UhB k C t →ₐ[k⟦X⟧] B) (e f h : I → B)
    (he : ∀ i, e i = Φ (tensE k C t i)) (hf : ∀ i, f i = Φ (tensF k C t i))
    (hh : ∀ i, h i = Φ (tensH k C t i)) : ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
  refine preEval_eq_zero_of_relations e f h ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [hh, hh, ← map_mul, ← map_mul, tensH_mul_tensH]
  · intro i j
    rw [hh, he, ← map_mul, ← map_mul, ← map_sub, tensH_mul_tensE_sub, map_zsmul]
  · intro i j
    rw [hh, hf, ← map_mul, ← map_mul, ← map_sub, tensH_mul_tensF_sub, map_neg, map_zsmul]
  · intro i
    have hc : Commute (Φ (H k C t i ⊗ₜ[k⟦X⟧] 1)) (Φ (1 ⊗ₜ[k⟦X⟧] H k C t i)) := by
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have m1 := fun P => map_cartan (Φ.comp (Algebra.TensorProduct.includeLeft :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t ⊗[k⟦X⟧] UhB k C t)) i P
    have m2 := fun P => map_cartan (Φ.comp (Algebra.TensorProduct.includeRight :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t ⊗[k⟦X⟧] UhB k C t)) i P
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] at m1 m2
    have hH : h i = Φ (H k C t i ⊗ₜ[k⟦X⟧] 1) + Φ (1 ⊗ₜ[k⟦X⟧] H k C t i) := by
      rw [hh, tensH, map_add]
    have L : e i * f i - f i * e i =
        Φ ((E k C t i * F k C t i - F k C t i * E k C t i) ⊗ₜ[k⟦X⟧]
            (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) +
          Φ ((K k C t i : UhB k C t) ⊗ₜ[k⟦X⟧]
            (E k C t i * F k C t i - F k C t i * E k C t i)) := by
      rw [he, hf, ← map_mul, ← map_mul, ← map_sub, tensE_mul_tensF_sub, map_add]
    rw [L, hH, cartanEval_add_cartanSeries _ hc, ← m1, ← m1, ← m2, ← m2, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_one, one_mul, ← K_val, ← K_inv_val, ← E_mul_F_sub]
  · intro i j hij
    rw [he, hf, ← map_mul, ← map_mul, tensE_mul_tensF_of_ne k C t hij]
  · intro i j hij
    rw [he, he, ← map_qSerre, qSerre_tensE k C t hij, map_zero]
  · intro i j hij
    rw [hf, hf, ← map_qSerre, qSerre_tensF k C t hij, map_zero]

section Antipode

open MulOpposite

/-- `K_i⁻¹ E_i F_i K_i = E_i F_i`. -/
theorem K_inv_mul_E_mul_F_mul_K (i : I) :
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i * (F k C t i * (K k C t i : UhB k C t)) =
      E k C t i * F k C t i := by
  rw [K_inv_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc _ (F k C t i), K_inv_mul_F,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, Units.inv_mul, mul_one,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- For units `c i` of `k⟦X⟧`, the elements `-c_i K_i⁻¹ E_i`, `-c_i⁻¹ F_i K_i`, `-H_i` satisfy
the defining relations of `U_h(𝔤)` in the opposite algebra.  For `c = 1` these are the values
of the antipode on the generators. -/
theorem preEval_eq_zero_of_antipode (c : I → (k⟦X⟧)ˣ) (e f h : I → (UhB k C t)ᵐᵒᵖ)
    (he : ∀ i, e i = op (-((c i : k⟦X⟧) •
      ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))))
    (hf : ∀ i, f i = op (-((((c i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t i * (K k C t i : UhB k C t)))))
    (hh : ∀ i, h i = op (-H k C t i)) :
    ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
  obtain rfl : e = fun i => op (-((c i : k⟦X⟧) •
      ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))) := funext he
  obtain rfl : f = fun i => op (-((((c i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t i * (K k C t i : UhB k C t)))) := funext hf
  obtain rfl : h = fun i => op (-H k C t i) := funext hh
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · rw [← op_mul, ← op_mul, neg_mul_neg, neg_mul_neg, H_mul_H]
  · have h1 : H k C t i * E k C t j = E k C t j * H k C t i + C.cartan i j • E k C t j := by
      rw [← H_mul_E_sub]; abel
    have h2 : H k C t i * (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        ((K k C t j)⁻¹ : (UhB k C t)ˣ) * H k C t i :=
      ((K_commute_H k C t j i).units_inv_left).eq.symm
    rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, neg_mul_neg, neg_mul_neg, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, smul_neg, smul_comm (C.cartan i j), ← smul_neg]
    congr 2
    rw [← mul_assoc (H k C t i), h2, mul_assoc, mul_assoc, h1, mul_add, mul_smul_comm]
    abel
  · have h1 : H k C t i * F k C t j = F k C t j * H k C t i - C.cartan i j • F k C t j := by
      rw [sub_eq_add_neg, ← H_mul_F_sub]; abel
    have h2 : (K k C t j : UhB k C t) * H k C t i = H k C t i * K k C t j :=
      (K_commute_H k C t j i).eq
    rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, ← op_neg, neg_mul_neg, neg_mul_neg,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_neg, neg_neg, smul_comm (C.cartan i j)]
    congr 2
    rw [← mul_assoc (H k C t i), h1, sub_mul, mul_assoc, mul_assoc, h2, smul_mul_assoc]
    abel
  · rw [cartanEval_op, cartanEval_neg_cartanSeries, ← cartan_eq_cartanEval, ← E_mul_F_sub,
      ← op_mul, ← op_mul, ← op_sub, neg_mul_neg, neg_mul_neg, smul_mul_smul_comm,
      smul_mul_smul_comm, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel,
      Units.val_one, one_smul, one_smul]
    congr 1
    rw [K_inv_mul_E_mul_F_mul_K, mul_assoc, ← mul_assoc _ _ (E k C t i), Units.mul_inv, one_mul]
    abel
  · rw [← op_mul, ← op_mul, neg_mul_neg, neg_mul_neg, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((c i : (k⟦X⟧)ˣ) : k⟦X⟧)]
    congr 2
    have h1 : (K k C t j : UhB k C t) * ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) =
        (((q k t ^ C.d j) ^ C.cartan j i : (k⟦X⟧)ˣ) : k⟦X⟧) •
          ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (E k C t i * (K k C t j : UhB k C t))) := by
      rw [← mul_assoc, (K_commute_K k C t j i).units_inv_right.eq, mul_assoc, K_mul_E,
        mul_smul_comm]
    have h2 : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i *
          (F k C t j * (K k C t j : UhB k C t)) =
        (((q k t ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (F k C t j * ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
            (E k C t i * (K k C t j : UhB k C t)))) := by
      rw [mul_assoc, ← mul_assoc (E k C t i), E_mul_F_of_ne k C t hij, mul_assoc, ← mul_assoc,
        K_inv_mul_F, smul_mul_assoc, mul_assoc]
    rw [mul_assoc, h1, h2, mul_smul_comm, q_pow_cartan_symm k C t j i]
  · have e1 : ∀ l : I, op (-((c l : k⟦X⟧) •
          ((((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t l))) =
        op (E k C t l * ((-((c l : k⟦X⟧) *
          (((q k t ^ C.d l) ^ (-C.cartan l l) : (k⟦X⟧)ˣ) : k⟦X⟧))) •
            (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) := fun l => by
      rw [K_inv_mul_E, mul_smul_comm, neg_smul, smul_smul]
    simp only [e1]
    refine qSerre_op_eq_zero _ _ (qSerre_mul_right_eq_zero
      (a := (((q k t ^ C.d i) ^ (-C.cartan i i) : (k⟦X⟧)ˣ) : k⟦X⟧))
      (b := (((q k t ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧)) _ _ ?_ ?_ ?_ ?_
      (qSerre_E k C t hij))
    · rw [smul_mul_assoc, K_inv_mul_E, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_inv_mul_E, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_inv_mul_E, mul_smul_comm, smul_comm, zpow_neg,
        q_pow_cartan_symm k C t j i, ← zpow_neg]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm,
        ((K_commute_K k C t i j).units_inv_left.units_inv_right).eq, mul_comm]
  · have e1 : ∀ l : I, op (-((((c l)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (F k C t l * (K k C t l : UhB k C t)))) =
        op (F k C t l * ((-(((c l)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • (K k C t l : UhB k C t))) := fun l => by
      rw [mul_smul_comm, neg_smul]
    simp only [e1]
    refine qSerre_op_eq_zero _ _ (qSerre_mul_right_eq_zero
      (a := (((q k t ^ C.d i) ^ (-C.cartan i i) : (k⟦X⟧)ˣ) : k⟦X⟧))
      (b := (((q k t ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧)) _ _ ?_ ?_ ?_ ?_
      (qSerre_F k C t hij))
    · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm, zpow_neg,
        q_pow_cartan_symm k C t j i, ← zpow_neg]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, (K_commute_K k C t i j).eq, mul_comm]

end Antipode

end TensorSquare

section Neg

/-!
## The parameters `t` and `-t`

The defining relations of `QuantumGroup.UhB k C t` do not change when `t` is replaced by `-t`:
the series `sinh(h T s) / sinh(h s)` is even in `s`, and the quantum binomial coefficients at
`q` and at `q⁻¹` agree.  Hence the algebras at `t` and at `-t` are identified by a map that
preserves the generators `E_i`, `F_i`, `H_i`; it exchanges `K_i` and `K_i⁻¹`, as it exchanges
`q` and `q⁻¹`.  Under it the elements `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of the
algebra at `-t` become `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `F_i ⊗ K_i + 1 ⊗ F_i`.
-/

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The series `sinh(h T s) / sinh(h s)` is even in `s`. -/
theorem cartanSeries_neg (s : k⟦X⟧) : cartanSeries k (-s) = cartanSeries k s := by
  have h1 : (sinhc (Polynomial k)).subst (cartanArg k (-s)) =
      (sinhc (Polynomial k)).subst (cartanArg k s) := by
    have h := sinhc_subst_neg (1 : Polynomial k) (constantCoeff_cartanArg k s)
    rw [map_one, one_mul] at h
    rw [← h, cartanArg, cartanArg, map_neg, mul_neg]
  have h2 : (sinhc k).subst (X * -s) = (sinhc k).subst (X * s) := by
    have h := sinhc_subst_neg (1 : k) (c := X * s) (by simp)
    rw [map_one, one_mul] at h
    rw [← h, mul_neg]
  rw [cartanSeries, cartanSeries, h1, h2]

variable {k}

omit [Algebra ℚ k] in
/-- The quantum Serre element does not change when `v` is replaced by its inverse. -/
theorem qSerre_inv {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (v : (k⟦X⟧)ˣ) (n : ℕ) (x y : A) :
    qSerre k⟦X⟧ v⁻¹ n x y = qSerre k⟦X⟧ v n x y := by
  simp only [qSerre, qBinomial_inv]

variable {C t}

section Complete

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Elements of a complete algebra that satisfy the defining relations of `U_h(𝔤)` at the
parameter `-t` satisfy the relations at `t`. -/
theorem preEval_eq_zero_of_neg (e f h : I → B)
    (hrel : ∀ r ∈ relators k (-t) C, preEval k e f h r = 0) :
    ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
  have hE := lift_E e f h hrel
  have hF := lift_F e f h hrel
  have hH := lift_H e f h hrel
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · have h1 := congrArg (lift k C (-t) e f h hrel) (H_mul_H k C (-t) i j)
    rwa [map_mul, map_mul, hH, hH] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (H_mul_E_sub k C (-t) i j)
    rwa [map_sub, map_mul, map_mul, map_zsmul, hH, hE] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (H_mul_F_sub k C (-t) i j)
    rwa [map_sub, map_mul, map_mul, map_neg, map_zsmul, hH, hF] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (E_mul_F_sub k C (-t) i)
    rwa [map_sub, map_mul, map_mul, hE, hF, map_cartan, hH, smul_neg, cartanSeries_neg] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (E_mul_F_of_ne k C (-t) hij)
    rwa [map_mul, map_mul, hE, hF] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (qSerre_E k C (-t) hij)
    rwa [map_qSerre, hE, hE, map_zero, q_neg_eq, inv_pow, qSerre_inv] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (qSerre_F k C (-t) hij)
    rwa [map_qSerre, hF, hF, map_zero, q_neg_eq, inv_pow, qSerre_inv] at h1

/-- Elements of a complete algebra that satisfy the defining relations of `U_h(𝔤)` at the
parameter `t` satisfy the relations at `-t`. -/
theorem preEval_eq_zero_neg (e f h : I → B)
    (hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0) :
    ∀ r ∈ relators k (-t) C, preEval k e f h r = 0 :=
  preEval_eq_zero_of_neg e f h (by rwa [neg_neg])

end Complete

variable (k C t)

/-- The homomorphism from `U_h(𝔤)` at the parameter `t` to `U_h(𝔤)` at the parameter `-t` that
sends the generators `E_i`, `F_i`, `H_i` to the generators of the same name. -/
noncomputable def negHom : UhB k C t →ₐ[k⟦X⟧] UhB k C (-t) :=
  lift k C t (E k C (-t)) (F k C (-t)) (H k C (-t))
    (preEval_eq_zero_of_neg _ _ _ (preEval_algHom_eq_zero (AlgHom.id k⟦X⟧ (UhB k C (-t)))))

@[simp]
theorem negHom_E (i : I) : negHom k C t (E k C t i) = E k C (-t) i :=
  lift_E _ _ _ _ i

@[simp]
theorem negHom_F (i : I) : negHom k C t (F k C t i) = F k C (-t) i :=
  lift_F _ _ _ _ i

@[simp]
theorem negHom_H (i : I) : negHom k C t (H k C t i) = H k C (-t) i :=
  lift_H _ _ _ _ i

/-- In the algebra at `-t`, the inverse of `K_i` is the exponential `e^{d_i t h H_i}`. -/
theorem K_neg_inv_eq_cartanEval (i : I) :
    (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) =
      cartanEval k (H k C (-t) i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • t))) := by
  rw [K_inv_eq_cartanEval, smul_neg, cartanArg, map_neg, mul_neg, neg_neg, cartanArg]

/-- The homomorphism from the algebra at `t` to the algebra at `-t` sends `K_i` to the inverse
of the `K_i` of the algebra at `-t`. -/
theorem negHom_K (i : I) :
    negHom k C t (K k C t i : UhB k C t) = (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) := by
  rw [K_val, map_cartan, negHom_H, K_neg_inv_eq_cartanEval]

/-- The homomorphism from the algebra at `t` to the algebra at `-t` sends the inverse of `K_i`
to the `K_i` of the algebra at `-t`. -/
theorem negHom_K_inv (i : I) :
    negHom k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = (K k C (-t) i : UhB k C (-t)) := by
  have h1 : negHom k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
      negHom k C t (K k C t i : UhB k C t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [negHom_K] at h1
  rw [← mul_one (negHom k C t _), ← Units.inv_mul (K k C (-t) i), ← mul_assoc, h1, one_mul]

/-- The homomorphism from `U_h(𝔤)` at the parameter `-t` to `U_h(𝔤)` at the parameter `t` that
sends the generators `E_i`, `F_i`, `H_i` to the generators of the same name: the inverse of
`negHom`. -/
noncomputable def negHomSymm : UhB k C (-t) →ₐ[k⟦X⟧] UhB k C t :=
  lift k C (-t) (E k C t) (F k C t) (H k C t)
    (preEval_eq_zero_neg _ _ _ (preEval_algHom_eq_zero (AlgHom.id k⟦X⟧ (UhB k C t))))

@[simp]
theorem negHomSymm_E (i : I) : negHomSymm k C t (E k C (-t) i) = E k C t i :=
  lift_E _ _ _ _ i

@[simp]
theorem negHomSymm_F (i : I) : negHomSymm k C t (F k C (-t) i) = F k C t i :=
  lift_F _ _ _ _ i

@[simp]
theorem negHomSymm_H (i : I) : negHomSymm k C t (H k C (-t) i) = H k C t i :=
  lift_H _ _ _ _ i

theorem negHomSymm_comp_negHom :
    (negHomSymm k C t).comp (negHom k C t) = AlgHom.id k⟦X⟧ (UhB k C t) :=
  hom_ext (fun i => by simp) (fun i => by simp) (fun i => by simp)

theorem negHom_comp_negHomSymm :
    (negHom k C t).comp (negHomSymm k C t) = AlgHom.id k⟦X⟧ (UhB k C (-t)) :=
  hom_ext (fun i => by simp) (fun i => by simp) (fun i => by simp)

theorem negHomSymm_negHom (x : UhB k C t) : negHomSymm k C t (negHom k C t x) = x := by
  have h := AlgHom.congr_fun (negHomSymm_comp_negHom k C t) x
  rwa [AlgHom.comp_apply] at h

theorem negHom_negHomSymm (x : UhB k C (-t)) : negHom k C t (negHomSymm k C t x) = x := by
  have h := AlgHom.congr_fun (negHom_comp_negHomSymm k C t) x
  rwa [AlgHom.comp_apply] at h

/-- The homomorphism from the algebra at `t` to the algebra at `-t` is bijective. -/
theorem negHom_bijective : Function.Bijective (negHom k C t) :=
  ⟨fun x y h => by rw [← negHomSymm_negHom k C t x, h, negHomSymm_negHom],
    fun y => ⟨negHomSymm k C t y, negHom_negHomSymm k C t y⟩⟩

/-- The homomorphism from the algebra at `-t` to the algebra at `t` sends `K_i` to the inverse
of the `K_i` of the algebra at `t`. -/
theorem negHomSymm_K (i : I) :
    negHomSymm k C t (K k C (-t) i : UhB k C (-t)) =
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [K_val, map_cartan, negHomSymm_H, K_inv_eq_cartanEval, smul_neg, cartanArg, map_neg, mul_neg,
    cartanArg]

/-- The homomorphism from the algebra at `-t` to the algebra at `t` sends the inverse of `K_i`
to the `K_i` of the algebra at `t`. -/
theorem negHomSymm_K_inv (i : I) :
    negHomSymm k C t (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) =
      (K k C t i : UhB k C t) := by
  have h1 : negHomSymm k C t (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) *
      negHomSymm k C t (K k C (-t) i : UhB k C (-t)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [negHomSymm_K] at h1
  rw [← mul_one (negHomSymm k C t _), ← Units.inv_mul (K k C t i), ← mul_assoc, h1, one_mul]

variable {k C t}

/-- The elements `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `F_i ⊗ K_i + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the
tensor square of `U_h(𝔤)`, mapped to a complete algebra by an algebra map, satisfy the defining
relations of `U_h(𝔤)`: they are the images of the elements `E_i ⊗ 1 + K_i ⊗ E_i`,
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the algebra at `-t`. -/
theorem preEval_eq_zero_of_tensor_inv {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (Φ : UhB k C t ⊗[k⟦X⟧] UhB k C t →ₐ[k⟦X⟧] B) (e f h : I → B)
    (he : ∀ i, e i = Φ (E k C t i ⊗ₜ[k⟦X⟧] 1 +
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ⊗ₜ[k⟦X⟧] E k C t i))
    (hf : ∀ i, f i = Φ (F k C t i ⊗ₜ[k⟦X⟧] (K k C t i : UhB k C t) + 1 ⊗ₜ[k⟦X⟧] F k C t i))
    (hh : ∀ i, h i = Φ (H k C t i ⊗ₜ[k⟦X⟧] 1 + 1 ⊗ₜ[k⟦X⟧] H k C t i)) :
    ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
  refine preEval_eq_zero_of_neg e f h (preEval_eq_zero_of_tensor
    (Φ.comp (Algebra.TensorProduct.map (negHomSymm k C t) (negHomSymm k C t))) e f h
    (fun i => ?_) (fun i => ?_) (fun i => ?_))
  · simp only [he, tensE, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
      negHomSymm_E, negHomSymm_K, map_one]
  · simp only [hf, tensF, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
      negHomSymm_F, negHomSymm_K_inv, map_one]
  · simp only [hh, tensH, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
      negHomSymm_H, map_one]

end Neg

end UhB

end QuantumGroup
