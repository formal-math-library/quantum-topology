import Canon.Models.QuantumSl2H.ScalarSig

noncomputable section

open PowerSeries

namespace UhSl2

section Subst

variable {A : Type*} [Semiring A] [Algebra ℚ A]

/-- `P(y) = Σₙ hⁿ pₙ(y)` for `P = Σₙ pₙ(ν) hⁿ ∈ ℚ[ν]⟦h⟧` and `y ∈ A⟦h⟧`. -/
def substP (P : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) : A⟦X⟧ :=
  mk fun n => ∑ k ∈ Finset.range (n + 1), coeff (n - k) (Polynomial.aeval y (coeff k P))

namespace Scalar

theorem divX_X_mul {R : Type*} [Semiring R] (P : R⟦X⟧) : divX (X * P) = P := by
  ext n
  rw [divX, coeff_mk, coeff_succ_X_mul]

theorem C_add_X_mul_divX {R : Type*} [Semiring R] (P : R⟦X⟧) :
    P = C (coeff 0 P) + X * divX P := by
  ext n
  rcases n with _ | n
  · simp
  · rw [map_add, coeff_succ_X_mul, coeff_C, if_neg n.succ_ne_zero, zero_add, divX, coeff_mk]

theorem substP_eq (P : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) :
    substP P y = Polynomial.aeval y (coeff 0 P) + X * substP (divX P) y := by
  ext n
  rcases n with _ | n
  · simp [substP]
  · rw [map_add, coeff_succ_X_mul, substP, substP, coeff_mk, coeff_mk, Finset.sum_range_succ',
      add_comm]
    simp only [Nat.sub_zero, divX, coeff_mk, Nat.add_sub_add_right]

theorem substP_zero (y : A⟦X⟧) : substP 0 y = 0 := by
  ext n
  simp [substP]

theorem substP_add (P Q : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) :
    substP (P + Q) y = substP P y + substP Q y := by
  ext n
  simp [substP, Finset.sum_add_distrib]

theorem substP_C (p : Polynomial ℚ) (y : A⟦X⟧) : substP (C p) y = Polynomial.aeval y p := by
  rw [substP_eq, coeff_C, if_pos rfl, show divX (C p) = 0 by ext n; simp [divX],
    substP_zero, mul_zero, add_zero]

theorem substP_X_mul (P : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) :
    substP (X * P) y = X * substP P y := by
  rw [substP_eq, divX_X_mul]
  simp

theorem substP_mul (P Q : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) :
    substP (P * Q) y = substP P y * substP Q y := by
  suffices h : ∀ n P Q, coeff n (substP (P * Q) y) = coeff n (substP P y * substP Q y) from
    PowerSeries.ext fun n => h n P Q
  intro n
  induction n with
  | zero =>
    intro P Q
    rw [substP_eq (P * Q), substP_eq P, substP_eq Q]
    simp [coeff_zero_eq_constantCoeff]
  | succ m ih =>
    intro P Q
    set p := coeff 0 P
    set q := coeff 0 Q
    have hP := C_add_X_mul_divX P
    have hQ := C_add_X_mul_divX Q
    have hPQ : P * Q = C (p * q) + X * (C p * divX Q + divX P * Q) := by
      rw [map_mul]
      linear_combination Q * hP + C p * hQ
    have eP := substP_eq P y
    have eQ := substP_eq Q y
    have h1 : Polynomial.aeval y p * substP Q y =
        Polynomial.aeval y (p * q) + X * (Polynomial.aeval y p * substP (divX Q) y) := by
      rw [eQ, mul_add, map_mul, ← mul_assoc (Polynomial.aeval y p) X,
        (commute_X (Polynomial.aeval y p)).eq, mul_assoc]
    have hR : substP P y * substP Q y = Polynomial.aeval y (p * q) +
        X * (Polynomial.aeval y p * substP (divX Q) y + substP (divX P) y * substP Q y) := by
      rw [eP, add_mul, h1, mul_add X, add_assoc, mul_assoc]
    rw [hR, hPQ, substP_add, substP_C, substP_X_mul, map_add, map_add, coeff_succ_X_mul,
      coeff_succ_X_mul, substP_add, map_add, map_add, ih, ih, substP_C]

/-- `P ↦ P(y)` as a `ℚ`-algebra map. -/
def substAlg (y : A⟦X⟧) : (Polynomial ℚ)⟦X⟧ →ₐ[ℚ] A⟦X⟧ where
  toFun P := substP P y
  map_one' := by
    rw [show (1 : (Polynomial ℚ)⟦X⟧) = C 1 from (map_one C).symm, substP_C, map_one]
  map_mul' P Q := substP_mul P Q y
  map_zero' := substP_zero y
  map_add' P Q := substP_add P Q y
  commutes' r := by
    rw [algebraMap_apply, substP_C]
    exact (Polynomial.aeval y).commutes r

theorem substAlg_apply (y : A⟦X⟧) (P : (Polynomial ℚ)⟦X⟧) : substAlg y P = substP P y := rfl

end Scalar

open Scalar

/-- Associativity of evaluation: `P(Q(y)) = (P ∘ Q)(y)`. -/
theorem substP_substP (P Q : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) :
    substP P (substP Q y) = substP (substP P Q) y := by
  suffices h : ∀ n P, coeff n (substP P (substP Q y)) = coeff n (substP (substP P Q) y) from
    PowerSeries.ext fun n => h n P
  intro n
  induction n with
  | zero =>
    intro P
    rw [substP_eq P (substP Q y), substP_eq P Q, substP_add, substP_X_mul,
      ← substAlg_apply y (Polynomial.aeval Q _), ← Polynomial.aeval_algHom_apply, substAlg_apply]
    simp
  | succ m ih =>
    intro P
    rw [substP_eq P (substP Q y), substP_eq P Q, substP_add, substP_X_mul,
      ← substAlg_apply y (Polynomial.aeval Q _), ← Polynomial.aeval_algHom_apply, substAlg_apply,
      map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih]

/-- Evaluation commutes with a map of coefficients. -/
theorem map_substP {B : Type*} [Semiring B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (P : (Polynomial ℚ)⟦X⟧) (y : A⟦X⟧) :
    map (f : A →+* B) (substP P y) = substP P (map (f : A →+* B) y) := by
  ext n
  simp only [substP, coeff_map, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mapAlgHom_apply, Polynomial.aeval_algHom_apply, mapAlgHom_apply, coeff_map]

/-- `P(ν) = P`. -/
theorem substP_C_X (P : (Polynomial ℚ)⟦X⟧) : substP P (C Polynomial.X) = P := by
  suffices h : ∀ n P, coeff n (substP P (C Polynomial.X)) = coeff n P from
    PowerSeries.ext fun n => h n P
  have ha : ∀ p : Polynomial ℚ, Polynomial.aeval (C Polynomial.X) p = C p := fun p => by
    rw [C_eq_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
    rfl
  intro n
  induction n with
  | zero => intro P; rw [substP_eq, ha]; simp
  | succ m ih =>
    intro P
    rw [substP_eq, ha, map_add, coeff_succ_X_mul, ih, coeff_C, if_neg m.succ_ne_zero, zero_add,
      divX, coeff_mk]

/-- `(ν)(y) = y`. -/
theorem substP_C_X_left (y : A⟦X⟧) : substP (C Polynomial.X) y = y := by
  rw [substP_C, Polynomial.aeval_X]

/-- At a constant `m`, `P(m)` is `P` with `ν ↦ m` in each coefficient. -/
theorem substP_C_right (P : (Polynomial ℚ)⟦X⟧) (m : A) :
    substP P (C m) =
      map ((Polynomial.aeval m : Polynomial ℚ →ₐ[ℚ] A) : Polynomial ℚ →+* A) P := by
  let Cₐ : A →ₐ[ℚ] A⟦X⟧ :=
    { (C : A →+* A⟦X⟧) with commutes' := fun r => algebraMap_apply.symm }
  have ha : ∀ p : Polynomial ℚ, Polynomial.aeval (C m) p = C (Polynomial.aeval m p) := fun p =>
    Polynomial.aeval_algHom_apply Cₐ m p
  ext n
  simp only [substP, coeff_mk, ha, coeff_C, coeff_map]
  rw [Finset.sum_eq_single n (fun k hk hkn => by
    rw [if_neg (by have := Finset.mem_range.1 hk; omega)]) (by simp), Nat.sub_self, if_pos rfl]
  rfl

end Subst

namespace Scalar

/-- The constant coefficient as a `ℚ`-algebra map. -/
def cc : (Polynomial ℚ)⟦X⟧ →ₐ[ℚ] Polynomial ℚ :=
  { (constantCoeff : (Polynomial ℚ)⟦X⟧ →+* Polynomial ℚ) with
    commutes' := fun r => by simp [algebraMap_apply] }

/-- The coefficients of a left inverse of `Q ≡ a ν` mod `h`:
`ℓₙ(a ν) = δₙ₀ ν - Σ_{k < n} [h^{n-k}] ℓₖ(Q)`. -/
def leftInvCoeff (Q : (Polynomial ℚ)⟦X⟧) (a : ℚ) (n : ℕ) : Polynomial ℚ :=
  ((if n = 0 then Polynomial.X else 0) -
    ∑ k : Fin n, coeff (n - k) (Polynomial.aeval Q (leftInvCoeff Q a k))).comp
      (Polynomial.C a⁻¹ * Polynomial.X)
termination_by n
decreasing_by exact k.isLt

/-- A left inverse `L` of `Q ≡ a ν` mod `h`: `L(Q) = ν`. -/
def leftInv (Q : (Polynomial ℚ)⟦X⟧) (a : ℚ) : (Polynomial ℚ)⟦X⟧ := mk (leftInvCoeff Q a)

theorem substP_leftInv (Q : (Polynomial ℚ)⟦X⟧) (a : ℚ) (ha : a ≠ 0)
    (hQ : cc Q = Polynomial.C a * Polynomial.X) : substP (leftInv Q a) Q = C Polynomial.X := by
  have h0 : ∀ p : Polynomial ℚ,
      coeff 0 (Polynomial.aeval Q p) = p.comp (Polynomial.C a * Polynomial.X) := fun p => by
    rw [coeff_zero_eq_constantCoeff_apply, show constantCoeff (Polynomial.aeval Q p) =
      cc (Polynomial.aeval Q p) from rfl, ← Polynomial.aeval_algHom_apply, hQ]
    rfl
  have h4 : (Polynomial.C a⁻¹ * Polynomial.X).comp (Polynomial.C a * Polynomial.X) =
      Polynomial.X := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1, one_mul]
  refine PowerSeries.ext fun n => ?_
  rw [substP, coeff_mk, Finset.sum_range_succ, Nat.sub_self, h0, leftInv, coeff_mk,
    leftInvCoeff, Polynomial.comp_assoc, h4, Polynomial.comp_X, coeff_C]
  have hs : ∑ k ∈ Finset.range n,
      coeff (n - k) (Polynomial.aeval Q (coeff k (mk (leftInvCoeff Q a)))) =
      ∑ k : Fin n, coeff (n - k) (Polynomial.aeval Q (leftInvCoeff Q a k)) := by
    rw [Finset.sum_range]
    simp
  rw [hs]
  split_ifs <;> ring

theorem cc_leftInv (Q : (Polynomial ℚ)⟦X⟧) (a : ℚ) :
    cc (leftInv Q a) = Polynomial.C a⁻¹ * Polynomial.X := by
  show constantCoeff (mk (leftInvCoeff Q a)) = _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, leftInvCoeff]
  simp

end Scalar

open Scalar

theorem map_gSer {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (m : R) : map (f : R →+* S) (gSer m) = gSer (f m) := by
  simp only [gSer, map_mul, map_C, map_dq, map_zero, AlgHom.coe_toRingHom, AlgHom.commutes]
  rw [← RingHom.comp_apply (map (f : R →+* S)), ← map_comp, AlgHom.comp_algebraMap]

/-- `G(μ) ∈ ℚ[μ]⟦h⟧`: `gSer` at the variable `μ`. -/
def gPol : (Polynomial ℚ)⟦X⟧ := gSer Polynomial.X

theorem cc_gPol : cc gPol = Polynomial.C 4⁻¹ * Polynomial.X := by
  show constantCoeff gPol = _
  rw [gPol, constantCoeff_gSer]
  rfl

/-- The formal inverse `G⁻¹ = Σₙ γₙ(ν) hⁿ ∈ ℚ[ν]⟦h⟧` of `G`, with `γₙ(μ/4) = δₙ₀ μ -
Σ_{k < n} [h^{n-k}] γₖ(G(μ))`. -/
def gInv : (Polynomial ℚ)⟦X⟧ := leftInv gPol 4⁻¹

/-- `G⁻¹ ≡ 4ν` mod `h`. -/
theorem cc_gInv : cc gInv = Polynomial.C 4 * Polynomial.X := by
  rw [gInv, cc_leftInv, inv_inv]

/-- `G⁻¹ ∘ G = ν` in `ℚ[ν]⟦h⟧`. -/
theorem substP_gInv_gPol : substP gInv gPol = C Polynomial.X :=
  substP_leftInv gPol 4⁻¹ (by norm_num) cc_gPol

/-- `G ∘ G⁻¹ = ν` in `ℚ[ν]⟦h⟧`. -/
theorem substP_gPol_gInv : substP gPol gInv = C Polynomial.X := by
  have hL := substP_leftInv gInv 4 (by norm_num) cc_gInv
  have hG : leftInv gInv 4 = gPol := by
    rw [← substP_C_X (leftInv gInv 4), ← substP_gInv_gPol, substP_substP, hL, substP_C_X_left]
  rw [← hG, hL]

variable {A : Type*} [Semiring A] [Algebra ℚ A]

/-- `G⁻¹(G(y)) = y` for every `y ∈ A⟦h⟧`. -/
theorem gInv_gPol (y : A⟦X⟧) : substP gInv (substP gPol y) = y := by
  rw [substP_substP, substP_gInv_gPol, substP_C_X_left]

/-- `G(G⁻¹(y)) = y` for every `y ∈ A⟦h⟧`. -/
theorem gPol_gInv (y : A⟦X⟧) : substP gPol (substP gInv y) = y := by
  rw [substP_substP, substP_gPol_gInv, substP_C_X_left]

/-- `G(m)` at a constant `m` of a commutative `ℚ`-algebra is `gSer m`. -/
theorem substP_gPol_C {R : Type*} [CommRing R] [Algebra ℚ R] (m : R) :
    substP gPol (C m) = gSer m := by
  rw [substP_C_right, gPol, map_gSer, Polynomial.aeval_X]

end UhSl2
