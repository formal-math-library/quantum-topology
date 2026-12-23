/-
Partial fractions of the currents in a finite-dimensional representation of a Yangian.
-/
import Canon.QuantumGroup.Yangian
import Canon.Lemmas.QuantumGroup.GTL.Sequence
import Canon.Lemmas.QuantumGroup.GTL.SlTwoWeights
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The currents of a finite-dimensional representation of a Yangian

In a representation `ρ : Yangian C ħ →ₐ[ℂ] A` with `A` finite-dimensional the sequences
`x^±_{i,r}` and `ξ_{i,r}` have generating polynomials.  With a finite set `P i` of poles the
exchange relations become relations between the coefficients of the partial fractions.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
  (ρ : Yangian C ħ →ₐ[ℂ] A)

/-- The images of the `x^±_{i,r}`. -/
def xSeq (s : Bool) (i : I) (r : ℕ) : A :=
  ρ (x C ħ s i r)

/-- The images of the `ξ_{i,r}`. -/
def xiSeq (i : I) (r : ℕ) : A :=
  ρ (xi C ħ i r)

variable (C ħ) in
/-- The shift `ħ d_i a_ij / 2` of an exchange relation. -/
def shift (i j : I) : ℂ :=
  ħ * C.pairing i j / 2

/-- The pairing is symmetric. -/
theorem pairing_comm (i j : I) : C.pairing i j = C.pairing j i :=
  C.symm i j

/-- The shift is symmetric. -/
theorem shift_comm (i j : I) : shift C ħ i j = shift C ħ j i := by
  rw [shift, shift, pairing_comm]

/-- The shift of a node with itself is `ħ d_i`. -/
theorem shift_self (i : I) : shift C ħ i i = ħ * C.d i := by
  rw [shift, CartanDatum.pairing, C.cartan_diag]
  push_cast
  ring

/-- A relation of the Yangian holds in the image. -/
theorem map_rel {a b : FreeAlgebra ℂ (Gen I)} (h : Rel C ħ a b) :
    ρ (RingQuot.mkAlgHom ℂ (Rel C ħ) a) = ρ (RingQuot.mkAlgHom ℂ (Rel C ħ) b) := by
  rw [RingQuot.mkAlgHom_rel ℂ h]

/-- The `ξ_{i,r}` commute. -/
theorem xiSeq_commute (i j : I) (r s : ℕ) : Commute (xiSeq ρ i r) (xiSeq ρ j s) := by
  have h := map_rel ρ (Rel.xi_xi i j r s)
  simp only [Ring.lie_def, map_sub, map_mul, map_zero] at h
  exact sub_eq_zero.1 h

/-- The weight relation. -/
theorem xiSeq_zero_mul_xSeq (ε : Bool) (i j : I) (s : ℕ) :
    xiSeq ρ i 0 * xSeq ρ ε j s =
      xSeq ρ ε j s * xiSeq ρ i 0 + (sgn ε * C.pairing i j) • xSeq ρ ε j s := by
  have h := map_rel ρ (Rel.xi_zero_x ε i j s)
  simp only [Ring.lie_def, map_sub, map_mul, map_smul] at h
  exact eq_add_of_sub_eq' h

/-- The exchange relation between `ξ` and `x^±`. -/
theorem xiSeq_exchange (ε : Bool) (i j : I) (r s : ℕ) :
    xiSeq ρ i (r + 1) * xSeq ρ ε j s - xiSeq ρ i r * xSeq ρ ε j (s + 1) -
        (sgn ε * shift C ħ i j) • (xiSeq ρ i r * xSeq ρ ε j s) =
      xSeq ρ ε j s * xiSeq ρ i (r + 1) - xSeq ρ ε j (s + 1) * xiSeq ρ i r +
        (sgn ε * shift C ħ i j) • (xSeq ρ ε j s * xiSeq ρ i r) := by
  have h := map_rel ρ (Rel.xi_x ε i j r s)
  simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add] at h
  change _ = (sgn ε * ħ * (C.pairing i j : ℂ) / 2) •
    (xiSeq ρ i r * xSeq ρ ε j s + xSeq ρ ε j s * xiSeq ρ i r) at h
  rw [show sgn ε * ħ * (C.pairing i j : ℂ) / 2 = sgn ε * shift C ħ i j by
    rw [shift]; ring, smul_add] at h
  linear_combination (norm := skip) h
  simp only [xiSeq, xSeq, xi, x]
  abel

/-- The exchange relation between currents of the same sign. -/
theorem xSeq_exchange (ε : Bool) (i j : I) (r s : ℕ) :
    xSeq ρ ε i (r + 1) * xSeq ρ ε j s - xSeq ρ ε i r * xSeq ρ ε j (s + 1) -
        (sgn ε * shift C ħ i j) • (xSeq ρ ε i r * xSeq ρ ε j s) =
      xSeq ρ ε j s * xSeq ρ ε i (r + 1) - xSeq ρ ε j (s + 1) * xSeq ρ ε i r +
        (sgn ε * shift C ħ i j) • (xSeq ρ ε j s * xSeq ρ ε i r) := by
  have h := map_rel ρ (Rel.x_x ε i j r s)
  simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add] at h
  rw [show sgn ε * ħ * (C.pairing i j : ℂ) / 2 = sgn ε * shift C ħ i j by
    rw [shift]; ring, smul_add] at h
  linear_combination (norm := skip) h
  simp only [xSeq, x]
  abel

open scoped Classical in
/-- The commutator of opposite currents. -/
theorem xSeq_commutator (i j : I) (r s : ℕ) :
    xSeq ρ true i r * xSeq ρ false j s - xSeq ρ false j s * xSeq ρ true i r =
      if i = j then xiSeq ρ i (r + s) else 0 := by
  split_ifs with hij
  · subst hij
    have h := map_rel ρ (Rel.xPlus_xMinus i r s)
    simpa only [Ring.lie_def, map_sub, map_mul] using! h
  · have h := map_rel ρ (Rel.xPlus_xMinus_of_ne i j hij r s)
    simpa only [Ring.lie_def, map_sub, map_mul, map_zero] using! h

/-- The element `ξ_{i,1} - ħ ξ_{i,0}² / 2`, whose adjoint action shifts the currents. -/
def shiftElt (i : I) : A :=
  xiSeq ρ i 1 - (ħ / 2) • (xiSeq ρ i 0 * xiSeq ρ i 0)

/-- The adjoint action of `shiftElt` moves `x^±_{i,r}` to `x^±_{i,r+1}`. -/
theorem shiftElt_commutator (ε : Bool) (i : I) (r : ℕ) :
    shiftElt ρ i * xSeq ρ ε i r - xSeq ρ ε i r * shiftElt ρ i =
      (sgn ε * (2 * C.d i)) • xSeq ρ ε i (r + 1) := by
  have h1 := xiSeq_exchange ρ ε i i 0 r
  have h0 := xiSeq_zero_mul_xSeq ρ ε i i r
  have h0' := xiSeq_zero_mul_xSeq ρ ε i i (r + 1)
  have hp : (C.pairing i i : ℂ) = 2 * C.d i := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  rw [hp] at h0 h0'
  rw [shift_self, zero_add] at h1
  simp only [shiftElt, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h0, mul_add,
    smul_add, smul_smul]
  rw [← mul_assoc (xiSeq ρ i 0) (xSeq ρ ε i r), h0]
  rw [h0] at h1
  rw [h0'] at h1
  simp only [add_mul, smul_mul_assoc, smul_add, smul_smul, mul_assoc] at h1 ⊢
  linear_combination (norm := skip) h1
  match_scalars <;> ring

/-- The sequence of the `x^±_{i,r}` has a nonzero generating polynomial. -/
theorem exists_generating [FiniteDimensional ℂ A] (ε : Bool) (i : I) :
    ∃ g : ℂ[X], g ≠ 0 ∧ LinearRecurrence.IsGeneratingPoly g (xSeq ρ ε i) := by
  set c : ℂ := sgn ε * (2 * C.d i) with hc
  have hc0 : c ≠ 0 := by
    have : sgn ε ≠ 0 := by cases ε <;> simp [sgn]
    exact mul_ne_zero this (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne'))
  set D : Module.End ℂ A :=
    c⁻¹ • (LinearMap.mulLeft ℂ (shiftElt ρ i) - LinearMap.mulRight ℂ (shiftElt ρ i))
  have hD : ∀ r, xSeq ρ ε i r = (D ^ r) (xSeq ρ ε i 0) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, ← ih]
      simp [D, shiftElt_commutator, ← hc, inv_smul_smul₀ hc0]
  refine ⟨minpoly ℂ D, minpoly.ne_zero (Algebra.IsIntegral.isIntegral D),
    isGeneratingPoly_iff.2 fun h => ?_⟩
  have key : ∀ f : ℂ[X], evalSeq (xSeq ρ ε i) f = aeval D f (xSeq ρ ε i 0) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, map_add, LinearMap.add_apply]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow, map_smul,
        LinearMap.smul_apply, map_pow, aeval_X, hD n]
  rw [key, map_mul, minpoly.aeval, mul_zero, LinearMap.zero_apply]

/-- `P i` contains, up to order `K`, the poles of the two currents of each node `i`. -/
def IsPoleBound (P : I → Finset ℂ) (K : ℕ) : Prop :=
  ∀ s i, IsAdapted (xSeq ρ s i) (P i) K

variable {ρ} {P : I → Finset ℂ} {K : ℕ}

/-- The sequence of the `ξ_{i,r}` has the poles of the currents. -/
theorem IsPoleBound.xiSeq_adapted (h : IsPoleBound ρ P K) (i : I) :
    IsAdapted (xiSeq ρ i) (P i) K := by
  have := (h true i).map
    (LinearMap.mulRight ℂ (xSeq ρ false i 0) - LinearMap.mulLeft ℂ (xSeq ρ false i 0))
  convert this using 1
  funext r
  simp [xSeq_commutator]

/-- A pole bound is one for the composite with a map of algebras. -/
theorem IsPoleBound.comp (h : IsPoleBound ρ P K) {B : Type*} [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) : IsPoleBound (φ.comp ρ) P K :=
  fun s i => (h s i).map φ.toLinearMap

variable (ρ) in
/-- The poles of the currents form a pole bound. -/
theorem exists_isPoleBound [FiniteDimensional ℂ A] [Fintype I] :
    ∃ (P : I → Finset ℂ) (K : ℕ), IsPoleBound ρ P K ∧
      ∀ i, (P i : Set ℂ) = ⋃ s, RationalSeries.poles (xSeq ρ s i) := by
  classical
  choose Q L hQ hQeq using fun (p : Bool × I) => exists_isAdapted (exists_generating ρ p.1 p.2)
  refine ⟨fun i => Q (true, i) ∪ Q (false, i), Finset.univ.sup L, fun s i => ?_, fun i => ?_⟩
  · refine (hQ (s, i)).mono ?_ (Finset.le_sup (Finset.mem_univ _))
    cases s
    exacts [subset_union_right, subset_union_left]
  · rw [coe_union, hQeq, hQeq, Set.union_comm]
    ext z
    simp [Bool.exists_bool]

variable (ρ) in
/-- The coefficient of `((u - p)^(l+1))⁻¹` in `∑ x^±_{i,r} u^(-r-1)`. -/
def xPart (P : I → Finset ℂ) (K : ℕ) (s : Bool) (i : I) (p : ℂ) (l : ℕ) : A :=
  part (xSeq ρ s i) (P i) K p l

variable (ρ) in
/-- The coefficient of `((u - p)^(l+1))⁻¹` in `∑ ξ_{i,r} u^(-r-1)`. -/
def xiPart (P : I → Finset ℂ) (K : ℕ) (i : I) (p : ℂ) (l : ℕ) : A :=
  part (xiSeq ρ i) (P i) K p l

variable (ρ) in
/-- The rational function `ξ_i(u)`, by its partial fraction. -/
def xiVal (P : I → Finset ℂ) (K : ℕ) (i : I) (u : ℂ) : A :=
  1 + ħ • ∑ p ∈ P i, ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • xiPart ρ P K i p l

/-- The exchange relation, extended from terms to values of polynomials. -/
theorem evalSeq_exchange_xi (ε : Bool) (i j : I) (f : ℂ[X]) (r : ℕ) :
    xiSeq ρ i (r + 1) * evalSeq (xSeq ρ ε j) f - xiSeq ρ i r * evalSeq (xSeq ρ ε j) (X * f) -
        (sgn ε * shift C ħ i j) • (xiSeq ρ i r * evalSeq (xSeq ρ ε j) f) =
      evalSeq (xSeq ρ ε j) f * xiSeq ρ i (r + 1) - evalSeq (xSeq ρ ε j) (X * f) * xiSeq ρ i r +
        (sgn ε * shift C ħ i j) • (evalSeq (xSeq ρ ε j) f * xiSeq ρ i r) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [mul_add, map_add, add_mul, smul_add]
    linear_combination (norm := abel) ha + hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ']
    simp only [map_smul, evalSeq_X_pow, mul_smul_comm, smul_mul_assoc]
    rw [smul_comm _ a, smul_comm _ a, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add,
      xiSeq_exchange]

/-- **The exchange relation for the coefficients**: `ξ_i(w)` moves past the parts of `x^±_j`. -/
theorem IsPoleBound.xiVal_mul_xPart (h : IsPoleBound ρ P K) (ε : Bool) (i j : I) {w : ℂ}
    (hw : w ∉ P i) {p : ℂ} (hp : p ∈ P j) (l : ℕ) :
    xiVal ρ P K i w * ((w - p - sgn ε * shift C ħ i j) • xPart ρ P K ε j p l -
        xPart ρ P K ε j p (l + 1)) =
      ((w - p + sgn ε * shift C ħ i j) • xPart ρ P K ε j p l - xPart ρ P K ε j p (l + 1)) *
        xiVal ρ P K i w := by
  set a := sgn ε * shift C ħ i j with ha
  set M := xPart ρ P K ε j p l
  set M' := evalSeq (xSeq ρ ε j) (X * interp (P j) K p l)
  have hM' : M' = p • M + xPart ρ P K ε j p (l + 1) := (h ε j).evalSeq_X_mul_interp hp l
  set c := xiSeq ρ i
  set Q := resolvent (P i) K w
  set v := evalSeq c Q with hv
  have hval : xiVal ρ P K i w = 1 + ħ • v := by
    rw [hv, evalSeq_resolvent]
    rfl
  have hshift : evalSeq (fun r => c (r + 1)) Q = w • v - c 0 := by
    have h1 : ∀ f : ℂ[X], evalSeq (fun r => c (r + 1)) f = evalSeq c (X * f) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, ha, hb, mul_add, map_add]
      | monomial n b =>
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, map_smul, map_smul,
          ← pow_succ', evalSeq_X_pow, evalSeq_X_pow]
    have h2 := (h.xiSeq_adapted i).evalSeq_resolvent_mul hw 1
    rw [mul_one, ← evalSeq_X_pow c 0, pow_zero] at *
    rw [h1, ← h2, hv, ← map_smul, ← map_sub]
    congr 1
    rw [smul_eq_C_mul]
    ring
  have hrel : (w • v - c 0) * M - v * M' - a • (v * M) =
      M * (w • v - c 0) - M' * v + a • (M * v) := by
    have h3 : ∀ f : ℂ[X], evalSeq (fun r => c (r + 1)) f * M - evalSeq c f * M' -
        a • (evalSeq c f * M) =
          M * evalSeq (fun r => c (r + 1)) f - M' * evalSeq c f + a • (M * evalSeq c f) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        simp only [map_add, add_mul, mul_add, smul_add]
        linear_combination (norm := abel) h₁ + h₂
      | monomial n b =>
        simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
          smul_mul_assoc, mul_smul_comm]
        rw [smul_comm _ b, smul_comm _ b, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add]
        exact congrArg (b • ·) (evalSeq_exchange_xi ε i j (interp (P j) K p l) n)
    rw [← hshift]
    exact h3 Q
  have h0 : c 0 * M = M * c 0 + (sgn ε * C.pairing i j) • M := by
    have : ∀ f : ℂ[X], c 0 * evalSeq (xSeq ρ ε j) f = evalSeq (xSeq ρ ε j) f * c 0 +
        (sgn ε * C.pairing i j) • evalSeq (xSeq ρ ε j) f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add a b ha hb =>
        simp only [map_add, mul_add, add_mul, smul_add, ha, hb]
        abel
      | monomial n b =>
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow, mul_smul_comm,
          smul_mul_assoc, smul_comm _ b, ← smul_add, xiSeq_zero_mul_xSeq]
    exact this _
  have hN : (w - p - a) • M - xPart ρ P K ε j p (l + 1) = (w - a) • M - M' := by
    rw [hM']
    module
  have hN' : (w - p + a) • M - xPart ρ P K ε j p (l + 1) = (w + a) • M - M' := by
    rw [hM']
    module
  rw [hN, hN', hval]
  simp only [sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm, h0] at hrel
  simp only [add_mul, one_mul, mul_add, mul_one, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_smul]
  rw [shift] at ha
  clear_value a
  subst ha
  linear_combination (norm := skip) ħ • hrel
  match_scalars <;> ring

/-- **The exchange relation between coefficients of equal sign.** -/
theorem IsPoleBound.xPart_exchange (h : IsPoleBound ρ P K) (ε : Bool) (i j : I) {p p' : ℂ}
    (hp : p ∈ P i) (hp' : p' ∈ P j) (l m : ℕ) :
    (p - p' - sgn ε * shift C ħ i j) • (xPart ρ P K ε i p l * xPart ρ P K ε j p' m) +
        xPart ρ P K ε i p (l + 1) * xPart ρ P K ε j p' m -
        xPart ρ P K ε i p l * xPart ρ P K ε j p' (m + 1) =
      (p - p' + sgn ε * shift C ħ i j) • (xPart ρ P K ε j p' m * xPart ρ P K ε i p l) +
        xPart ρ P K ε j p' m * xPart ρ P K ε i p (l + 1) -
        xPart ρ P K ε j p' (m + 1) * xPart ρ P K ε i p l := by
  set a := sgn ε * shift C ħ i j
  have key : ∀ f g : ℂ[X],
      evalSeq (xSeq ρ ε i) (X * f) * evalSeq (xSeq ρ ε j) g -
          evalSeq (xSeq ρ ε i) f * evalSeq (xSeq ρ ε j) (X * g) -
          a • (evalSeq (xSeq ρ ε i) f * evalSeq (xSeq ρ ε j) g) =
        evalSeq (xSeq ρ ε j) g * evalSeq (xSeq ρ ε i) (X * f) -
          evalSeq (xSeq ρ ε j) (X * g) * evalSeq (xSeq ρ ε i) f +
          a • (evalSeq (xSeq ρ ε j) g * evalSeq (xSeq ρ ε i) f) := by
    intro f g
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      simp only [mul_add, map_add, add_mul, smul_add]
      linear_combination (norm := abel) h₁ + h₂
    | monomial n b =>
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ =>
        simp only [mul_add, map_add, add_mul, smul_add]
        linear_combination (norm := abel) h₁ + h₂
      | monomial n' b' =>
        simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ',
          map_smul, evalSeq_X_pow, smul_mul_assoc]
        have := congrArg (fun z => b • b' • z) (xSeq_exchange ρ ε i j n n')
        simp only [smul_sub, smul_add] at this
        linear_combination (norm := skip) this
        match_scalars <;> ring
  have := key (interp (P i) K p l) (interp (P j) K p' m)
  rw [(h ε i).evalSeq_X_mul_interp hp, (h ε j).evalSeq_X_mul_interp hp'] at this
  simp only [part, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at this
  simp only [xPart, part]
  linear_combination (norm := skip) this
  module

open scoped Classical in
/-- **The commutator of coefficients of opposite sign.** -/
theorem IsPoleBound.xPart_commutator (h : IsPoleBound ρ P K) (i j : I) (p p' : ℂ) (l m : ℕ) :
    xPart ρ P K true i p l * xPart ρ P K false j p' m -
        xPart ρ P K false j p' m * xPart ρ P K true i p l =
      if i = j ∧ p = p' then xiPart ρ P K i p (l + m) else 0 := by
  have key : ∀ f g : ℂ[X],
      evalSeq (xSeq ρ true i) f * evalSeq (xSeq ρ false j) g -
          evalSeq (xSeq ρ false j) g * evalSeq (xSeq ρ true i) f =
        if i = j then evalSeq (xiSeq ρ i) (f * g) else 0 := by
    intro f g
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, add_mul, mul_add]
      linear_combination (norm := skip) h₁ + h₂
      split_ifs <;> abel
    | monomial n b =>
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ =>
        simp only [map_add, add_mul, mul_add]
        linear_combination (norm := skip) h₁ + h₂
        split_ifs <;> abel
      | monomial n' b' =>
        rw [monomial_mul_monomial]
        simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
          mul_smul_comm, smul_mul_assoc]
        rw [smul_comm b' b, ← smul_sub, ← smul_sub, xSeq_commutator]
        split_ifs <;> simp [smul_smul]
  rw [xPart, xPart, part, part, key]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, (h.xiSeq_adapted i).evalSeq_interp_mul]
    simp [xiPart]
  · simp [hij]

end QuantumGroup.GTL
