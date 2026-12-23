import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The polynomial ring on fundamental weights

A matrix `entry` with diagonal two makes the polynomial ring on the variables `X a`, read as
fundamental weights, into a module of simple reflections: the root at `t` is
`∑ a, entry a t • X a` and `refl t` moves `X t` alone, by that root. This file gives the Demazure
operators `demazure t`, the even and odd parts of a polynomial and the two lowest coefficient
functionals `constCoeff` and `linCoeff t`.
-/

open MvPolynomial

namespace CellAction

/-- A matrix with diagonal two, indexed by `S`: `entry a t` is the pairing of the coroot at `a`
with the root at `t`. -/
structure Weights (k S : Type*) [CommRing k] where
  entry : S → S → k
  entry_self : ∀ t, entry t t = 2

variable {k S : Type*} [Field k]

/-- The constant coefficient, as a linear map. -/
noncomputable def constCoeff (k : Type*) [Field k] {S : Type*} : MvPolynomial S k →ₗ[k] k :=
  (aeval (R := k) (fun _ : S => (0 : k))).toLinearMap

/-- The coefficient of `X v`. -/
noncomputable def linCoeff (k : Type*) [Field k] {S : Type*} (v : S) :
    MvPolynomial S k →ₗ[k] k :=
  constCoeff k ∘ₗ (pderiv v).toLinearMap

theorem constCoeff_mul (p q : MvPolynomial S k) :
    constCoeff k (p * q) = constCoeff k p * constCoeff k q := by
  simp [constCoeff]

theorem constCoeff_pow (p : MvPolynomial S k) (n : ℕ) :
    constCoeff k (p ^ n) = constCoeff k p ^ n := by
  simp [constCoeff]

@[simp]
theorem constCoeff_X (a : S) : constCoeff k (X a : MvPolynomial S k) = 0 := by simp [constCoeff]

@[simp]
theorem constCoeff_C (c : k) : constCoeff k (C c : MvPolynomial S k) = c := by simp [constCoeff]

@[simp]
theorem constCoeff_one : constCoeff k (1 : MvPolynomial S k) = 1 := by simp [constCoeff]

open Classical in
theorem linCoeff_X (v a : S) :
    linCoeff k v (X a : MvPolynomial S k) = if a = v then 1 else 0 := by
  by_cases h : a = v
  · subst h; simp [linCoeff, constCoeff]
  · simp [linCoeff, h, pderiv_X_of_ne h]

@[simp]
theorem linCoeff_C (v : S) (c : k) : linCoeff k v (C c : MvPolynomial S k) = 0 := by
  simp [linCoeff]

@[simp]
theorem linCoeff_one (v : S) : linCoeff k v (1 : MvPolynomial S k) = 0 := by
  simp [linCoeff]

theorem linCoeff_mul (v : S) (p q : MvPolynomial S k) : linCoeff k v (p * q) =
    constCoeff k p * linCoeff k v q + linCoeff k v p * constCoeff k q := by
  simp [linCoeff, constCoeff, Derivation.leibniz, mul_comm]

namespace Weights

variable (Ω : Weights k S) [Fintype S] [DecidableEq S]

/-- The simple root at `t`, written in fundamental weights. -/
noncomputable def root (t : S) : MvPolynomial S k := ∑ a, C (Ω.entry a t) * X a

/-- The combination of the other weights in the root at `t`: `2 * X t - root t`. -/
noncomputable def nbrSum (t : S) : MvPolynomial S k :=
  -∑ a ∈ Finset.univ.erase t, C (Ω.entry a t) * X a

theorem root_eq (t : S) : Ω.root t = 2 * X t - Ω.nbrSum t := by
  rw [root, nbrSum, sub_neg_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), Ω.entry_self,
    map_ofNat]

/-- The simple reflection at `t`. -/
noncomputable def refl (t : S) : MvPolynomial S k →ₐ[k] MvPolynomial S k :=
  aeval fun a => X a - if a = t then Ω.root t else 0

theorem refl_X_self (t : S) : Ω.refl t (X t) = X t - Ω.root t := by simp [refl]

theorem refl_X_of_ne {t a : S} (h : a ≠ t) : Ω.refl t (X a) = X a := by simp [refl, h]

theorem refl_C (t : S) (c : k) : Ω.refl t (C c) = C c := by simp [refl]

theorem refl_nbrSum (t : S) : Ω.refl t (Ω.nbrSum t) = Ω.nbrSum t := by
  rw [nbrSum, map_neg, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by
    rw [map_mul, refl_C, Ω.refl_X_of_ne (Finset.ne_of_mem_erase ha)]

theorem refl_root (t : S) : Ω.refl t (Ω.root t) = -Ω.root t := by
  rw [root_eq, map_sub, map_mul, map_ofNat, refl_X_self, refl_nbrSum, root_eq]
  ring

theorem refl_refl (t : S) (r : MvPolynomial S k) : Ω.refl t (Ω.refl t r) = r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : a = t
    · subst h
      rw [refl_X_self, map_sub, refl_X_self, refl_root]
      ring
    · rw [Ω.refl_X_of_ne h, Ω.refl_X_of_ne h]

theorem root_sq_invariant (t : S) :
    Ω.refl t (Ω.root t * Ω.root t) = Ω.root t * Ω.root t := by
  rw [map_mul, refl_root, neg_mul_neg]

theorem root_dvd_sub_refl (t : S) (r : MvPolynomial S k) :
    Ω.root t ∣ r - Ω.refl t r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p a hp =>
    have : p * X a - Ω.refl t (p * X a) =
        (p - Ω.refl t p) * X a + Ω.refl t p * (X a - Ω.refl t (X a)) := by
      rw [map_mul]; ring
    rw [this]
    refine dvd_add (hp.mul_right _) (Dvd.dvd.mul_left ?_ _)
    by_cases h : a = t
    · subst h; simp [refl_X_self]
    · simp [Ω.refl_X_of_ne h]

omit [DecidableEq S] in
theorem constCoeff_root (t : S) : constCoeff k (Ω.root t) = 0 := by
  simp [root, constCoeff]

theorem constCoeff_nbrSum (t : S) : constCoeff k (Ω.nbrSum t) = 0 := by
  simp [nbrSum, constCoeff]

omit [DecidableEq S] in
theorem linCoeff_root (v t : S) : linCoeff k v (Ω.root t) = Ω.entry v t := by
  classical
  rw [root, map_sum, Finset.sum_eq_single v]
  · simp [linCoeff_mul, linCoeff_X]
  · intro b _ hb; simp [linCoeff_mul, linCoeff_X, hb]
  · simp

theorem linCoeff_nbrSum (v t : S) :
    linCoeff k v (Ω.nbrSum t) = if v = t then 0 else -Ω.entry v t := by
  classical
  have h := congrArg (linCoeff k v) (Ω.root_eq t)
  rw [linCoeff_root, map_sub, two_mul, map_add, linCoeff_X] at h
  by_cases hvt : v = t
  · subst hvt
    rw [Ω.entry_self, if_pos rfl] at h
    rw [if_pos rfl]
    linear_combination h
  · rw [if_neg (fun e : t = v => hvt e.symm)] at h
    rw [if_neg hvt]
    linear_combination h

omit [DecidableEq S] in
theorem isHomogeneous_root (t : S) : (Ω.root t).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun a _ => (isHomogeneous_X k a).C_mul _

theorem isHomogeneous_nbrSum (t : S) : (Ω.nbrSum t).IsHomogeneous 1 :=
  (homogeneousSubmodule S k 1).neg_mem
    (IsHomogeneous.sum _ _ _ fun a _ => (isHomogeneous_X k a).C_mul _)

/-! ### The Demazure operator -/

variable [NeZero (2 : k)]

omit [DecidableEq S] in
theorem root_ne_zero (t : S) : Ω.root t ≠ 0 := fun h => by
  have h2 := Ω.linCoeff_root t t
  rw [h, map_zero, Ω.entry_self] at h2
  exact two_ne_zero h2.symm

/-- The Demazure operator at `t`: `r - refl t r = root t * demazure t r`. -/
noncomputable def demazure (t : S) : MvPolynomial S k →ₗ[k] MvPolynomial S k where
  toFun r := (Ω.root_dvd_sub_refl t r).choose
  map_add' p q := mul_left_cancel₀ (Ω.root_ne_zero t) (by
    rw [mul_add, ← (Ω.root_dvd_sub_refl t _).choose_spec, ← (Ω.root_dvd_sub_refl t _).choose_spec,
      ← (Ω.root_dvd_sub_refl t _).choose_spec, map_add]
    ring)
  map_smul' c p := mul_left_cancel₀ (Ω.root_ne_zero t) (by
    rw [RingHom.id_apply, mul_smul_comm, ← (Ω.root_dvd_sub_refl t _).choose_spec,
      ← (Ω.root_dvd_sub_refl t _).choose_spec, map_smul, smul_sub])

theorem root_mul_demazure (t : S) (r : MvPolynomial S k) :
    Ω.root t * Ω.demazure t r = r - Ω.refl t r :=
  (Ω.root_dvd_sub_refl t r).choose_spec.symm

theorem demazure_mul (t : S) (p q : MvPolynomial S k) :
    Ω.demazure t (p * q) = Ω.demazure t p * q + Ω.refl t p * Ω.demazure t q := by
  refine mul_left_cancel₀ (Ω.root_ne_zero t) ?_
  rw [mul_add, root_mul_demazure, ← mul_assoc, root_mul_demazure, mul_left_comm,
    root_mul_demazure, map_mul]
  ring

theorem demazure_X_self (t : S) : Ω.demazure t (X t) = 1 :=
  mul_left_cancel₀ (Ω.root_ne_zero t) (by rw [root_mul_demazure, refl_X_self]; ring)

theorem demazure_X_of_ne {t a : S} (h : a ≠ t) : Ω.demazure t (X a) = 0 :=
  mul_left_cancel₀ (Ω.root_ne_zero t) (by rw [root_mul_demazure, Ω.refl_X_of_ne h]; ring)

theorem refl_demazure (t : S) (r : MvPolynomial S k) :
    Ω.refl t (Ω.demazure t r) = Ω.demazure t r := by
  refine mul_left_cancel₀ (Ω.root_ne_zero t) ?_
  have h := congrArg (Ω.refl t) (Ω.root_mul_demazure t r)
  rw [map_mul, map_sub, refl_refl, refl_root, neg_mul] at h
  linear_combination -h - Ω.root_mul_demazure t r

theorem demazure_eq_zero {t : S} {r : MvPolynomial S k} :
    Ω.demazure t r = 0 ↔ Ω.refl t r = r := by
  constructor
  · intro h
    have := Ω.root_mul_demazure t r
    rw [h, mul_zero, eq_comm, sub_eq_zero] at this
    exact this.symm
  · intro h
    exact mul_left_cancel₀ (Ω.root_ne_zero t) (by rw [root_mul_demazure, h, sub_self, mul_zero])

theorem demazure_mul_of_invariant {t : S} {p : MvPolynomial S k} (h : Ω.refl t p = p)
    (q : MvPolynomial S k) : Ω.demazure t (p * q) = p * Ω.demazure t q := by
  rw [demazure_mul, Ω.demazure_eq_zero.2 h, h, zero_mul, zero_add]

omit [NeZero (2 : k)] in
theorem constCoeff_refl (t : S) (r : MvPolynomial S k) :
    constCoeff k (Ω.refl t r) = constCoeff k r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    rw [map_mul, constCoeff_mul, constCoeff_mul, hp]
    by_cases h : a = t
    · subst h; rw [refl_X_self, map_sub, constCoeff_root, sub_zero]
    · rw [Ω.refl_X_of_ne h]

theorem constCoeff_demazure (t : S) (r : MvPolynomial S k) :
    constCoeff k (Ω.demazure t r) = linCoeff k t r := by
  classical
  induction r using MvPolynomial.induction_on with
  | C c => rw [Ω.demazure_eq_zero.2 (Ω.refl_C t c), map_zero, linCoeff_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [demazure_mul, map_add, constCoeff_mul, constCoeff_mul, constCoeff_refl, linCoeff_mul,
      constCoeff_X, linCoeff_X, mul_zero, mul_zero, zero_add, add_zero]
    by_cases h : a = t
    · subst h; simp [demazure_X_self]
    · simp [Ω.demazure_X_of_ne h, h]

theorem linCoeff_eq_zero_of_invariant {t : S} {r : MvPolynomial S k}
    (h : Ω.refl t r = r) : linCoeff k t r = 0 := by
  rw [← Ω.constCoeff_demazure, Ω.demazure_eq_zero.2 h, map_zero]

theorem linCoeff_demazure (t : S) (r : MvPolynomial S k) :
    linCoeff k t (Ω.demazure t r) = 0 :=
  Ω.linCoeff_eq_zero_of_invariant (Ω.refl_demazure t r)

/-! ### Even and odd parts -/

/-- The invariant part of a polynomial. -/
noncomputable def evenPart (t : S) (r : MvPolynomial S k) : MvPolynomial S k :=
  C (2 : k)⁻¹ * (r + Ω.refl t r)

/-- The coefficient of the root in a polynomial. -/
noncomputable def oddPart (t : S) (r : MvPolynomial S k) : MvPolynomial S k :=
  C (2 : k)⁻¹ * Ω.demazure t r

omit [NeZero (2 : k)] in
theorem evenPart_invariant (t : S) (r : MvPolynomial S k) :
    Ω.refl t (Ω.evenPart t r) = Ω.evenPart t r := by
  simp [evenPart, refl_refl, add_comm]

theorem oddPart_invariant (t : S) (r : MvPolynomial S k) :
    Ω.refl t (Ω.oddPart t r) = Ω.oddPart t r := by
  simp [oddPart, refl_demazure]

theorem evenPart_add_root_mul_oddPart (t : S) (r : MvPolynomial S k) :
    Ω.evenPart t r + Ω.root t * Ω.oddPart t r = r := by
  have h2 : (C (2 : k)⁻¹ : MvPolynomial S k) * 2 = 1 := by
    rw [← map_ofNat (C (σ := S) (R := k)) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [evenPart, oddPart, mul_left_comm, root_mul_demazure]
  linear_combination r * h2

end Weights

end CellAction
