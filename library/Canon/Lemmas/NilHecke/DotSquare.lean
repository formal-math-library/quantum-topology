import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The differential `x ↦ x²` on nilHecke operators

The first part concerns a ring: the commutator with an element `e` is a derivation, its `p`-th
iterate in characteristic `p` is the commutator with `e ^ p`, and if it sends `x` to `x ^ 2` and
`d` to `1 - 2 x d` then `e ^ p` commutes with `x` and with `d`.

The second part concerns polynomials: for a derivation `D` with `D (X i) = X i ^ 2` and a
polynomial `g` with `g - s g = -(X a - X b)`, the commutator of `P ↦ D P + g P` with the divided
difference `δ` in the pair `(a, b)` is `-(x_a δ) - δ x_b`.

These are the computations behind the `p`-DG structure of Khovanov and Qi on nilHecke algebras.
-/

section Commutator

variable {A : Type*} [Ring A] (e : A)

/-- The commutator with a fixed element obeys the Leibniz rule. -/
theorem commutator_mul_leibniz (a b : A) :
    e * (a * b) - a * b * e = (e * a - a * e) * b + a * (e * b - b * e) := by
  noncomm_ring

/-- An iterated commutator is a power of the difference of left and right multiplication. -/
theorem iterate_commutator_eq_pow (a : A) (k : ℕ) :
    (fun b => e * b - b * e)^[k] a =
      ((LinearMap.mulLeft ℤ e - LinearMap.mulRight ℤ e) ^ k) a := by
  rw [Module.End.pow_apply]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p]

/-- In characteristic `p` the `p`-th iterate of the commutator with `e` is the commutator with
`e ^ p`. -/
theorem iterate_commutator_char (a : A) :
    (fun b => e * b - b * e)^[p] a = e ^ p * a - a * e ^ p := by
  have hc : CharP (Module.End ℤ A) p := ⟨fun m => by
    rw [← CharP.cast_eq_zero_iff A p m]
    constructor
    · intro h
      simpa using LinearMap.congr_fun h 1
    · intro h
      exact LinearMap.ext fun x => by simp [h]⟩
  rw [iterate_commutator_eq_pow,
    sub_pow_char_of_commute p (LinearMap.commute_mulLeft_right e e), LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight]
  rfl

variable {e}

/-- If the commutator with `e` sends `x` to `x ^ 2`, then it sends `x ^ k` to `k x ^ (k + 1)`. -/
theorem commutator_pow_of_sq {x : A} (hx : e * x - x * e = x ^ 2) (k : ℕ) :
    e * x ^ k - x ^ k * e = k • x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x k, commutator_mul_leibniz, ih, hx, smul_mul_assoc, ← pow_succ, ← pow_add,
      succ_nsmul]

/-- If the commutator with `e` sends `x` to `x ^ 2`, its `k`-th iterate sends `x` to
`k! x ^ (k + 1)`. -/
theorem iterate_commutator_of_sq {x : A} (hx : e * x - x * e = x ^ 2) (k : ℕ) :
    (fun b => e * b - b * e)^[k] x = k.factorial • x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, commutator_pow_of_sq hx, smul_smul]
    rw [Nat.factorial_succ, mul_comm]

/-- If the commutator with `e` sends `x` to `x ^ 2` and the characteristic is `p`, then `e ^ p`
commutes with `x`. -/
theorem commute_pow_char_of_sq {x : A} (hx : e * x - x * e = x ^ 2) : Commute (e ^ p) x := by
  have h := iterate_commutator_of_sq hx p
  rw [iterate_commutator_char e p] at h
  refine sub_eq_zero.mp (h.trans ?_)
  rw [← Nat.cast_smul_eq_nsmul A,
    (CharP.cast_eq_zero_iff A p _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl),
    zero_smul]

omit [Fact p.Prime] [CharP A p] in
/-- The second commutator of `e` with a crossing `d` is `-2 x + 2 x ^ 2 d`. -/
theorem commutator_commutator_crossing {x d : A} (hx : e * x - x * e = x ^ 2)
    (hd : e * d - d * e = 1 - 2 * (x * d)) :
    e * (e * d - d * e) - (e * d - d * e) * e = 2 * (x ^ 2 * d) - 2 * x := by
  have key : e * (x * d) - x * d * e = x - x ^ 2 * d := by
    rw [commutator_mul_leibniz, hx, hd]
    noncomm_ring
  calc _ = -2 * (e * (x * d) - x * d * e) := by rw [hd]; noncomm_ring
    _ = _ := by rw [key]; noncomm_ring

omit [Fact p.Prime] [CharP A p] in
/-- The third commutator of `e` with a crossing `d` is zero. -/
theorem iterate_three_commutator_crossing {x d : A} (hx : e * x - x * e = x ^ 2)
    (hd : e * d - d * e = 1 - 2 * (x * d)) :
    (fun b => e * b - b * e)^[3] d = 0 := by
  have key : e * (x ^ 2 * d) - x ^ 2 * d * e = x ^ 2 := by
    rw [commutator_mul_leibniz, commutator_pow_of_sq hx, hd]
    noncomm_ring
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [commutator_commutator_crossing hx hd]
  calc _ = 2 * (e * (x ^ 2 * d) - x ^ 2 * d * e) - 2 * (e * x - x * e) := by noncomm_ring
    _ = 0 := by rw [key, hx, sub_self]

/-- If the commutator with `e` sends `x` to `x ^ 2` and `d` to `1 - 2 x d` and the characteristic
is `p`, then `e ^ p` commutes with `d`. -/
theorem commute_pow_char_crossing {x d : A} (hx : e * x - x * e = x ^ 2)
    (hd : e * d - d * e = 1 - 2 * (x * d)) : Commute (e ^ p) d := by
  refine sub_eq_zero.mp ((iterate_commutator_char e p d).symm.trans ?_)
  rcases (Fact.out : p.Prime).two_le.eq_or_lt with h | h
  · have two : (2 : A) = 0 := by
      have := CharP.cast_eq_zero A p
      rw [← h] at this
      simpa using this
    subst h
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [commutator_commutator_crossing hx hd, two, zero_mul, zero_mul, sub_self]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ p from h)
    rw [add_comm 3 m, Function.iterate_add_apply, iterate_three_commutator_crossing hx hd]
    exact Function.iterate_fixed (by simp) m

end Commutator

section Generators

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Two linear derivations of an algebra that agree on generators are equal. -/
theorem linearMap_leibniz_ext {s : Set A} (hs : Algebra.adjoin R s = ⊤) {D₁ D₂ : A →ₗ[R] A}
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (h : ∀ g ∈ s, D₁ g = D₂ g) : D₁ = D₂ := by
  have zero_one {D : A →ₗ[R] A} (hD : ∀ a b, D (a * b) = D a * b + a * D b) : D 1 = 0 := by
    simpa using hD 1 1
  refine LinearMap.ext fun a => ?_
  induction (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, zero_one h₁, zero_one h₂]
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => rw [h₁, h₂, hx, hy]

end Generators

namespace MvPolynomial

variable {R σ : Type*} [CommRing R]

/-- A derivation that squares every variable commutes with renaming the variables. -/
theorem derivation_rename_of_sq {τ : Type*}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    {D' : Derivation R (MvPolynomial τ R) (MvPolynomial τ R)}
    (hD : ∀ i, D (X i) = X i ^ 2) (hD' : ∀ i, D' (X i) = X i ^ 2) (f : σ → τ)
    (P : MvPolynomial σ R) : D' (rename f P) = rename f (D P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hD, hD']

/-- The commutator of `P ↦ D P + g P` with multiplication by a variable, for a derivation `D` that
squares every variable, is multiplication by the square of the variable. -/
theorem twisted_commutator_X {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : ∀ i, D (X i) = X i ^ 2) (g P : MvPolynomial σ R) (i : σ) :
    D (X i * P) + g * (X i * P) - X i * (D P + g * P) = X i ^ 2 * P := by
  rw [Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]
  ring

/-- For a derivation `D` that squares every variable and `g` with `g - s g = -(X a - X b)`, the
commutator of `P ↦ D P + g P` with the divided difference `δ` at `(a, b)` is
`-(x_a δ) - δ x_b`. -/
theorem twisted_commutator_dividedDifference [IsDomain R] [DecidableEq σ]
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2)
    {a b : σ} (hab : a ≠ b) {g : MvPolynomial σ R}
    (hg : g - rename (Equiv.swap a b) g = -(X a - X b))
    {f : MvPolynomial σ R → MvPolynomial σ R}
    (hf : ∀ P, (X a - X b) * f P = P - rename (Equiv.swap a b) P) (P : MvPolynomial σ R) :
    D (f P) + g * f P - f (D P + g * P) = -(X a * f P) - f (X b * P) := by
  refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := R)).ne hab)) ?_
  have h := congrArg D (hf P)
  rw [Derivation.leibniz, map_sub, map_sub, hD, hD, derivation_rename_of_sq hD hD, smul_eq_mul,
    smul_eq_mul] at h
  have h1 := hf (D P + g * P)
  have h2 := hf (X b * P)
  rw [map_add, map_mul] at h1
  rw [map_mul, rename_X, Equiv.swap_apply_right] at h2
  linear_combination h - h1 + h2 + g * hf P - (X b) * hf P - rename (Equiv.swap a b) P * hg

end MvPolynomial
