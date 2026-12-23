import Canon.Lemmas.QuantumTorus.DilogRatio
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Field.Opposite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The pentagon relation for quantum mutations

The coordinate change of Chekhov and Fock attached to a diagonal exchange sends the monomial
`E' x` of the new quantum torus to `F_(ω (M x) a) (E a) * E (M x)`, where `E` is the family of
monomials of the old quantum torus, `a` is the exchanged direction, `M` is a monomial change of
lattice and `F_s` is the finite dilogarithm ratio `Skein.dilogRatio`. Five such exchanges performed
alternately in two directions `a`, `b` with `ω a b = ± 1` compose to the exchange of `a` and `b`:
this is the pentagon relation.

The proof splits the lattice into the plane of `a`, `b` and its orthogonal. On the orthogonal
every exchange acts by its monomial part. On the plane the images `U k`, `V k` of the two
distinguished monomials after `k` exchanges satisfy the recursion
`U (k+1) = (1 + q U k) V k`, `V (k+1) = (U k)⁻¹` (or its mirror image), which has period five.

## Main results

* `Skein.pentagon_period`, `Skein.pentagon_period'`: the two forms of the recursion in a division
  algebra have period five.
* `Skein.IsTwisted`: a family of elements of a division algebra multiplying like the monomials of
  a quantum torus.
* `Skein.pentagon_of_recursion`: the pentagon relation for five successive quantum mutations of a
  twisted family.
-/

namespace Skein

section Period

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- The inverse of a multiple of `x` by a unit scalar `c` is the multiple of `x⁻¹` by `c⁻¹`. -/
theorem units_smul_inv (c : Kˣ) (x : D) : ((c : K) • x)⁻¹ = ((c⁻¹ : Kˣ) : K) • x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, inv_zero, smul_zero]
  · refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hx, Units.inv_mul, one_smul]

/-- If `b a = c a b` for a scalar `c`, then `a⁻¹ b = c b a⁻¹`. -/
theorem inv_mul_eq_smul_mul_inv_of_comm {a b : D} {c : K} (ha : a ≠ 0)
    (h : b * a = c • (a * b)) : a⁻¹ * b = c • (b * a⁻¹) := by
  have h1 : a⁻¹ * (b * a) * a⁻¹ = a⁻¹ * (c • (a * b)) * a⁻¹ := by rw [h]
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ ha, mul_one, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc, inv_mul_cancel₀ ha, one_mul] at h1
  exact h1

/-- If `b a = c a b` for a scalar `c`, then `a b⁻¹ = c b⁻¹ a`. -/
theorem mul_inv_eq_smul_inv_mul_of_comm {a b : D} {c : K} (hb : b ≠ 0)
    (h : b * a = c • (a * b)) : a * b⁻¹ = c • (b⁻¹ * a) := by
  have h1 : b⁻¹ * (b * a) * b⁻¹ = b⁻¹ * (c • (a * b)) * b⁻¹ := by rw [h]
  rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, mul_assoc, mul_inv_cancel₀ hb, mul_one] at h1
  exact h1

/-- The five-periodic solution of the pentagon recursion `U (k+1) * U (k-1) = 1 + q U k` in
terms of two consecutive terms `a = U 2`, `b = U 3` with `b a = q² a b`: the terms `U 0` and
`U 5` coincide, and `U 1 * U 4 = 1 + q U 0`. -/
theorem pentagon_period_aux {q : K} {a b : D} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b * a = (q * q) • (a * b)) :
    (1 + q • ((1 + q • b) * a⁻¹)) * b⁻¹ = a⁻¹ * (1 + q • (b⁻¹ * (1 + q • a))) ∧
      (b⁻¹ * (1 + q • a)) * ((1 + q • b) * a⁻¹) =
        1 + q • (a⁻¹ * (1 + q • (b⁻¹ * (1 + q • a)))) := by
  have h1 : a⁻¹ * b = (q * q) • (b * a⁻¹) := inv_mul_eq_smul_mul_inv_of_comm ha h
  have h2 : a * b⁻¹ = (q * q) • (b⁻¹ * a) := mul_inv_eq_smul_inv_mul_of_comm hb h
  have h3 : (q * q) • (b * a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [← smul_mul_assoc, ← h1, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  have h4 : (q * q) • (a⁻¹ * (b⁻¹ * a)) = b⁻¹ := by
    rw [← mul_smul_comm, ← h2, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have h5 : b⁻¹ * a⁻¹ = (q * q) • (a⁻¹ * b⁻¹) := by
    have := congrArg (fun x => b⁻¹ * x * b⁻¹) h1
    simp only [mul_smul_comm, smul_mul_assoc] at this
    rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hb, mul_one, ← mul_assoc b⁻¹ b, inv_mul_cancel₀ hb,
      one_mul] at this
    exact this
  have h6 : (q * q) • (b⁻¹ * (a * b) * a⁻¹) = 1 := by
    have : (q * q) • (a * b) = b * a := h.symm
    rw [← smul_mul_assoc, ← mul_smul_comm, this, ← mul_assoc, inv_mul_cancel₀ hb, one_mul,
      mul_inv_cancel₀ ha]
  constructor
  · have e1 : (1 + q • ((1 + q • b) * a⁻¹)) * b⁻¹ =
        b⁻¹ + q • (a⁻¹ * b⁻¹) + (q * q) • (b * a⁻¹ * b⁻¹) := by
      simp only [add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul]
      abel
    have e2 : a⁻¹ * (1 + q • (b⁻¹ * (1 + q • a))) =
        a⁻¹ + q • (a⁻¹ * b⁻¹) + (q * q) • (a⁻¹ * (b⁻¹ * a)) := by
      simp only [mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, add_assoc]
    rw [e1, e2, h3, h4]
    abel
  · have e1 : (b⁻¹ * (1 + q • a)) * ((1 + q • b) * a⁻¹) =
        b⁻¹ * a⁻¹ + q • b⁻¹ + q • a⁻¹ + (q * q) • (b⁻¹ * (a * b) * a⁻¹) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul, mul_assoc, mul_inv_cancel₀ ha, inv_mul_cancel_left₀ hb]
      abel
    have e2 : 1 + q • (a⁻¹ * (1 + q • (b⁻¹ * (1 + q • a)))) =
        1 + q • a⁻¹ + (q * q) • (a⁻¹ * b⁻¹) + q • ((q * q) • (a⁻¹ * (b⁻¹ * a))) := by
      simp only [mul_add, mul_one, mul_smul_comm, smul_add, smul_smul]
      abel
    rw [e1, e2, h4, h5, h6]
    abel

/-- One step `(U, V) ↦ ((1 + q U) V, U⁻¹)` of the pentagon recursion preserves the commutation
relation `V U = c U V`. -/
theorem pentagon_step_comm {c q : K} {U V : D} (hU : U ≠ 0) (h : V * U = c • (U * V)) :
    U⁻¹ * ((1 + q • U) * V) = c • (((1 + q • U) * V) * U⁻¹) := by
  have h1 : U⁻¹ * V = c • (V * U⁻¹) := inv_mul_eq_smul_mul_inv_of_comm hU h
  have h2 : U⁻¹ * (1 + q • U) = (1 + q • U) * U⁻¹ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, inv_mul_cancel₀ hU,
      mul_inv_cancel₀ hU]
  rw [← mul_assoc, h2, mul_assoc, h1, mul_smul_comm, mul_assoc]

/-- The pentagon recursion has period five: if `V 0 * U 0 = q² U 0 * V 0` and
`U (k+1) = (1 + q U k) V k`, `V (k+1) = (U k)⁻¹` for `k < 5`, all `U k` being non-zero, then
`U 5 = U 0` and `V 5 = V 0`. -/
theorem pentagon_period {q : K} (U V : ℕ → D) (hU : ∀ k ≤ 4, U k ≠ 0)
    (h0 : V 0 * U 0 = (q * q) • (U 0 * V 0))
    (hUrec : ∀ k < 5, U (k + 1) = (1 + q • U k) * V k)
    (hVrec : ∀ k < 5, V (k + 1) = (U k)⁻¹) : U 5 = U 0 ∧ V 5 = V 0 := by
  have n0 := hU 0 (by norm_num)
  have n1 := hU 1 (by norm_num)
  have n2 := hU 2 (by norm_num)
  have n3 := hU 3 (by norm_num)
  have u1 : U 1 = (1 + q • U 0) * V 0 := hUrec 0 (by norm_num)
  have u2 : U 2 = (1 + q • U 1) * (U 0)⁻¹ := by rw [hUrec 1 (by norm_num), hVrec 0 (by norm_num)]
  have u3 : U 3 = (1 + q • U 2) * (U 1)⁻¹ := by rw [hUrec 2 (by norm_num), hVrec 1 (by norm_num)]
  have u4 : U 4 = (1 + q • U 3) * (U 2)⁻¹ := by rw [hUrec 3 (by norm_num), hVrec 2 (by norm_num)]
  have u5 : U 5 = (1 + q • U 4) * (U 3)⁻¹ := by rw [hUrec 4 (by norm_num), hVrec 3 (by norm_num)]
  have v5 : V 5 = (U 4)⁻¹ := hVrec 4 (by norm_num)
  -- the commutation relation propagates along the recursion
  have c1 : (U 0)⁻¹ * U 1 = (q * q) • (U 1 * (U 0)⁻¹) := by
    rw [u1]; exact pentagon_step_comm n0 h0
  have c2 : (U 1)⁻¹ * U 2 = (q * q) • (U 2 * (U 1)⁻¹) := by
    rw [u2]; exact pentagon_step_comm n1 c1
  have c3 : (U 2)⁻¹ * U 3 = (q * q) • (U 3 * (U 2)⁻¹) := by
    rw [u3]; exact pentagon_step_comm n2 c2
  have hba : U 3 * U 2 = (q * q) • (U 2 * U 3) := by
    calc U 3 * U 2 = U 2 * ((U 2)⁻¹ * U 3) * U 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ n2, one_mul]
      _ = U 2 * ((q * q) • (U 3 * (U 2)⁻¹)) * U 2 := by rw [c3]
      _ = (q * q) • (U 2 * U 3) := by
          rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel₀ n2, mul_one]
  -- express `U 1` and `U 0` through `U 2` and `U 3`
  have e1 : U 1 = (U 3)⁻¹ * (1 + q • U 2) := by
    have : U 3 * U 1 = 1 + q • U 2 := by rw [u3, mul_assoc, inv_mul_cancel₀ n1, mul_one]
    rw [← this, ← mul_assoc, inv_mul_cancel₀ n3, one_mul]
  have e0 : U 0 = (U 2)⁻¹ * (1 + q • ((U 3)⁻¹ * (1 + q • U 2))) := by
    have : U 2 * U 0 = 1 + q • U 1 := by rw [u2, mul_assoc, inv_mul_cancel₀ n0, mul_one]
    rw [← e1, ← this, ← mul_assoc, inv_mul_cancel₀ n2, one_mul]
  have e5 : U 5 = (1 + q • ((1 + q • U 3) * (U 2)⁻¹)) * (U 3)⁻¹ := by rw [u5, u4]
  obtain ⟨p1, p2⟩ := pentagon_period_aux n2 n3 hba
  have h50 : U 5 = U 0 := by rw [e5, e0]; exact p1
  refine ⟨h50, ?_⟩
  have h14 : U 1 * U 4 = 1 + q • U 0 := by
    rw [e1, u4, e0]; exact p2
  have hne : 1 + q • U 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at u1
    exact n1 u1
  have h04 : V 0 * U 4 = 1 := by
    have : (1 + q • U 0) * (V 0 * U 4) = (1 + q • U 0) * 1 := by
      rw [← mul_assoc, ← u1, h14, mul_one]
    exact mul_left_cancel₀ hne this
  rw [v5]
  exact (eq_inv_of_mul_eq_one_left h04).symm

/-- The pentagon recursion in its second form has period five: if `U k * V k = q² V k * U k`,
`U (k+1) = (1 + q⁻¹ U k)⁻¹ (q V k U k)` (which equals `(1 + q (U k)⁻¹)⁻¹ V k`) and
`V (k+1) = (U k)⁻¹` for `k < 5`, all `U k` being non-zero, then `U 5 = U 0` and
`V 5 = V 0`. This is the first form read in the opposite ring for the inverses. -/
theorem pentagon_period' (q : Kˣ) (U V : ℕ → D) (hU : ∀ k ≤ 5, U k ≠ 0)
    (hcomm : ∀ k < 5, U k * V k = ((q : K) * q) • (V k * U k))
    (hUrec : ∀ k < 5, U (k + 1) = (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ * ((q : K) • (V k * U k)))
    (hVrec : ∀ k < 5, V (k + 1) = (U k)⁻¹) : U 5 = U 0 ∧ V 5 = V 0 := by
  have key : ∀ k < 5, (U (k + 1))⁻¹ = (V k)⁻¹ * (1 + (q : K) • (U k)⁻¹) := by
    intro k hk
    have hUk := hU k (by omega)
    have hZ : 1 + ((q⁻¹ : Kˣ) : K) • U k ≠ 0 := by
      intro h
      have := hUrec k hk
      rw [h, inv_zero, zero_mul] at this
      exact hU (k + 1) (by omega) this
    have h1 : 1 + (q : K) • (U k)⁻¹ =
        (q : K) • ((1 + ((q⁻¹ : Kˣ) : K) • U k) * (U k)⁻¹) := by
      rw [add_mul, one_mul, smul_mul_assoc, mul_inv_cancel₀ hUk, smul_add, smul_smul,
        Units.mul_inv, one_smul, add_comm]
    have h2 : (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ * U k = U k * (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ := by
      have h3 : U k * (1 + ((q⁻¹ : Kˣ) : K) • U k) = (1 + ((q⁻¹ : Kˣ) : K) • U k) * U k := by
        rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      calc (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ * U k
          = (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ * (U k * (1 + ((q⁻¹ : Kˣ) : K) • U k)) *
              (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hZ, mul_one]
        _ = U k * (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ := by
            rw [h3, ← mul_assoc, inv_mul_cancel₀ hZ, one_mul]
    have h4 : (q : K) • (V k * U k) = ((q⁻¹ : Kˣ) : K) • (U k * V k) := by
      rw [hcomm k hk, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
    have h5 : U (k + 1) = (1 + (q : K) • (U k)⁻¹)⁻¹ * V k := by
      have h6 : ((q : K) • ((1 + ((q⁻¹ : Kˣ) : K) • U k) * (U k)⁻¹))⁻¹ =
          ((q⁻¹ : Kˣ) : K) • (U k * (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹) := by
        rw [units_smul_inv, mul_inv_rev, inv_inv]
      calc U (k + 1) = (1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ * (((q⁻¹ : Kˣ) : K) • (U k * V k)) := by
            rw [hUrec k hk, h4]
        _ = ((q⁻¹ : Kˣ) : K) • ((1 + ((q⁻¹ : Kˣ) : K) • U k)⁻¹ * U k * V k) := by
            rw [mul_smul_comm, mul_assoc]
        _ = (1 + (q : K) • (U k)⁻¹)⁻¹ * V k := by
            rw [h2, h1, h6, smul_mul_assoc]
    rw [h5, mul_inv_rev, inv_inv]
  have hper := pentagon_period (D := Dᵐᵒᵖ) (q := (q : K)) (fun k => MulOpposite.op (U k)⁻¹)
    (fun k => MulOpposite.op (V k)⁻¹)
    (fun k hk => by
      rw [Ne, MulOpposite.op_eq_zero_iff, inv_eq_zero]
      exact hU k (by omega))
    (by
      have h0 := hcomm 0 (by norm_num)
      have h2 : (V 0)⁻¹ * (U 0)⁻¹ = (((q * q)⁻¹ : Kˣ) : K) • ((U 0)⁻¹ * (V 0)⁻¹) := by
        rw [← mul_inv_rev, h0, ← Units.val_mul, units_smul_inv, ← mul_inv_rev]
      have h1 : (U 0)⁻¹ * (V 0)⁻¹ = ((q : K) * q) • ((V 0)⁻¹ * (U 0)⁻¹) := by
        rw [h2, ← Units.val_mul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_smul]
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_smul]
      rw [h1])
    (fun k hk => by
      rw [key k hk, MulOpposite.op_mul, MulOpposite.op_add, MulOpposite.op_one,
        MulOpposite.op_smul])
    (fun k hk => by
      rw [hVrec k hk, inv_inv, MulOpposite.op_inv, inv_inv])
  simp only [MulOpposite.op_inj, inv_inj] at hper
  exact hper

end Period

section Twisted

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D] {L : Type*}
  [AddCommGroup L]

/-- A family `E : L → D` of elements of a `K`-algebra is *twisted* by the form `ω` (and the unit
`q`) when `E 0 = 1` and `E x * E y = q ^ ω x y • E (x + y)`: it multiplies like the standard
basis of the quantum torus of `ω`. -/
def IsTwisted (q : Kˣ) (ω : L →+ L →+ ℤ) (E : L → D) : Prop :=
  E 0 = 1 ∧ ∀ x y, E x * E y = ((q ^ ω x y : Kˣ) : K) • E (x + y)

namespace IsTwisted

variable {q : Kˣ} {ω : L →+ L →+ ℤ} {E E' : L → D}

/-- The member of a twisted family at `0` is the unit. -/
theorem map_zero (h : IsTwisted q ω E) : E 0 = 1 := h.1

/-- The product of two members of a twisted family. -/
theorem mul (h : IsTwisted q ω E) (x y : L) :
    E x * E y = ((q ^ ω x y : Kˣ) : K) • E (x + y) := h.2 x y

/-- The members of a twisted family are non-zero. -/
theorem ne_zero (h : IsTwisted q ω E) (x : L) : E x ≠ 0 := by
  intro h0
  have h1 := h.mul x (-x)
  rw [h0, zero_mul, add_neg_cancel, h.map_zero, Algebra.smul_def, mul_one] at h1
  exact ((q ^ ω x (-x)).isUnit.map (algebraMap K D)).ne_zero h1.symm

/-- For an alternating form, the member at `-x` is the inverse of the member at `x`. -/
theorem map_neg (h : IsTwisted q ω E) (hω : ∀ x, ω x x = 0) (x : L) : E (-x) = (E x)⁻¹ := by
  have h1 := h.mul x (-x)
  rw [add_neg_cancel, h.map_zero, _root_.map_neg, hω, neg_zero, zpow_zero, Units.val_one,
    one_smul] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- The member at a sum in terms of the product. -/
theorem map_add (h : IsTwisted q ω E) (x y : L) :
    E (x + y) = ((q ^ (-ω x y) : Kˣ) : K) • (E x * E y) := by
  rw [h.mul, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

/-- Two members of a twisted family commute up to a power of `q`. -/
theorem mul_comm' (h : IsTwisted q ω E) (x y : L) :
    E x * E y = ((q ^ (ω x y - ω y x) : Kˣ) : K) • (E y * E x) := by
  rw [h.mul, h.mul y x, smul_smul, ← Units.val_mul, ← zpow_add, add_comm y x]
  congr 3
  ring

/-- Two families twisted by the same form that agree at `x` and at `y` agree at `x + y`. -/
theorem eq_add (h : IsTwisted q ω E) (h' : IsTwisted q ω E') {x y : L} (hx : E x = E' x)
    (hy : E y = E' y) : E (x + y) = E' (x + y) := by
  rw [h.map_add, h'.map_add, hx, hy]

/-- Two families twisted by the same alternating form that agree at `x` agree at `-x`. -/
theorem eq_neg (h : IsTwisted q ω E) (h' : IsTwisted q ω E') (hω : ∀ x, ω x x = 0) {x : L}
    (hx : E x = E' x) : E (-x) = E' (-x) := by
  rw [h.map_neg hω, h'.map_neg hω, hx]

/-- Two families twisted by the same alternating form that agree at `x` agree at its integer
multiples. -/
theorem eq_zsmul (h : IsTwisted q ω E) (h' : IsTwisted q ω E') (hω : ∀ x, ω x x = 0) {x : L}
    (hx : E x = E' x) (n : ℤ) : E (n • x) = E' (n • x) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul, h.map_zero, h'.map_zero]
  | succ n ih =>
    rw [add_smul, one_smul]
    exact h.eq_add h' ih hx
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact h.eq_add h' ih (h.eq_neg h' hω hx)

/-- Precomposing a twisted family with an additive map that carries a form `ω'` to `ω` gives a
family twisted by `ω'`. -/
theorem comp (h : IsTwisted q ω E) {ω' : L →+ L →+ ℤ} (P : L →+ L)
    (hP : ∀ x y, ω (P x) (P y) = ω' x y) : IsTwisted q ω' (fun x => E (P x)) := by
  refine ⟨by simp only [_root_.map_zero, h.map_zero], fun x y => ?_⟩
  simp only [h.mul, hP, _root_.map_add]

/-- The image of a twisted family under an algebra map is twisted by the same form. -/
theorem map {D' : Type*} [DivisionRing D'] [Algebra K D'] (h : IsTwisted q ω E)
    (f : D →ₐ[K] D') : IsTwisted q ω (fun x => f (E x)) := by
  refine ⟨by simp only [h.map_zero, map_one], fun x y => ?_⟩
  simp only [← _root_.map_mul, h.mul, map_smul]

/-- For an alternating form, the member at `n • x` is the `n`-th power of the member at `x`. -/
theorem zpow (h : IsTwisted q ω E) (hω : ∀ x, ω x x = 0) (x : L) (n : ℤ) :
    E x ^ n = E (n • x) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zero_smul, h.map_zero]
  | succ n ih =>
    rw [zpow_add_one₀ (h.ne_zero x), ih, h.mul, map_zsmul, AddMonoidHom.smul_apply, hω,
      smul_zero, zpow_zero, Units.val_one, one_smul, add_smul, one_smul]
  | pred n ih =>
    rw [zpow_sub_one₀ (h.ne_zero x), ih, ← h.map_neg hω, h.mul, map_zsmul,
      AddMonoidHom.smul_apply, _root_.map_neg, hω, neg_zero, smul_zero, zpow_zero, Units.val_one,
      one_smul, sub_smul, one_smul, sub_eq_add_neg]

end IsTwisted

end Twisted

section Pentagon

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D] {L : Type*}
  [AddCommGroup L]

/-- An alternating biadditive form is antisymmetric. -/
theorem form_antisymm {ω : L →+ L →+ ℤ} (hω : ∀ x, ω x x = 0) (x y : L) : ω x y = -ω y x := by
  have h := hω (x + y)
  simp only [map_add, AddMonoidHom.add_apply, hω, zero_add, add_zero] at h
  linarith

/-- **The pentagon relation for quantum mutations.**  Six families `E 0, …, E 5 : L → D`, twisted
by alternating forms `ω 0, …, ω 5`, are related by five mutations: `E (k+1)` is obtained from
`E k` by the mutation in the direction `a k` along the monomial map `M k`,
`E (k+1) x = F_(ω k (M k x) (a k)) (E k (a k)) * E k (M k x)`, where `M k` is an isometry from
`ω (k+1)` to `ω k` that reverses `a k`, moves every vector by a multiple of `a k`, and sends the
other distinguished vector `b k` to `b k + a k` or to `b k` according as `ω k (a k) (b k)` is
`1` or not.  The directions alternate: `a (k+1) = b k`, `b (k+1) = a k`, and
`ω 0 (a 0) (b 0) = ± 1`.  Then the composite of the five mutations is the exchange of `a 0` and
`b 0`: for every additive map `P` that exchanges `a 0` and `b 0`, moves every vector by a
combination of them and carries `ω 5` to `ω 0`, one has `E 5 x = E 0 (P x)`. -/
theorem pentagon_of_recursion {q : Kˣ} (ω : ℕ → L →+ L →+ ℤ) (E : ℕ → L → D) (M : ℕ → L →+ L)
    (a b : ℕ → L) (P : L →+ L)
    (hω : ∀ k ≤ 5, ∀ x, ω k x x = 0)
    (hE : ∀ k ≤ 5, IsTwisted q (ω k) (E k))
    (ha : ∀ k < 5, a (k + 1) = b k) (hb : ∀ k < 5, b (k + 1) = a k)
    (hMiso : ∀ k < 5, ∀ x y, ω k (M k x) (M k y) = ω (k + 1) x y)
    (hMa : ∀ k < 5, M k (a k) = -a k)
    (hMb : ∀ k < 5, M k (b k) = b k + if ω k (a k) (b k) = 1 then a k else 0)
    (hMx : ∀ k < 5, ∀ x, ∃ n : ℤ, M k x = x + n • a k)
    (hrec : ∀ k < 5, ∀ x,
      E (k + 1) x = dilogRatio q (E k (a k)) (ω k (M k x) (a k)) * E k (M k x))
    (hab : ω 0 (a 0) (b 0) = 1 ∨ ω 0 (a 0) (b 0) = -1)
    (hPa : P (a 0) = b 0) (hPb : P (b 0) = a 0)
    (hPx : ∀ x, ∃ m n : ℤ, P x = x + m • a 0 + n • b 0)
    (hPiso : ∀ x y, ω 0 (P x) (P y) = ω 5 x y) (x : L) : E 5 x = E 0 (P x) := by
  -- the pairing of the two distinguished vectors is the same at all levels
  have hε : ∀ k ≤ 5, ω k (a k) (b k) = ω 0 (a 0) (b 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < 5 := by omega
      rw [← ih (by omega), ha k hk', hb k hk', ← hMiso k hk', hMa k hk', hMb k hk']
      split_ifs with h1
      · simp only [map_add, map_neg, AddMonoidHom.add_apply, hω k (by omega), add_zero]
        rw [form_antisymm (hω k (by omega)) (b k) (a k), neg_neg]
      · simp only [add_zero, map_neg]
        rw [form_antisymm (hω k (by omega)) (b k) (a k), neg_neg]
  have hanti : ∀ k ≤ 5, ∀ y z, ω k y z = -ω k z y := fun k hk => form_antisymm (hω k hk)
  -- the flipped generator is inverted
  have hVstep : ∀ k < 5, E (k + 1) (a k) = (E k (a k))⁻¹ := by
    intro k hk
    rw [hrec k hk, hMa k hk, map_neg, AddMonoidHom.neg_apply, hω k (by omega), neg_zero,
      dilogRatio_zero, one_mul, (hE k (by omega)).map_neg (hω k (by omega))]
  -- the rank two part: Liu's period five recursion
  have hrank2 : E 5 (a 5) = E 0 (a 0) ∧ E 5 (b 5) = E 0 (b 0) := by
    rcases hab with h1 | h1
    · refine pentagon_period' q (fun k => E k (a k)) (fun k => E k (b k)) ?_ ?_ ?_ ?_
      · intro k hk
        exact (hE k hk).ne_zero _
      · intro k hk
        have h2 := (hE k (by omega)).mul_comm' (a k) (b k)
        rw [hanti k (by omega) (b k) (a k), hε k (by omega), h1] at h2
        have h3 : ((q ^ ((1 : ℤ) - -1) : Kˣ) : K) = (q : K) * q := by
          rw [show ((1 : ℤ) - -1) = 2 by norm_num, zpow_two, Units.val_mul]
        rw [h3] at h2
        exact h2
      · intro k hk
        have h2 : ω k (b k + a k) (a k) = -1 := by
          rw [map_add, AddMonoidHom.add_apply, hω k (by omega), add_zero,
            hanti k (by omega) (b k) (a k), hε k (by omega), h1]
        have h3 : -ω k (b k) (a k) = 1 := by
          rw [hanti k (by omega) (b k) (a k), hε k (by omega), h1, neg_neg]
        show E (k + 1) (a (k + 1)) = _
        rw [ha k hk, hrec k hk, hMb k hk, if_pos (by rw [hε k (by omega), h1]), h2,
          dilogRatio_neg_one, (hE k (by omega)).map_add (b k) (a k), h3, zpow_one]
      · intro k hk
        show E (k + 1) (b (k + 1)) = _
        rw [hb k hk]
        exact hVstep k hk
    · refine pentagon_period (q := (q : K)) (fun k => E k (a k)) (fun k => E k (b k))
        ?_ ?_ ?_ ?_
      · intro k hk
        exact (hE k (by omega)).ne_zero _
      · have h2 := (hE 0 (by omega)).mul_comm' (b 0) (a 0)
        rw [hanti 0 (by omega) (b 0) (a 0), h1] at h2
        have h3 : ((q ^ (-(-1 : ℤ) - -1) : Kˣ) : K) = (q : K) * q := by
          rw [show (-(-1 : ℤ) - -1) = 2 by norm_num, zpow_two, Units.val_mul]
        rw [h3] at h2
        exact h2
      · intro k hk
        have h2 : ω k (b k) (a k) = 1 := by
          rw [hanti k (by omega) (b k) (a k), hε k (by omega), h1, neg_neg]
        show E (k + 1) (a (k + 1)) = _
        rw [ha k hk, hrec k hk, hMb k hk, if_neg (by rw [hε k (by omega), h1]; norm_num),
          add_zero, h2, dilogRatio_one]
      · intro k hk
        show E (k + 1) (b (k + 1)) = _
        rw [hb k hk]
        exact hVstep k hk
  -- the distinguished vectors at each level are `a 0` and `b 0`
  have hcases : ∀ k ≤ 5, (a k = a 0 ∧ b k = b 0) ∨ (a k = b 0 ∧ b k = a 0) := by
    intro k
    induction k with
    | zero => intro _; exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by rw [ha k (by omega), h2], by rw [hb k (by omega), h1]⟩
      · exact Or.inl ⟨by rw [ha k (by omega), h2], by rw [hb k (by omega), h1]⟩
  -- vectors orthogonal to both distinguished vectors are carried along by the monomial maps
  have hperp : ∀ j ≤ 5, ∀ y, ω 5 y (a 0) = 0 → ω 5 y (b 0) = 0 →
      ∃ z, ω (5 - j) z (a 0) = 0 ∧ ω (5 - j) z (b 0) = 0 ∧ E 5 y = E (5 - j) z ∧
        ∃ m n : ℤ, z = y + m • a 0 + n • b 0 := by
    intro j
    induction j with
    | zero =>
      intro _ y h1 h2
      exact ⟨y, h1, h2, rfl, 0, 0, by rw [zero_smul, zero_smul, add_zero, add_zero]⟩
    | succ j ih =>
      intro hj y h1 h2
      obtain ⟨z, hz1, hz2, hz3, m, n, hz4⟩ := ih (by omega) y h1 h2
      have hk : 5 - (j + 1) < 5 := by omega
      have hk1 : 5 - j = 5 - (j + 1) + 1 := by omega
      rw [hk1] at hz1 hz2 hz3
      generalize 5 - (j + 1) = k at hk hz1 hz2 hz3 ⊢
      have hza : ω (k + 1) z (a k) = 0 ∧ ω (k + 1) z (b k) = 0 := by
        rcases hcases k (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact ⟨hz1, hz2⟩
        · rw [e1, e2]; exact ⟨hz2, hz1⟩
      have h3 : ω k (M k z) (a k) = 0 := by
        have h5 : a k = -(M k (a k)) := by rw [hMa k hk, neg_neg]
        rw [h5, map_neg, hMiso k hk, hza.1, neg_zero]
      have h4 : ω k (M k z) (b k) = 0 := by
        have h5 := hMiso k hk z (b k)
        rw [hMb k hk, map_add, hza.2] at h5
        split_ifs at h5 with h6
        · rw [h3, add_zero] at h5; exact h5
        · rw [map_zero, add_zero] at h5; exact h5
      obtain ⟨n', hn'⟩ := hMx k hk z
      refine ⟨M k z, ?_, ?_, ?_, ?_⟩
      · rcases hcases k (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [← e1]; exact h3
        · rw [← e2]; exact h4
      · rcases hcases k (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [← e2]; exact h4
        · rw [← e1]; exact h3
      · rw [hz3, hrec k hk, h3, dilogRatio_zero, one_mul]
      · rcases hcases k (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · refine ⟨m + n', n, ?_⟩
          rw [hn', hz4, e1, add_smul]; abel
        · refine ⟨m, n + n', ?_⟩
          rw [hn', hz4, e1, add_smul]; abel
  have hε1 : ω 0 (a 0) (b 0) * ω 0 (a 0) (b 0) = 1 := by
    rcases hab with h | h <;> rw [h] <;> norm_num
  have hε0 : ω 0 (a 0) (b 0) ≠ 0 := by
    intro h; rw [h] at hε1; norm_num at hε1
  have hperp0 : ∀ y, ω 5 y (a 0) = 0 → ω 5 y (b 0) = 0 → E 5 y = E 0 (P y) := by
    intro y h1 h2
    obtain ⟨z, hz1, hz2, hz3, m, n, hz4⟩ := hperp 5 le_rfl y h1 h2
    obtain ⟨m', n', hP⟩ := hPx y
    have hp1 : ω 0 (P y) (a 0) = 0 := by rw [← hPb, hPiso]; exact h2
    have hp2 : ω 0 (P y) (b 0) = 0 := by rw [← hPa, hPiso]; exact h1
    have hd : z = P y + (m - m') • a 0 + (n - n') • b 0 := by
      rw [hz4, hP, sub_smul, sub_smul]; abel
    rw [Nat.sub_self] at hz1 hz2 hz3
    have e1 : ω 0 z (a 0) = -((n - n') * ω 0 (a 0) (b 0)) := by
      rw [hd, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hp1, map_zsmul,
        map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hω 0 (by omega),
        hanti 0 (by omega) (b 0) (a 0), smul_zero, zero_add, zero_add, smul_eq_mul, mul_neg]
    have e2 : ω 0 z (b 0) = (m - m') * ω 0 (a 0) (b 0) := by
      rw [hd, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hp2, map_zsmul,
        map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hω 0 (by omega),
        smul_zero, zero_add, add_zero, smul_eq_mul]
    rw [hz1, zero_eq_neg] at e1
    rw [hz2] at e2
    have hn : n - n' = 0 := (mul_eq_zero.mp e1).resolve_right hε0
    have hm : m - m' = 0 := (mul_eq_zero.mp e2.symm).resolve_right hε0
    rw [hm, hn, zero_smul, zero_smul, add_zero, add_zero] at hd
    rw [hz3, hd]
  -- the two distinguished vectors
  have ha5 : a 5 = b 0 := by
    rw [ha 4 (by omega), hb 3 (by omega), ha 2 (by omega), hb 1 (by omega), ha 0 (by omega)]
  have hb5 : b 5 = a 0 := by
    rw [hb 4 (by omega), ha 3 (by omega), hb 2 (by omega), ha 1 (by omega), hb 0 (by omega)]
  have hT5 := hE 5 le_rfl
  have hT0 : IsTwisted q (ω 5) (fun y => E 0 (P y)) := (hE 0 (by omega)).comp P hPiso
  have hagree_a : E 5 (a 0) = E 0 (P (a 0)) := by
    rw [hPa, ← hb5]; exact hrank2.2
  have hagree_b : E 5 (b 0) = E 0 (P (b 0)) := by
    rw [hPb, ← ha5]; exact hrank2.1
  -- decomposition of `x` along the distinguished vectors and their orthogonal
  have h5ab : ω 5 (a 0) (b 0) = -ω 0 (a 0) (b 0) := by
    rw [← hPiso, hPa, hPb, hanti 0 (by omega)]
  have h5ba : ω 5 (b 0) (a 0) = ω 0 (a 0) (b 0) := by
    rw [hanti 5 le_rfl, h5ab, neg_neg]
  have hx1 : ω 5 (x - (-ω 0 (a 0) (b 0) * ω 5 x (b 0)) • a 0 -
      (ω 0 (a 0) (b 0) * ω 5 x (a 0)) • b 0) (a 0) = 0 := by
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
      hω 5 le_rfl, h5ba, smul_eq_mul]
    linear_combination (-(ω 5 x (a 0))) * hε1
  have hx2 : ω 5 (x - (-ω 0 (a 0) (b 0) * ω 5 x (b 0)) • a 0 -
      (ω 0 (a 0) (b 0) * ω 5 x (a 0)) • b 0) (b 0) = 0 := by
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
      hω 5 le_rfl, h5ab, smul_eq_mul]
    linear_combination (-(ω 5 x (b 0))) * hε1
  have hxdec : x = (-ω 0 (a 0) (b 0) * ω 5 x (b 0)) • a 0 +
      (ω 0 (a 0) (b 0) * ω 5 x (a 0)) • b 0 +
      (x - (-ω 0 (a 0) (b 0) * ω 5 x (b 0)) • a 0 - (ω 0 (a 0) (b 0) * ω 5 x (a 0)) • b 0) := by
    abel
  have hfin := hT5.eq_add hT0 (hT5.eq_add hT0
    (hT5.eq_zsmul hT0 (hω 5 le_rfl) hagree_a (-ω 0 (a 0) (b 0) * ω 5 x (b 0)))
    (hT5.eq_zsmul hT0 (hω 5 le_rfl) hagree_b (ω 0 (a 0) (b 0) * ω 5 x (a 0))))
    (hperp0 _ hx1 hx2)
  rw [← hxdec] at hfin
  exact hfin

end Pentagon

end Skein
