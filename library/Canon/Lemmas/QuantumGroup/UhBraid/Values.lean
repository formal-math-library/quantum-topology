/-
Lusztig's braid operators on the h-adic quantized enveloping algebra: the values on the
generators, their Cartan weights and the exponentials of the Cartan part.
-/
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.QuantumGroup.DividedPower
import Mathlib.Tactic.NoncommRing

/-!
# The values of the braid operators of `U_h(𝔤)` on the generators

Lusztig's braid operator `T_i` (his `T''_{i,1}`) of the `h`-adic quantized enveloping algebra
`U_h(𝔤) = QuantumGroup.UhB k C t` is the continuous algebra endomorphism with

* `T_i (E_i) = -F_i K_i` and `T_i (F_i) = -K_i⁻¹ E_i`;
* `T_i (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` and
  `T_i (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)` for `j ≠ i`, `r = -a_ij`, with
  divided powers at `q_i = q ^ d_i`;
* `T_i (H_j) = H_j - a_ji H_i`, the Cartan generator of the reflected simple root.

This file defines these values and proves the part of the defining relations of `U_h(𝔤)` between
them that involves the Cartan generators: the values on the `H_j` commute, and the values on
the `E_j` and `F_j` are weight vectors of weights `a_mj` and `-a_mj` for the value on `H_m`.
It also identifies the exponentials `e^{d_j t h T_i (H_j)}` with the elements
`K_j K_i^(-a_ij)`.

## Main definitions

* `QuantumGroup.UhB.braidE`, `QuantumGroup.UhB.braidF`, `QuantumGroup.UhB.braidH`: the values.
* `QuantumGroup.UhB.expUnit b s`: the unit `e^{X s b}` of a complete algebra.

## Main statements

* `QuantumGroup.UhB.braidH_mul_braidE_sub`, `QuantumGroup.UhB.braidH_mul_braidF_sub`,
  `QuantumGroup.UhB.braidH_mul_braidH`: the relations with the Cartan part.
* `QuantumGroup.UhB.expUnit_braidH`: `e^{d_j t h (H_j - a_ji H_i)} = K_j K_i^(-a_ij)`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

section Weight

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The product of two eigenvectors of a commutator `[h, ·]` is an eigenvector, and the
eigenvalues add. -/
theorem comm_mul_of_comm {h x y : B} {a b : ℤ} (hx : h * x - x * h = a • x)
    (hy : h * y - y * h = b • y) : h * (x * y) - x * y * h = (a + b) • (x * y) := by
  have e : h * (x * y) - x * y * h = (h * x - x * h) * y + x * (h * y - y * h) := by
    noncomm_ring
  rw [e, hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

/-- The powers of an eigenvector of a commutator `[h, ·]` are eigenvectors. -/
theorem comm_pow_of_comm {h x : B} {a : ℤ} (hx : h * x - x * h = a • x) (n : ℕ) :
    h * x ^ n - x ^ n * h = (n * a) • x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, comm_mul_of_comm ih hx]
    congr 1
    push_cast
    ring

/-- A scalar multiple of an eigenvector of a commutator `[h, ·]` is an eigenvector. -/
theorem comm_smul_of_comm {h x : B} {a : ℤ} (c : R) (hx : h * x - x * h = a • x) :
    h * (c • x) - c • x * h = a • (c • x) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx, smul_comm]

/-- The negative of an eigenvector of a commutator `[h, ·]` is an eigenvector. -/
theorem comm_neg_of_comm {h x : B} {a : ℤ} (hx : h * x - x * h = a • x) :
    h * -x - -x * h = a • -x := by
  rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hx, smul_neg]

/-- A sum of eigenvectors of a commutator `[h, ·]` for one eigenvalue is an eigenvector. -/
theorem comm_sum_of_comm {ι : Type*} (s : Finset ι) {h : B} {x : ι → B} {a : ℤ}
    (hx : ∀ l ∈ s, h * x l - x l * h = a • x l) :
    h * (∑ l ∈ s, x l) - (∑ l ∈ s, x l) * h = a • ∑ l ∈ s, x l := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl hx

/-- The divided powers of an eigenvector of a commutator `[h, ·]` are eigenvectors. -/
theorem comm_dividedPower_of_comm (v : Rˣ) {h x : B} {a : ℤ} (hx : h * x - x * h = a • x)
    (n : ℕ) :
    h * dividedPowerB v x n - dividedPowerB v x n * h = (n * a) • dividedPowerB v x n :=
  comm_smul_of_comm _ (comm_pow_of_comm hx n)

end Weight

section ExpUnit

variable {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The unit `e^{X s b}` of a complete algebra, for an element `b` and a scalar series `s`: the
value at `b` of the exponential series in `X T s`, with inverse `e^{-X s b}`. -/
noncomputable def expUnit (b : B) (s : k⟦X⟧) : Bˣ where
  val := cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s))
  inv := cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s))
  val_inv := cartanEval_exp_mul_neg s b
  inv_val := by
    rw [← map_mul, mul_comm, exp_subst_mul_neg (constantCoeff_cartanArg k s), map_one]

/-- The value of the unit `e^{X s b}`. -/
theorem expUnit_val (b : B) (s : k⟦X⟧) :
    (expUnit b s : B) = cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s)) :=
  rfl

/-- The value of the inverse of the unit `e^{X s b}`. -/
theorem expUnit_inv_val (b : B) (s : k⟦X⟧) :
    (((expUnit b s)⁻¹ : Bˣ) : B) =
      cartanEval k b ((exp (Polynomial k)).subst (-cartanArg k s)) :=
  rfl

/-- `e^{X s (b₁ + b₂)} = e^{X s b₁} e^{X s b₂}` for commuting elements. -/
theorem expUnit_add {b₁ b₂ : B} (hb : Commute b₁ b₂) (s : k⟦X⟧) :
    expUnit (b₁ + b₂) s = expUnit b₁ s * expUnit b₂ s :=
  Units.ext (cartanEval_add_exp s hb)

/-- `e^{X s 0} = 1`. -/
theorem expUnit_zero (s : k⟦X⟧) : expUnit (0 : B) s = 1 := by
  refine Units.ext ?_
  have h := cartanEval_algebraMap_exp (B := B) s (0 : k)
  rw [map_zero, map_zero, zero_mul, exp_subst_zero, map_one] at h
  exact h

/-- `e^{X s (-b)} = (e^{X s b})⁻¹`. -/
theorem expUnit_neg (b : B) (s : k⟦X⟧) : expUnit (-b) s = (expUnit b s)⁻¹ :=
  Units.ext (cartanEval_neg_exp s b)

/-- `e^{X s (z b)} = (e^{X s b})^z` for an integer `z`. -/
theorem expUnit_zsmul (z : ℤ) (b : B) (s : k⟦X⟧) : expUnit (z • b) s = expUnit b s ^ z := by
  induction z using Int.induction_on with
  | zero => rw [zero_smul, expUnit_zero, zpow_zero]
  | succ n ih =>
    rw [add_smul, one_smul, expUnit_add ((Commute.refl b).smul_left _), ih, zpow_add_one]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg,
      expUnit_add (((Commute.refl b).smul_left _).neg_right), ih, expUnit_neg, zpow_sub_one]

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] in
/-- The series `e^{X T (n s)}` is the `n`-th power of the series `e^{X T s}`. -/
theorem exp_subst_cartanArg_nsmul (n : ℕ) (s : k⟦X⟧) :
    (exp (Polynomial k)).subst (cartanArg k (n • s)) =
      (exp (Polynomial k)).subst (cartanArg k s) ^ n := by
  have hmul : ∀ m : ℕ, cartanArg k (m • s) =
      PowerSeries.C (m : Polynomial k) * cartanArg k s := fun m => by
    rw [cartanArg, cartanArg, map_nsmul, nsmul_eq_mul, map_natCast]
    ring
  induction n with
  | zero =>
    rw [zero_smul, pow_zero]
    have h0 : cartanArg k (0 : k⟦X⟧) = 0 := by simp [cartanArg]
    rw [h0, exp_subst_zero]
  | succ n ih =>
    rw [hmul (n + 1), Nat.cast_add, Nat.cast_one,
      exp_subst_add_mul _ _ (constantCoeff_cartanArg k s), map_one, one_mul, ← hmul, ih,
      pow_succ]

/-- `e^{X (n s) b} = (e^{X s b})^n` for a natural number `n`. -/
theorem expUnit_nsmul_right (n : ℕ) (b : B) (s : k⟦X⟧) :
    expUnit b (n • s) = expUnit b s ^ n := by
  refine Units.ext ?_
  rw [expUnit_val, exp_subst_cartanArg_nsmul, map_pow, Units.val_pow_eq_pow_val, expUnit_val]

/-- A unit to an integer power, as the product of a power of the unit and a power of its
inverse with the natural numbers `z⁺` and `z⁻` as exponents. -/
theorem _root_.Units.val_zpow_eq_pow_toNat_mul {M : Type*} [Monoid M] (u : Mˣ) (z : ℤ) :
    ((u ^ z : Mˣ) : M) = (u : M) ^ z.toNat * ((u⁻¹ : Mˣ) : M) ^ (-z).toNat := by
  rcases le_total 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hz
    simp

end ExpUnit

section Values

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The value on `E_j` of Lusztig's braid operator `T_i` of `U_h(𝔤)`: `-F_i K_i` for `j = i`,
and `∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` with `r = -a_ij` and divided powers at
`q_i = q ^ d_i` for `j ≠ i`. -/
noncomputable def braidE (i j : I) : UhB k C t :=
  if j = i then -(F k C t i * (K k C t i : UhB k C t))
  else ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
    ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (-(s : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
      (dividedPowerB (q k t ^ C.d i) (E k C t i) ((-C.cartan i j).toNat - s) * E k C t j *
        dividedPowerB (q k t ^ C.d i) (E k C t i) s)

/-- The value on `F_j` of Lusztig's braid operator `T_i` of `U_h(𝔤)`: `-K_i⁻¹ E_i` for
`j = i`, and `∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)` with `r = -a_ij` and divided
powers at `q_i = q ^ d_i` for `j ≠ i`. -/
noncomputable def braidF (i j : I) : UhB k C t :=
  if j = i then -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)
  else ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
    ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (s : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
      (dividedPowerB (q k t ^ C.d i) (F k C t i) s * F k C t j *
        dividedPowerB (q k t ^ C.d i) (F k C t i) ((-C.cartan i j).toNat - s))

omit [DecidableEq I] in
/-- The value on `H_j` of Lusztig's braid operator `T_i` of `U_h(𝔤)`: the element
`H_j - a_ji H_i`, the Cartan generator attached to the coroot of the reflected simple root
`s_i (α_j)`. -/
noncomputable def braidH (i j : I) : UhB k C t :=
  H k C t j - C.cartan j i • H k C t i

omit [DecidableEq I] in
/-- The values of `T_i` on the Cartan generators commute. -/
theorem braidH_mul_braidH (i j l : I) :
    braidH k C t i j * braidH k C t i l = braidH k C t i l * braidH k C t i j := by
  have h : ∀ a b : I, Commute (H k C t a) (H k C t b) := fun a b => H_mul_H k C t a b
  exact (((h j l).sub_right ((h j i).smul_right _)).sub_left
    (((h i l).sub_right ((h i i).smul_right _)).smul_left _)).eq

/-- The value of `T_i` on `E_j` is a weight vector for the Cartan generators, of weight the
reflected simple root: `[H_m, T_i (E_j)] = (a_mj - a_ij a_mi) T_i (E_j)`. -/
theorem H_mul_braidE_sub (i j m : I) :
    H k C t m * braidE k C t i j - braidE k C t i j * H k C t m =
      (C.cartan m j - C.cartan i j * C.cartan m i) • braidE k C t i j := by
  by_cases hj : j = i
  · subst hj
    rw [braidE, if_pos rfl]
    have h1 : H k C t m * F k C t j - F k C t j * H k C t m = (-C.cartan m j) • F k C t j := by
      rw [H_mul_F_sub, neg_smul]
    have h2 : H k C t m * (K k C t j : UhB k C t) - (K k C t j : UhB k C t) * H k C t m =
        (0 : ℤ) • (K k C t j : UhB k C t) := by
      rw [zero_smul, sub_eq_zero]
      exact (K_commute_H k C t j m).symm.eq
    have h3 := comm_neg_of_comm (comm_mul_of_comm h1 h2)
    rw [h3, C.cartan_diag]
    congr 1
    ring
  · rw [braidE, if_neg hj]
    have hnn : 0 ≤ -C.cartan i j := neg_nonneg.mpr (C.cartan_nonpos i j (Ne.symm hj))
    refine comm_sum_of_comm _ fun s hs => comm_smul_of_comm _ ?_
    have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [comm_mul_of_comm (comm_mul_of_comm
      (comm_dividedPower_of_comm _ (H_mul_E_sub k C t m i) _) (H_mul_E_sub k C t m j))
      (comm_dividedPower_of_comm _ (H_mul_E_sub k C t m i) _)]
    congr 1
    rw [Nat.cast_sub hs', Int.toNat_of_nonneg hnn]
    ring

/-- The value of `T_i` on `F_j` is a weight vector for the Cartan generators, of weight the
negative of the reflected simple root: `[H_m, T_i (F_j)] = -(a_mj - a_ij a_mi) T_i (F_j)`. -/
theorem H_mul_braidF_sub (i j m : I) :
    H k C t m * braidF k C t i j - braidF k C t i j * H k C t m =
      (-(C.cartan m j - C.cartan i j * C.cartan m i)) • braidF k C t i j := by
  have hF : ∀ l : I, H k C t m * F k C t l - F k C t l * H k C t m =
      (-C.cartan m l) • F k C t l := fun l => by rw [H_mul_F_sub, neg_smul]
  by_cases hj : j = i
  · subst hj
    rw [braidF, if_pos rfl]
    have h2 : H k C t m * (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) -
        (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * H k C t m =
        (0 : ℤ) • (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
      rw [zero_smul, sub_eq_zero]
      exact (K_commute_H k C t j m).units_inv_left.symm.eq
    have h3 := comm_neg_of_comm (comm_mul_of_comm h2 (H_mul_E_sub k C t m j))
    rw [h3, C.cartan_diag]
    congr 1
    ring
  · rw [braidF, if_neg hj]
    have hnn : 0 ≤ -C.cartan i j := neg_nonneg.mpr (C.cartan_nonpos i j (Ne.symm hj))
    refine comm_sum_of_comm _ fun s hs => comm_smul_of_comm _ ?_
    have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [comm_mul_of_comm (comm_mul_of_comm
      (comm_dividedPower_of_comm _ (hF i) _) (hF j)) (comm_dividedPower_of_comm _ (hF i) _)]
    congr 1
    rw [Nat.cast_sub hs', Int.toNat_of_nonneg hnn]
    ring

/-- The values of `T_i` satisfy the relation between `H_m` and `E_j`:
`[T_i (H_m), T_i (E_j)] = a_mj T_i (E_j)`. -/
theorem braidH_mul_braidE_sub (i m j : I) :
    braidH k C t i m * braidE k C t i j - braidE k C t i j * braidH k C t i m =
      C.cartan m j • braidE k C t i j := by
  have e : braidH k C t i m * braidE k C t i j - braidE k C t i j * braidH k C t i m =
      (H k C t m * braidE k C t i j - braidE k C t i j * H k C t m) -
        C.cartan m i • (H k C t i * braidE k C t i j - braidE k C t i j * H k C t i) := by
    rw [braidH, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [e, H_mul_braidE_sub, H_mul_braidE_sub, smul_smul, ← sub_smul, C.cartan_diag]
  congr 1
  ring

/-- The values of `T_i` satisfy the relation between `H_m` and `F_j`:
`[T_i (H_m), T_i (F_j)] = -a_mj T_i (F_j)`. -/
theorem braidH_mul_braidF_sub (i m j : I) :
    braidH k C t i m * braidF k C t i j - braidF k C t i j * braidH k C t i m =
      -(C.cartan m j • braidF k C t i j) := by
  have e : braidH k C t i m * braidF k C t i j - braidF k C t i j * braidH k C t i m =
      (H k C t m * braidF k C t i j - braidF k C t i j * H k C t m) -
        C.cartan m i • (H k C t i * braidF k C t i j - braidF k C t i j * H k C t i) := by
    rw [braidH, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [e, H_mul_braidF_sub, H_mul_braidF_sub, smul_smul, ← sub_smul, C.cartan_diag, ← neg_smul]
  congr 1
  ring

omit [DecidableEq I] in
/-- The element `K_i` is the unit `e^{d_i t h H_i}`. -/
theorem K_eq_expUnit (i : I) : K k C t i = expUnit (H k C t i) (C.d i • t) :=
  Units.ext (K_eq_cartanEval k C t i)

omit [DecidableEq I] in
/-- The exponential of the value of `T_i` on `H_j`:
`e^{d_j t h (H_j - a_ji H_i)} = K_j K_i^(-a_ij)`. -/
theorem expUnit_braidH (i j : I) :
    expUnit (braidH k C t i j) (C.d j • t) = K k C t j * K k C t i ^ (-C.cartan i j) := by
  have h1 : braidH k C t i j = H k C t j + (-C.cartan j i) • H k C t i := by
    rw [braidH, neg_smul, sub_eq_add_neg]
  have hc : Commute (H k C t j) ((-C.cartan j i) • H k C t i) :=
    Commute.smul_right (H_mul_H k C t j i) _
  rw [h1, expUnit_add hc, expUnit_zsmul, K_eq_expUnit, K_eq_expUnit]
  congr 1
  rw [expUnit_nsmul_right, expUnit_nsmul_right, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul]
  congr 1
  have := C.symm j i
  linarith

end Values

end UhB

end QuantumGroup
