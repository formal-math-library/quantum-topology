/-
Basic identities of the cyclic quantum dilogarithm.
-/
import Canon.QuantumHyperbolic.MatrixDilogarithm
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Basic identities of the cyclic quantum dilogarithm

The recursion, period and reflection of the product `ω` on the curve `u ^ N + v ^ N = 1`, the
`N`-th power of the function `h`, and the relation between `h x`, `h x⁻¹` and `[x]`.  Values are
compared up to `2N`-th roots of unity, which for odd `N` are a sign times an `N`-th root of unity,
or, where the sign is known, up to `N`-th roots of unity.

## Main definitions

* `SpineCalculus.Dilogarithm.half N`: the residue `(N + 1) / 2`, the inverse of `2` for odd `N`.
* `SpineCalculus.Dilogarithm.PhaseEq N a b`: `a` is `b` times a `2N`-th root of unity.
* `SpineCalculus.Dilogarithm.RootEq N a b`: `a` is `b` times an `N`-th root of unity.
* `SpineCalculus.Dilogarithm.geomMean N x`: the bracket `[x] = N⁻¹ (1 + x + ⋯ + x ^ (N - 1))`.
* `SpineCalculus.Dilogarithm.weightedProd N x`: the product of `(1 - x ζ ^ j) ^ j`.
-/

noncomputable section

open Finset QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable (N : ℕ)

/-- The character `a ↦ exp (2πi a / N)` of the residues, written briefly. -/
abbrev chi [NeZero N] : AddChar (ZMod N) ℂ := ZMod.stdAddChar

/-- The residue `p + 1` for `N = 2p + 1`, inverse to `2` when `N` is odd. -/
def half : ZMod N := ((N / 2 + 1 : ℕ) : ZMod N)

/-- The complex number `a` is `b` times a `2N`-th root of unity. -/
def PhaseEq (a b : ℂ) : Prop := ∃ c : ℂ, c ^ (2 * N) = 1 ∧ a = c * b

/-- The complex number `a` is `b` times an `N`-th root of unity. -/
def RootEq (a b : ℂ) : Prop := ∃ c : ℂ, c ^ N = 1 ∧ a = c * b

variable {N}

/-- A number differs from itself by the phase `1`. -/
theorem PhaseEq.refl (a : ℂ) : PhaseEq N a a := ⟨1, one_pow _, (one_mul a).symm⟩

/-- Phases multiply. -/
theorem PhaseEq.mul {a b a' b' : ℂ} (h : PhaseEq N a b) (h' : PhaseEq N a' b') :
    PhaseEq N (a * a') (b * b') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', by rw [mul_pow, hc, hc', one_mul], by ring⟩

/-- Equality up to phase is transitive. -/
theorem PhaseEq.trans {a b d : ℂ} (h : PhaseEq N a b) (h' : PhaseEq N b d) : PhaseEq N a d := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', by rw [mul_pow, hc, hc', one_mul], by ring⟩

/-- Equality up to phase is symmetric. -/
theorem PhaseEq.symm [NeZero N] {a b : ℂ} (h : PhaseEq N a b) : PhaseEq N b a := by
  obtain ⟨c, hc, rfl⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero two_ne_zero (NeZero.ne N))] at hc
    exact zero_ne_one hc
  exact ⟨c⁻¹, by rw [inv_pow, hc, inv_one], by rw [inv_mul_cancel_left₀ hc0]⟩

/-- A number differs from itself by the root `1`. -/
theorem RootEq.refl (a : ℂ) : RootEq N a a := ⟨1, one_pow _, (one_mul a).symm⟩

/-- Roots of unity multiply. -/
theorem RootEq.mul {a b a' b' : ℂ} (h : RootEq N a b) (h' : RootEq N a' b') :
    RootEq N (a * a') (b * b') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', by rw [mul_pow, hc, hc', one_mul], by ring⟩

/-- Equality up to a root of unity is transitive. -/
theorem RootEq.trans {a b d : ℂ} (h : RootEq N a b) (h' : RootEq N b d) : RootEq N a d := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', by rw [mul_pow, hc, hc', one_mul], by ring⟩

/-- Equality up to a root of unity is symmetric. -/
theorem RootEq.symm [NeZero N] {a b : ℂ} (h : RootEq N a b) : RootEq N b a := by
  obtain ⟨c, hc, rfl⟩ := h
  have hc0 : c ≠ 0 := by rintro rfl; simp [NeZero.ne N] at hc
  exact ⟨c⁻¹, by rw [inv_pow, hc, inv_one], by rw [inv_mul_cancel_left₀ hc0]⟩

/-- An `N`-th root of unity is a phase. -/
theorem RootEq.phaseEq {a b : ℂ} (h : RootEq N a b) : PhaseEq N a b := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, by rw [mul_comm 2 N, pow_mul, hc, one_pow], rfl⟩

/-- A number with the same `N`-th power as a non-zero one differs from it by a root of unity. -/
theorem rootEq_of_pow_eq {a b : ℂ} (hb : b ≠ 0) (h : a ^ N = b ^ N) : RootEq N a b :=
  ⟨a / b, by rw [div_pow, h, div_self (pow_ne_zero _ hb)], (div_mul_cancel₀ a hb).symm⟩

/-- Numbers equal up to a root of unity have equal `N`-th powers. -/
theorem RootEq.pow_eq {a b : ℂ} (h : RootEq N a b) : a ^ N = b ^ N := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [mul_pow, hc, one_mul]

/-- A number with the same `2N`-th power as a non-zero one differs from it by a phase. -/
theorem phaseEq_of_pow_eq {a b : ℂ} (hb : b ≠ 0) (h : a ^ (2 * N) = b ^ (2 * N)) :
    PhaseEq N a b :=
  ⟨a / b, by rw [div_pow, h, div_self (pow_ne_zero _ hb)], (div_mul_cancel₀ a hb).symm⟩

/-- For odd `N` a phase is a sign times an `N`-th root of unity. -/
theorem PhaseEq.exists_sign_mul (hN : Odd N) {a b : ℂ} (h : PhaseEq N a b) :
    ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧ a = ε * ξ * b := by
  obtain ⟨c, hc, rfl⟩ := h
  have h1 : c ^ N = 1 ∨ c ^ N = -1 := by
    rw [← mul_self_eq_one_iff, ← sq, ← pow_mul, mul_comm N 2, hc]
  rcases h1 with h1 | h1
  · exact ⟨1, c, Or.inl rfl, h1, by ring⟩
  · exact ⟨-1, -c, Or.inr rfl, by rw [hN.neg_pow, h1, neg_neg], by ring⟩

section Character

variable [NeZero N]


/-- The values of the standard character are non-zero. -/
theorem chi_ne_zero (a : ZMod N) : chi N a ≠ 0 := by
  simp [ZMod.stdAddChar_apply]

/-- The values of the standard character are `N`-th roots of unity. -/
theorem chi_pow_card (a : ZMod N) : chi N a ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- The character takes `1` to a primitive `N`-th root of unity. -/
theorem chi_isPrimitiveRoot : IsPrimitiveRoot (chi N 1) N := by
  convert Complex.isPrimitiveRoot_exp N (NeZero.ne N) using 1
  simpa using ZMod.stdAddChar_coe (N := N) 1

/-- The value at a natural number is the power of the primitive root. -/
theorem chi_natCast (j : ℕ) : chi N (j : ZMod N) = chi N 1 ^ j := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one]

/-- The factors `1 - u ζ ^ a` do not vanish off `u ^ N = 1`. -/
theorem one_sub_ne_zero {u : ℂ} (hu : u ^ N ≠ 1) (a : ZMod N) : 1 - u * chi N a ≠ 0 :=
  fun h => hu <| by
  simpa [mul_pow, chi_pow_card] using congrArg (· ^ N) (sub_eq_zero.1 h).symm

/-- Induction over the residues by successors. -/
theorem zmod_induction {P : ZMod N → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ZMod N) :
    P n := by
  rw [← ZMod.natCast_zmod_val n]
  induction n.val with
  | zero => simpa using h0
  | succ k ih => simpa using hs _ ih

omit [NeZero N] in
/-- The half is inverse to `2`. -/
theorem half_mul_two (hN : Odd N) : half N * 2 = 1 := by
  obtain ⟨p, hp⟩ := hN
  rw [half, show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ← Nat.cast_mul]
  rw [show (N / 2 + 1) * 2 = N + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one]

end Character

variable (N)

/-- The bracket `[x] = N⁻¹ (1 + x + ⋯ + x ^ (N - 1))`. -/
def geomMean (x : ℂ) : ℂ := (∑ k ∈ range N, x ^ k) / (N : ℂ)

/-- The product of `(1 - x ζ ^ a) ^ a` over the representatives `a` in `[0, N)`. -/
def weightedProd [NeZero N] (x : ℂ) : ℂ :=
  ∏ a : ZMod N, (1 - x * ZMod.stdAddChar a) ^ a.val

/-- The product of `(1 - x ζ ^ a) ^ (N - a)` over the representatives `a` in `(0, N)`. -/
def coweightedProd [NeZero N] (x : ℂ) : ℂ :=
  ∏ a : ZMod N, (1 - x * ZMod.stdAddChar a) ^ (-a).val

/-- The sum of the squares of all residues. -/
def squareSum [NeZero N] : ZMod N := ∑ a : ZMod N, a ^ 2

variable {N}

section Products

variable [NeZero N]


/-- The product of `1 - u ζ ^ a` over all residues is `1 - u ^ N`. -/
theorem prod_one_sub (u : ℂ) : ∏ a : ZMod N, (1 - u * chi N a) = 1 - u ^ N := by
  have h := congrArg (Polynomial.eval 1)
    (X_pow_sub_C_eq_prod (chi_isPrimitiveRoot (N := N)) (Nat.pos_of_ne_zero (NeZero.ne N))
      (rfl : u ^ N = u ^ N))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    one_pow, Polynomial.eval_prod] at h
  rw [h, eq_comm]
  refine prod_bij (fun j _ => (j : ZMod N)) (fun _ _ => mem_univ _) (fun j hj k hk e => ?_)
    (fun a _ => ⟨a.val, mem_range.2 a.val_lt, ZMod.natCast_zmod_val a⟩)
    (fun j _ => by rw [chi_natCast, mul_comm])
  rw [mem_range] at hj hk
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, hj, hk] using congrArg ZMod.val e

/-- The product of `1 - u ζ ^ a` over the non-zero residues is `1 + u + ⋯ + u ^ (N - 1)`. -/
theorem prod_erase_one_sub (u : ℂ) :
    ∏ a ∈ univ.erase (0 : ZMod N), (1 - u * chi N a) = ∑ k ∈ range N, u ^ k := by
  rcases eq_or_ne u 1 with rfl | hu
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    subst hm
    have h := (chi_isPrimitiveRoot (N := m + 1)).prod_one_sub_pow_eq_order
    simp only [one_pow, sum_const, card_range, nsmul_one]
    rw [show ((m + 1 : ℕ) : ℂ) = m + 1 by push_cast; rfl, ← h, eq_comm]
    refine prod_bij (fun j _ => ((j + 1 : ℕ) : ZMod (m + 1))) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
      rw [ZMod.natCast_eq_zero_iff] at e
      exact absurd (Nat.le_of_dvd j.succ_pos e) (by omega)
    · intro j hj k hk e
      rw [mem_range] at hj hk
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at this <;> omega
    · intro a ha
      have ha0 : a.val ≠ 0 := fun e => (mem_erase.1 ha).1 ((ZMod.val_eq_zero a).1 e)
      refine ⟨a.val - 1, mem_range.2 (by have := a.val_lt; omega), ?_⟩
      rw [show a.val - 1 + 1 = a.val by omega, ZMod.natCast_zmod_val]
    · intro j _
      rw [chi_natCast, one_mul]
  · refine mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hu)) ?_
    rw [mul_neg_geom_sum, ← prod_one_sub, ← mul_prod_erase univ _ (mem_univ (0 : ZMod N))]
    simp

/-- The weights of `a` and `-a` add up to `N`, except at `0`. -/
theorem val_add_val_neg {a : ZMod N} (ha : a ≠ 0) : a.val + (-a).val = N := by
  have : NeZero a := ⟨ha⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := a.val_lt
  omega

/-- The two weighted products multiply to `(1 + x + ⋯ + x ^ (N - 1)) ^ N`. -/
theorem weightedProd_mul_coweightedProd (x : ℂ) :
    weightedProd N x * coweightedProd N x = (∑ k ∈ range N, x ^ k) ^ N := by
  rw [weightedProd, coweightedProd, ← prod_mul_distrib, ← prod_erase_one_sub, ← prod_pow,
    ← mul_prod_erase univ _ (mem_univ (0 : ZMod N))]
  simp only [neg_zero, ZMod.val_zero, pow_zero, one_mul]
  exact prod_congr rfl fun a ha => by
    rw [← pow_add, val_add_val_neg (mem_erase.1 ha).1]

/-- The representatives in `[0, N)` sum to `p N`. -/
theorem sum_val (hN : Odd N) : ∑ a : ZMod N, a.val = N / 2 * N := by
  obtain ⟨p, hp⟩ := hN
  have h : ∑ a : ZMod N, a.val = ∑ j ∈ range N, j := by
    refine (sum_bij (fun (j : ℕ) _ => (j : ZMod N)) (fun _ _ => mem_univ _) ?_
      (fun a _ => ⟨a.val, mem_range.2 a.val_lt, ZMod.natCast_zmod_val a⟩) (fun j hj => ?_)).symm
    · intro j hj k hk e
      rw [mem_range] at hj hk
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, hj, hk] using congrArg ZMod.val e
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hj)]
  have h2 := Finset.sum_range_id_mul_two N
  rw [← h, show N - 1 = N / 2 * 2 by omega] at h2
  exact Nat.eq_of_mul_eq_mul_right two_pos (by rw [h2]; ring)

/-- The product of `ζ ^ (a · a)` is `ζ` to the sum of squares. -/
theorem prod_chi_pow_val : ∏ a : ZMod N, chi N a ^ a.val = chi N (squareSum N) := by
  rw [squareSum]
  induction (univ : Finset (ZMod N)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, sum_cons, AddChar.map_add_eq_mul, ih, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, ZMod.natCast_zmod_val, sq]

/-- Reflection of the weighted product. -/
theorem weightedProd_inv (hN : Odd N) {x : ℂ} (hx : x ≠ 0) :
    weightedProd N x⁻¹ =
      (-1) ^ (N / 2) * chi N (squareSum N) * (x⁻¹) ^ (N / 2 * N) * coweightedProd N x := by
  have e : ∀ a : ZMod N,
      1 - x⁻¹ * chi N a = (-1) * chi N a * x⁻¹ * (1 - x * chi N (-a)) := fun a => by
    rw [AddChar.map_neg_eq_inv]
    field_simp [chi_ne_zero]
    ring
  rw [weightedProd, prod_congr rfl fun a _ => by rw [e a, mul_pow, mul_pow, mul_pow],
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, sum_val hN, prod_chi_pow_val]
  congr 1
  · congr 2
    obtain ⟨p, hp⟩ := hN
    rw [mul_comm, pow_mul, Odd.neg_one_pow ⟨p, hp⟩]
  · exact Fintype.prod_equiv (Equiv.neg _) _ _ fun a => by simp

/-- The `N`-th power of `g (x)` is the product of `(1 - x ζ ^ j) ^ j` over `1 ≤ j < N`. -/
theorem dilogG_pow_eq_prod (x : ℂ) :
    dilogG N x ^ N = ∏ j ∈ Ico 1 N, (1 - x * chi N (j : ZMod N)) ^ j := by
  rw [dilogG, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [← Complex.cpow_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)),
    Complex.cpow_natCast]

/-- The `N`-th power of `g (x)` is the weighted product. -/
theorem dilogG_pow (x : ℂ) : dilogG N x ^ N = weightedProd N x := by
  rw [dilogG_pow_eq_prod, weightedProd, ← mul_prod_erase univ _ (mem_univ (0 : ZMod N))]
  simp only [ZMod.val_zero, pow_zero, one_mul]
  refine prod_bij (fun j _ => (j : ZMod N)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Ico] at hj
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hj.1 h) (by omega)
  · intro j hj k hk h
    rw [mem_Ico] at hj hk
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, hj.2, hk.2] using congrArg ZMod.val h
  · intro a ha
    exact ⟨a.val, mem_Ico.2 ⟨Nat.pos_of_ne_zero fun e =>
      (mem_erase.1 ha).1 ((ZMod.val_eq_zero a).1 e), a.val_lt⟩, ZMod.natCast_zmod_val a⟩
  · intro j hj
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hj).2]

/-- The value `g (1)` is not zero. -/
theorem dilogG_one_ne_zero : dilogG N 1 ≠ 0 := fun h => by
  have h' := dilogG_pow (N := N) 1
  rw [h, zero_pow (NeZero.ne N), eq_comm] at h'
  have h'' := weightedProd_mul_coweightedProd (N := N) 1
  simp [h', NeZero.ne N, eq_comm] at h''

/-- The `2N`-th power of `g (1)`. -/
theorem dilogG_one_pow (hN : Odd N) :
    dilogG N 1 ^ (2 * N) = (-1) ^ (N / 2) * chi N (squareSum N) * (N : ℂ) ^ N := by
  have h1 : weightedProd N (1 : ℂ) =
      (-1) ^ (N / 2) * chi N (squareSum N) * coweightedProd N 1 := by
    simpa using weightedProd_inv hN (x := 1) one_ne_zero
  have h2 : weightedProd N (1 : ℂ) * coweightedProd N 1 = (N : ℂ) ^ N := by
    simpa using weightedProd_mul_coweightedProd (N := N) 1
  rw [mul_comm 2 N, pow_mul, dilogG_pow, sq]
  linear_combination weightedProd N (1 : ℂ) * h1 + ((-1) ^ (N / 2) * chi N (squareSum N)) * h2

/-- The `N`-th power of `h (x)`. -/
theorem dilogH_pow (x : ℂ) :
    dilogH N x ^ N = (x⁻¹) ^ (N / 2 * N) * weightedProd N x / weightedProd N 1 := by
  rw [dilogH, div_pow, mul_pow, dilogG_pow, dilogG_pow, zpow_neg, zpow_natCast, ← inv_pow,
    ← pow_mul]

/-- `h (x)` vanishes only at `0` and at the `N`-th roots of unity. -/
theorem dilogH_ne_zero {x : ℂ} (h0 : x ≠ 0) (hx : x ^ N ≠ 1) : dilogH N x ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (zpow_ne_zero _ h0) fun h => ?_) dilogG_one_ne_zero
  have h' := dilogG_pow (N := N) x
  rw [h, zero_pow (NeZero.ne N)] at h'
  exact prod_ne_zero_iff.2 (fun a _ => pow_ne_zero _ (one_sub_ne_zero hx a)) h'.symm

/-- The product `h (x) h (x⁻¹)` is `x ^ (-p) [x]` up to an `N`-th root of unity. -/
theorem dilogH_mul_dilogH_inv (hN : Odd N) {x : ℂ} (h0 : x ≠ 0) (hx : x ^ N ≠ 1) :
    RootEq N (dilogH N x * dilogH N x⁻¹) ((x⁻¹) ^ (N / 2) * geomMean N x) := by
  have hg : geomMean N x ≠ 0 := by
    refine div_ne_zero (fun h => hx ?_) (Nat.cast_ne_zero.2 (NeZero.ne N))
    have := mul_neg_geom_sum x N
    rw [h, mul_zero] at this
    linear_combination this
  have h1 : weightedProd N (1 : ℂ) ^ 2 = (-1) ^ (N / 2) * chi N (squareSum N) * (N : ℂ) ^ N := by
    rw [← dilogG_pow, ← pow_mul, mul_comm N 2, dilogG_one_pow hN]
  have key : (dilogH N x * dilogH N x⁻¹) ^ N = ((x⁻¹) ^ (N / 2) * geomMean N x) ^ N := by
    rw [mul_pow, mul_pow, dilogH_pow, dilogH_pow, weightedProd_inv hN h0, inv_inv, geomMean,
      div_pow, ← weightedProd_mul_coweightedProd, ← pow_mul, div_mul_div_comm, ← sq, h1]
    field_simp [chi_ne_zero, h0]
    rw [div_pow, one_pow]
    field_simp
  exact rootEq_of_pow_eq (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hg) key

end Products

section Omega

variable [NeZero N] {u v : ℂ}


/-- The product `ω` depends on the two ratios. -/
theorem omega_eq_ratio (x y z : ℂ) (n : ZMod N) :
    omega N x y z n = omega N (x / z) (y / z) 1 n := by
  simp [omega]

/-- `ω (0) = 1`. -/
theorem omega_zero (x y z : ℂ) : omega N x y z 0 = 1 := by
  simp [omega]

omit [NeZero N] in
/-- On the curve the first ratio is no `N`-th root of unity. -/
theorem pow_ne_one (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) : u ^ N ≠ 1 := fun h => by
  rw [h] at hc
  exact pow_ne_zero N hv (by linear_combination hc)

/-- The recursion of `ω` holds for every residue on the curve. -/
theorem omega_rec (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (n : ZMod N) :
    omega N u v 1 n * (1 - u * chi N n) = omega N u v 1 (n - 1) * v := by
  have hu := pow_ne_one hc hv
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    subst hm
    rw [omega_zero, AddChar.map_zero_eq_one, one_mul, mul_one, zero_sub]
    simp only [omega, div_one]
    rw [ZMod.val_neg_one, prod_div_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hp : ∏ j ∈ Icc 1 m, (1 - u * chi (m + 1) (j : ZMod (m + 1))) =
        ∑ k ∈ range (m + 1), u ^ k := by
      rw [← prod_erase_one_sub]
      refine prod_bij (fun j _ => (j : ZMod (m + 1))) ?_ ?_ ?_ (fun j _ => rfl)
      · intro j hj
        rw [mem_Icc] at hj
        refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
        rw [ZMod.natCast_eq_zero_iff] at h
        exact absurd (Nat.le_of_dvd hj.1 h) (by omega)
      · intro j hj k hk h
        rw [mem_Icc] at hj hk
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, show j < m + 1 by omega,
          show k < m + 1 by omega] using congrArg ZMod.val h
      · intro a ha
        refine ⟨a.val, mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e =>
          (mem_erase.1 ha).1 ((ZMod.val_eq_zero a).1 e), ?_⟩, ZMod.natCast_zmod_val a⟩
        have := a.val_lt
        omega
    rw [hp]
    have hgs := mul_neg_geom_sum u (m + 1)
    simp only [Nat.succ_eq_add_one] at hc hu ⊢
    have hne : ∑ k ∈ range (m + 1), u ^ k ≠ 0 := fun h => hu <| by
      rw [h, mul_zero] at hgs; linear_combination hgs
    rw [div_mul_eq_mul_div, eq_div_iff hne, hgs, ← pow_succ]
    linear_combination -hc
  · have hpos : 0 < n.val := Nat.pos_of_ne_zero fun e => hn ((ZMod.val_eq_zero n).1 e)
    have hval : (n - 1).val = n.val - 1 := by
      have h : n - 1 = ((n.val - 1 : ℕ) : ZMod N) := by
        rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := n.val_lt; omega)]
    simp only [omega, hval, div_one]
    obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, prod_Icc_succ_top (Nat.le_add_left 1 k), mul_assoc, ← hk,
      ZMod.natCast_zmod_val, div_mul_cancel₀ _ (one_sub_ne_zero hu n)]

/-- On the curve `ω` does not vanish. -/
theorem omega_ne_zero (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (n : ZMod N) :
    omega N u v 1 n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => by
    simpa using ⟨hv, one_sub_ne_zero (pow_ne_one hc hv) _⟩

/-- The shifted curve of the inverse dilogarithm. -/
theorem curve_shift (hc : u ^ N + v ^ N = 1) : (u * chi N (-1)) ^ N + v ^ N = 1 := by
  rw [mul_pow, chi_pow_card, mul_one, hc]

/-- The reflection relating `ω (u | -n)` to `ω (u⁻¹ ζ⁻¹ | n)`. -/
theorem omega_neg_mul (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (n : ZMod N) :
    omega N u v 1 (-n) * chi N (half N * (n ^ 2 - n)) =
      (omega N (u⁻¹ * chi N (-1)) (-v / u) 1 n)⁻¹ := by
  have hc' : (u⁻¹ * chi N (-1)) ^ N + (-v / u) ^ N = 1 := by
    apply curve_shift
    rw [inv_pow, div_pow, hN.neg_pow]
    field_simp
    linear_combination -hc
  have hv' : -v / u ≠ 0 := div_ne_zero (neg_ne_zero.2 hv) hu
  induction n using zmod_induction with
  | h0 => simp [omega_zero]
  | hs n ih =>
    have a := omega_rec hc hv (-n)
    have b := omega_rec hc' hv' (n + 1)
    rw [show -n - 1 = -(n + 1) by ring] at a
    rw [add_sub_cancel_right, mul_assoc, ← AddChar.map_add_eq_mul,
      show -1 + (n + 1) = n by ring] at b
    have hb : omega N (u⁻¹ * chi N (-1)) (-v / u) 1 (n + 1) ≠ 0 := omega_ne_zero hc' hv' _
    have hb' : omega N (u⁻¹ * chi N (-1)) (-v / u) 1 n ≠ 0 := omega_ne_zero hc' hv' _
    rw [← mul_eq_one_iff_eq_inv₀ hb]
    rw [← mul_eq_one_iff_eq_inv₀ hb'] at ih
    have e : half N * ((n + 1) ^ 2 - (n + 1)) = half N * (n ^ 2 - n) + n := by
      linear_combination n * half_mul_two hN
    rw [e, AddChar.map_add_eq_mul]
    have hx : chi N (-n) * chi N n = 1 := by rw [← AddChar.map_add_eq_mul]; simp
    have hne : 1 - u⁻¹ * chi N n ≠ 0 := by
      have := pow_ne_one hc hv
      exact one_sub_ne_zero (by rwa [inv_pow, ne_eq, inv_eq_one]) n
    refine mul_right_cancel₀ (mul_ne_zero hne hv) ?_
    have key : omega N u v 1 (-(n + 1)) * v * (omega N (u⁻¹ * chi N (-1)) (-v / u) 1 (n + 1) *
        (1 - u⁻¹ * chi N n)) * chi N n =
        omega N u v 1 (-n) * (1 - u * chi N (-n)) *
          (omega N (u⁻¹ * chi N (-1)) (-v / u) 1 n * (-v / u)) * chi N n := by rw [← a, b]
    have hchi : (1 - u * chi N (-n)) * (-v / u) * chi N n = v * (1 - u⁻¹ * chi N n) := by
      field_simp
      linear_combination u * hx
    calc _ = omega N u v 1 (-(n + 1)) * v * (omega N (u⁻¹ * chi N (-1)) (-v / u) 1 (n + 1) *
          (1 - u⁻¹ * chi N n)) * chi N n * chi N (half N * (n ^ 2 - n)) := by ring
      _ = omega N u v 1 (-n) * chi N (half N * (n ^ 2 - n)) *
          omega N (u⁻¹ * chi N (-1)) (-v / u) 1 n *
            ((1 - u * chi N (-n)) * (-v / u) * chi N n) := by
            rw [key]; ring
      _ = _ := by rw [ih, hchi]; ring

end Omega

end SpineCalculus.Dilogarithm

end
