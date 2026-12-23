/-
The four products of a crossing and the entries of Kashaev's R-matrix.
-/
import Canon.Kashaev.RMatrix
import Canon.Lemmas.SpineCalculus.Dilogarithm.Basic

/-!
# The four products of a crossing

On the curve `u ^ N + v ^ N = 1` the product `ω (u, v | n)` is `v` to the representative of `n`
times a function of `u` alone which is finite at `u = 1`, and so is the inverse of the shifted
product, with the representative of `-n`. When the residues of two products and of two inverse
products balance to `-1`, the powers of `v` add up to `N - 1` plus a multiple of `N`, so the four
together are `v ^ (N - 1)` times a function of `u` alone, continuous at `1`. Its value at `1` is
the entry of Kashaev's R-matrix up to `N` and a root of unity.

## Main definitions

* `SpineCalculus.Dilogarithm.posFactor`, `negFactor`: the parts of the products free of `v`.
* `SpineCalculus.Dilogarithm.crossingFactor`: that of the four products of a crossing.

## Main results

* `SpineCalculus.Dilogarithm.omega_mul_omega_div_eq`: the exact factorisation.
* `SpineCalculus.Dilogarithm.rEntry_eq_crossingFactor`: the value at `u = 1`.
* `SpineCalculus.Dilogarithm.conj_rEntry_eq_crossingFactor`: that of the conjugate entry.
-/

noncomputable section

open Finset QuantumHyperbolic
open scoped ComplexConjugate

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

/-- The product `ω (u, v | n)` with the power of `v` taken away. -/
def posFactor (u : ℂ) (n : ZMod N) : ℂ :=
  (∏ i ∈ range n.val, (1 - u * chi N ((i + 1 : ℕ) : ZMod N)))⁻¹

/-- The inverse of the shifted product with the power of `v` taken away. -/
def negFactor (u : ℂ) (n : ZMod N) : ℂ :=
  (∏ i ∈ range (-n).val, (1 - u * chi N (-((i + 1 : ℕ) : ZMod N))))⁻¹

/-- The four products of a crossing with the power `v ^ (N - 1)` taken away. -/
def crossingFactor (u : ℂ) (n₁ n₂ n₃ n₄ : ZMod N) : ℂ :=
  (1 - u ^ N) ^ ((n₁.val + n₂.val + ((-n₃).val + (-n₄).val)) / N) *
    (posFactor u n₁ * posFactor u n₂ * (negFactor u n₃ * negFactor u n₄))

/-- The product `ω` is a power of `v` times its factor. -/
theorem omega_eq_pow_mul_posFactor (u v : ℂ) (n : ZMod N) :
    omega N u v 1 n = v ^ n.val * posFactor u n := by
  simp only [omega, div_one]
  rw [prod_div_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, posFactor, div_eq_mul_inv]
  congr 2
  refine prod_bij (fun j _ => j - 1) (fun j hj => ?_) (fun j hj k hk h => ?_)
    (fun i hi => ⟨i + 1, ?_, by simp⟩) (fun j hj => ?_)
  · rw [mem_Icc] at hj; exact mem_range.2 (by omega)
  · rw [mem_Icc] at hj hk; omega
  · rw [mem_range] at hi; exact mem_Icc.2 (by omega)
  · rw [mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]

/-- On the curve the inverse of the shifted product is a power of `v` times its factor. -/
theorem inv_omega_shift_eq_pow_mul_negFactor {u v : ℂ} (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0)
    (n : ZMod N) :
    (omega N (u * chi N (-1)) v 1 n)⁻¹ = v ^ (-n).val * negFactor u n := by
  have hP : ∏ i ∈ range (-n).val, (1 - u * chi N (-((i + 1 : ℕ) : ZMod N))) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => one_sub_ne_zero (pow_ne_one hc hv) _
  rcases eq_or_ne n 0 with rfl | hn
  · simp [omega_zero, negFactor]
  have hk : n.val + (-n).val = N := val_add_val_neg hn
  have hsplit : (∏ i ∈ range n.val, (1 - u * chi N (i : ZMod N))) *
      ∏ i ∈ range (-n).val, (1 - u * chi N (-((i + 1 : ℕ) : ZMod N))) = v ^ N := by
    rw [show v ^ N = 1 - u ^ N by linear_combination hc, ← prod_one_sub]
    have h2 : ∏ i ∈ range (-n).val, (1 - u * chi N (-((i + 1 : ℕ) : ZMod N))) =
        ∏ i ∈ range (-n).val, (1 - u * chi N ((n.val + i : ℕ) : ZMod N)) := by
      rw [← prod_range_reflect]
      refine prod_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      congr 3
      rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
        show (-n).val - 1 - i + 1 + (n.val + i) = N by omega, ZMod.natCast_self]
    rw [h2, ← prod_range_add (fun i : ℕ => 1 - u * chi N (i : ZMod N)), hk]
    exact prod_bij (fun i _ => (i : ZMod N)) (fun _ _ => mem_univ _)
      (fun i hi j hj h => by
        rw [mem_range] at hi hj
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, hi, hj] using congrArg ZMod.val h)
      (fun a _ => ⟨a.val, mem_range.2 a.val_lt, ZMod.natCast_zmod_val a⟩) (fun _ _ => rfl)
  have hw : omega N (u * chi N (-1)) v 1 n *
      ∏ i ∈ range n.val, (1 - u * chi N (i : ZMod N)) = v ^ n.val := by
    have e : ∏ i ∈ range n.val, (1 - u * chi N (-1) * chi N ((i + 1 : ℕ) : ZMod N)) =
        ∏ i ∈ range n.val, (1 - u * chi N (i : ZMod N)) := prod_congr rfl fun i _ => by
      rw [mul_assoc, ← AddChar.map_add_eq_mul]; push_cast; ring_nf
    rw [omega_eq_pow_mul_posFactor, posFactor, ← e, mul_assoc,
      inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ =>
        one_sub_ne_zero (pow_ne_one (curve_shift hc) hv) _), mul_one]
  rw [negFactor, ← div_eq_mul_inv, eq_div_iff hP,
    inv_mul_eq_iff_eq_mul₀ (omega_ne_zero (curve_shift hc) hv n)]
  refine mul_left_cancel₀ (pow_ne_zero n.val hv) ?_
  have hv' : v ^ n.val * v ^ (-n).val = v ^ N := by rw [← pow_add, hk]
  rw [mul_left_comm, hv', ← hsplit]
  linear_combination
    -(∏ i ∈ range (-n).val, (1 - u * chi N (-((i + 1 : ℕ) : ZMod N)))) * hw

/-- Four representatives balancing to `-1` add up to `N - 1` plus a multiple of `N`. -/
theorem val_add_eq_of_balance {n₁ n₂ n₃ n₄ : ZMod N} (h : n₁ + n₂ - n₃ - n₄ = -1) :
    n₁.val + n₂.val + ((-n₃).val + (-n₄).val) =
      N - 1 + N * ((n₁.val + n₂.val + ((-n₃).val + (-n₄).val)) / N) := by
  set T := n₁.val + n₂.val + ((-n₃).val + (-n₄).val)
  have hd : N ∣ T + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [T, ZMod.natCast_zmod_val]
    linear_combination h
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlt := Nat.mod_lt T hN
  have hmod : T % N = N - 1 := by
    by_contra hne
    have : (T % N + 1) % N = 0 := by rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  conv_lhs => rw [← Nat.mod_add_div T N, hmod]

/-- Two products against two shifted products are `v ^ (N - 1)` times the crossing factor. -/
theorem omega_mul_omega_div_eq {u v : ℂ} (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0)
    {n₁ n₂ n₃ n₄ : ZMod N} (h : n₁ + n₂ - n₃ - n₄ = -1) :
    omega N u v 1 n₁ * omega N u v 1 n₂ /
        (omega N (u * chi N (-1)) v 1 n₃ * omega N (u * chi N (-1)) v 1 n₄) =
      v ^ (N - 1) * crossingFactor u n₁ n₂ n₃ n₄ := by
  rw [div_eq_mul_inv, mul_inv, omega_eq_pow_mul_posFactor, omega_eq_pow_mul_posFactor,
    inv_omega_shift_eq_pow_mul_negFactor hc hv, inv_omega_shift_eq_pow_mul_negFactor hc hv,
    crossingFactor, show 1 - u ^ N = v ^ N by linear_combination -hc, ← pow_mul, ← mul_assoc (v ^ (N - 1)),
    ← pow_add, ← val_add_eq_of_balance h]
  ring

omit [NeZero N] in
/-- The natural numbers between `1` and `N - 1` are not zero modulo `N`. -/
theorem natCast_ne_zero_of_lt {k : ℕ} (h1 : 0 < k) (h2 : k < N) : ((k : ℕ) : ZMod N) ≠ 0 :=
  fun h => absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff _ _).1 h)) (not_le.2 h2)

/-- A non-zero residue has a character value different from `1`. -/
theorem one_sub_chi_ne_zero {a : ZMod N} (ha : a ≠ 0) : 1 - (1 : ℂ) * chi N a ≠ 0 := by
  rw [one_mul, sub_ne_zero, ne_comm, ← AddChar.map_zero_eq_one (chi N)]
  exact fun h => ha (ZMod.injective_stdAddChar h)

/-- The crossing factor is continuous at `1`. -/
theorem continuousAt_crossingFactor (n₁ n₂ n₃ n₄ : ZMod N) :
    ContinuousAt (fun u => crossingFactor u n₁ n₂ n₃ n₄) 1 := by
  have hp : ∀ n : ZMod N, ContinuousAt (fun u : ℂ => posFactor u n) 1 := fun n =>
    ContinuousAt.inv₀ (by fun_prop) (prod_ne_zero_iff.2 fun i hi =>
      one_sub_chi_ne_zero (natCast_ne_zero_of_lt (k := i + 1) (Nat.succ_pos i) (by
        have := mem_range.1 hi; have := n.val_lt; omega)))
  have hm : ∀ n : ZMod N, ContinuousAt (fun u : ℂ => negFactor u n) 1 := fun n =>
    ContinuousAt.inv₀ (by fun_prop) (prod_ne_zero_iff.2 fun i hi =>
      one_sub_chi_ne_zero (neg_ne_zero.2 (natCast_ne_zero_of_lt (k := i + 1) (Nat.succ_pos i) (by
        have := mem_range.1 hi; have := (-n).val_lt; omega))))
  exact ContinuousAt.mul (f := fun u : ℂ => (1 - u ^ N) ^ _) (by fun_prop)
    (((hp n₁).mul (hp n₂)).mul ((hm n₃).mul (hm n₄)))

/-- The bracket `[1]` is `1`. -/
theorem geomMean_one : geomMean N 1 = 1 := by
  simp [geomMean, NeZero.ne N]

omit [NeZero N] in
/-- The bracket is continuous. -/
theorem continuous_geomMean : Continuous (geomMean N) := by
  unfold geomMean; fun_prop

/-- The square of `exp (πi / N)` is the character value at `1`. -/
theorem kashaev_s_sq : Kashaev.s N ^ 2 = chi N 1 := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  push_cast at h
  rw [chi, h, Kashaev.s, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The value of the positive factor at `1`. -/
theorem posFactor_one (n : ZMod N) :
    posFactor 1 n = (Kashaev.pochhammer (Kashaev.s N ^ 2) n.val)⁻¹ := by
  simp only [posFactor, Kashaev.pochhammer, kashaev_s_sq, one_mul, ← chi_natCast]

/-- The value of the negative factor at `1`. -/
theorem negFactor_one (n : ZMod N) :
    negFactor 1 n = (Kashaev.pochhammer (Kashaev.s N ^ 2)⁻¹ (-n).val)⁻¹ := by
  simp only [negFactor, Kashaev.pochhammer, kashaev_s_sq, one_mul, inv_pow, ← chi_natCast,
    AddChar.map_neg_eq_inv]

/-- The crossing factor at `1` keeps the terms of least degree only. -/
theorem crossingFactor_one {n₁ n₂ n₃ n₄ : ZMod N} :
    crossingFactor 1 n₁ n₂ n₃ n₄ =
      if n₁.val + n₂.val + ((-n₃).val + (-n₄).val) < N then
        posFactor 1 n₁ * posFactor 1 n₂ * (negFactor 1 n₃ * negFactor 1 n₄)
      else 0 := by
  rw [crossingFactor, one_pow, sub_self]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h, pow_zero, one_mul]
  · rw [zero_pow, zero_mul]
    have := Nat.div_pos (not_lt.1 h) (Nat.pos_of_ne_zero (NeZero.ne N))
    omega

/-- The residue of Kashaev's formula is the representative of the residue class. -/
theorem res_eq_val (x : ℤ) : Kashaev.res N x = ((x : ℤ) : ZMod N).val := by
  rw [Kashaev.res, ← ZMod.val_intCast, Int.toNat_natCast]

/-- An entry of Kashaev's R-matrix is `N` times a root of unity times the crossing factor at
`1`. -/
theorem rEntry_eq_crossingFactor (a b c d : ℤ) :
    Kashaev.rEntry N a b c d =
      N * chi N ((1 + c - b + (a - d) * (c - b) : ℤ) : ZMod N) *
        crossingFactor 1 ((b - a - 1 : ℤ) : ZMod N) ((c - d : ℤ) : ZMod N)
          ((c - a : ℤ) : ZMod N) ((b - d : ℤ) : ZMod N) := by
  have e3 : -((c - a : ℤ) : ZMod N) = ((a - c : ℤ) : ZMod N) := by push_cast; ring
  have e4 : -((b - d : ℤ) : ZMod N) = ((d - b : ℤ) : ZMod N) := by push_cast; ring
  have hz : chi N ((1 + c - b + (a - d) * (c - b) : ℤ) : ZMod N) =
      (Kashaev.s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) := by
    rw [kashaev_s_sq, ← AddChar.map_zsmul_eq_zpow, zsmul_one]
  have hbal : ((b - a - 1 : ℤ) : ZMod N) + ((c - d : ℤ) : ZMod N) - ((c - a : ℤ) : ZMod N) -
      ((b - d : ℤ) : ZMod N) = -1 := by push_cast; ring
  have hT := val_add_eq_of_balance hbal
  rw [crossingFactor_one, posFactor_one, posFactor_one, negFactor_one, negFactor_one, e3, e4,
    ← res_eq_val, ← res_eq_val, ← res_eq_val, ← res_eq_val, hz]
  rw [e3, e4, ← res_eq_val, ← res_eq_val, ← res_eq_val, ← res_eq_val] at hT
  have hlt : ∀ x, Kashaev.res N x < N := fun x => res_eq_val (N := N) x ▸ ZMod.val_lt _
  have h1 := hlt (b - a - 1); have h2 := hlt (c - d); have h3 := hlt (a - c)
  have h4 := hlt (d - b)
  rw [Kashaev.rEntry]
  set A := Kashaev.res N (b - a - 1) + Kashaev.res N (c - d)
  set B := Kashaev.res N (a - c) + Kashaev.res N (d - b)
  by_cases h : A + B < N
  · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
    field_simp
  · rw [if_neg h, mul_zero, if_neg fun h' => ?_]
    obtain ⟨q, hq⟩ : ∃ q, A + B = N - 1 + N * q := ⟨_, hT⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · omega
    · have := Nat.le_mul_of_pos_right N hq0; omega

/-- Conjugation inverts the character. -/
theorem conj_chi (a : ZMod N) : conj (chi N a) = chi N (-a) := by
  rw [AddChar.map_neg_eq_inv, chi, ZMod.stdAddChar_apply, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj]

/-- Conjugation exchanges the two kinds of products of a crossing. -/
theorem conj_crossingFactor_one (n₁ n₂ n₃ n₄ : ZMod N) :
    conj (crossingFactor 1 n₁ n₂ n₃ n₄) = crossingFactor 1 (-n₃) (-n₄) (-n₁) (-n₂) := by
  simp only [crossingFactor, map_mul, map_pow, map_sub, map_one, posFactor, negFactor, map_inv₀,
    map_prod, conj_chi, neg_neg]
  rw [show (-n₃).val + (-n₄).val + (n₁.val + n₂.val) =
    n₁.val + n₂.val + ((-n₃).val + (-n₄).val) by ring]
  ring

/-- The conjugate of an entry at the reversed indices, which is an entry of the inverse matrix. -/
theorem conj_rEntry_eq_crossingFactor (a b c d : ℤ) :
    conj (Kashaev.rEntry N (-b) (-a) (-d) (-c)) =
      N * chi N ((-(1 + a - d + (c - b) * (a - d)) : ℤ) : ZMod N) *
        crossingFactor 1 ((d - b : ℤ) : ZMod N) ((a - c : ℤ) : ZMod N)
          ((a - b + 1 : ℤ) : ZMod N) ((d - c : ℤ) : ZMod N) := by
  rw [rEntry_eq_crossingFactor, map_mul, map_mul, map_natCast, conj_chi, conj_crossingFactor_one]
  push_cast
  ring_nf

end SpineCalculus.Dilogarithm

end
