import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The sine kernel `sin (π x / n)`

Lemmas for the modular `S`-matrix of affine `sl₂`: reduction of an integer argument to the range
`0 < a < n` with a sign, orthogonality of the kernel, and invariance of linear relations with
integer coefficients under multiplication of the arguments by a number prime to `2n`.

## Main results

* `ModularInvariant.SlTwo.sn_mul_eq`: reduction of the argument.
* `ModularInvariant.SlTwo.sum_sn_mul_sn`: orthogonality.
* `ModularInvariant.SlTwo.sum_sn_mul_eq_zero_of_coprime`: the Galois action on relations.
-/

open Finset Polynomial Real

namespace ModularInvariant.SlTwo

variable {n : ℕ}

/-- The kernel `sin (π x / n)` at an integer `x`. -/
noncomputable def sn (n : ℕ) (x : ℤ) : ℝ := Real.sin (π * x / n)

/-- The representative of `x` up to sign and multiples of `2n`, between `0` and `n`. -/
def fold (n : ℕ) (x : ℤ) : ℕ :=
  if (x % (2 * n)).toNat ≤ n then (x % (2 * n)).toNat else 2 * n - (x % (2 * n)).toNat

/-- The sign of `sin (π x / n)`, read off from the residue of `x` modulo `2n`. -/
def sgn (n : ℕ) (x : ℤ) : ℤ :=
  if (x % (2 * n)).toNat = 0 ∨ (x % (2 * n)).toNat = n then 0
  else if (x % (2 * n)).toNat < n then 1 else -1

/-- The kernel has period `2n`. -/
theorem sn_add_mul (hn : n ≠ 0) (x t : ℤ) : sn n (x + 2 * n * t) = sn n x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold sn
  rw [show π * ((x + 2 * n * t : ℤ) : ℝ) / n = π * x / n + t * (2 * π) by push_cast; field_simp]
  exact Real.sin_add_int_mul_two_pi _ _

/-- The kernel is odd. -/
theorem sn_neg (n : ℕ) (x : ℤ) : sn n (-x) = -sn n x := by
  simp [sn, neg_div, Real.sin_neg]

/-- The kernel vanishes at multiples of `n`. -/
theorem sn_mul_self (hn : n ≠ 0) (t : ℤ) : sn n (n * t) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold sn
  rw [show π * ((n * t : ℤ) : ℝ) / n = t * π by push_cast; field_simp]
  exact Real.sin_int_mul_pi t

/-- The kernel is positive strictly between `0` and `n`. -/
theorem sn_pos {a : ℕ} (h₀ : 0 < a) (h₁ : a < n) : 0 < sn n a := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h₀.trans h₁
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < a := by exact_mod_cast h₀
    push_cast; positivity
  · rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast h₁) Real.pi_pos

/-- Two arguments with the same kernel value in the open range are equal or reflected. -/
theorem eq_or_eq_of_sn_eq {a b : ℕ} (ha : a < n) (hb : b < n) (h : sn n a = sn n b) :
    a = b ∨ a + b = n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_le_of_lt (zero_le) ha))
  unfold sn at h
  rcases Real.sin_eq_sin_iff.1 h with ⟨k, hk | hk⟩ <;> push_cast at hk <;> field_simp at hk
  · left
    have hk' : (b : ℤ) = 2 * k * n + a := by
      have : (b : ℝ) = 2 * k * n + a := by linarith
      exact_mod_cast this
    have : k = 0 := by
      have h1 : -1 < k := by nlinarith
      have h2 : k < 1 := by nlinarith
      omega
    subst this; omega
  · right
    have hk' : (b : ℤ) = (2 * k + 1) * n - a := by
      have : (b : ℝ) = (2 * k + 1) * n - a := by linarith
      exact_mod_cast this
    have : k = 0 := by
      have h1 : -1 < k := by nlinarith
      have h2 : k < 1 := by nlinarith
      omega
    subst this; omega

/-- The representative lies in the range `0, …, n`. -/
theorem fold_le (hn : n ≠ 0) (x : ℤ) : fold n x ≤ n := by
  have := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * n by omega)
  have := Int.emod_nonneg x (show (2 * n : ℤ) ≠ 0 by omega)
  unfold fold; split_ifs <;> omega

/-- An argument of non-zero sign has its representative strictly between `0` and `n`. -/
theorem fold_pos_of_sgn_ne_zero (hn : n ≠ 0) {x : ℤ} (h : sgn n x ≠ 0) :
    0 < fold n x ∧ fold n x < n := by
  have := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * n by omega)
  have := Int.emod_nonneg x (show (2 * n : ℤ) ≠ 0 by omega)
  unfold sgn at h; unfold fold
  split_ifs at h <;> split_ifs <;> omega

/-- A natural number below `n` represents itself. -/
theorem fold_natCast {a : ℕ} (h₁ : a ≤ n) : fold n a = a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fold, Nat.le_zero.1 h₁]
  have : (a : ℤ) % (2 * n) = a := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [fold, this, Int.toNat_natCast, if_pos h₁]

/-- A natural number strictly between `0` and `n` has sign one. -/
theorem sgn_natCast {a : ℕ} (h₀ : 0 < a) (h₁ : a < n) : sgn n a = 1 := by
  have : (a : ℤ) % (2 * n) = a := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [sgn, this, Int.toNat_natCast]
  split_ifs <;> omega

/-- The kernel at a multiple of `x` through the representative and the sign of `x`. -/
theorem sn_mul_eq (hn : n ≠ 0) (x c : ℤ) :
    sn n (x * c) = sgn n x * sn n ((fold n x : ℕ) * c) := by
  have h0 := Int.emod_nonneg x (show (2 * n : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * n by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, x % (2 * n) = r := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hx : x * c = r * c + 2 * n * (x / (2 * n) * c) := by
    rw [← hr]; linear_combination (-c) * Int.emod_add_mul_ediv x (2 * n)
  rw [hx, sn_add_mul hn]
  unfold sgn fold
  rw [hr, Int.toNat_natCast]
  rcases lt_trichotomy r n with h | h | h
  · rcases Nat.eq_zero_or_pos r with rfl | h'
    · simp [sn]
    · rw [if_neg (by omega), if_pos h, if_pos h.le]; simp
  · subst h; simp [sn_mul_self hn]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show ((2 * n - r : ℕ) : ℤ) * c = -(r * c) + 2 * n * c by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      sn_add_mul hn, sn_neg]
    simp

/-- The kernel through the representative and the sign. -/
theorem sn_eq (hn : n ≠ 0) (x : ℤ) : sn n x = sgn n x * sn n (fold n x : ℕ) := by
  simpa using sn_mul_eq hn x 1

/-- The root of unity `exp (π i / n)`. -/
noncomputable def root (n : ℕ) : ℂ := Complex.exp (π * Complex.I / n)

/-- `exp (π i / n)` is a primitive root of unity of order `2n`. -/
theorem isPrimitiveRoot_root (hn : n ≠ 0) : IsPrimitiveRoot (root n) (2 * n) := by
  have h := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  convert h using 1
  unfold root; congr 1; push_cast; field_simp

/-- The kernel through powers of `exp (π i / n)`. -/
theorem two_I_mul_sn (n : ℕ) (x : ℤ) :
    2 * Complex.I * (sn n x : ℂ) = root n ^ x - root n ^ (-x) := by
  simp only [sn, Complex.ofReal_sin, Complex.sin, root, ← Complex.exp_int_mul]
  push_cast
  rw [show -(↑π * (x : ℂ) / ↑n) * Complex.I = -↑x * (↑π * Complex.I / ↑n) by ring,
    show ↑π * (x : ℂ) / ↑n * Complex.I = ↑x * (↑π * Complex.I / ↑n) by ring]
  linear_combination (Complex.exp (-↑x * (↑π * Complex.I / ↑n)) -
    Complex.exp (↑x * (↑π * Complex.I / ↑n))) * Complex.I_mul_I

/-- The sum of the powers `ζ^(d c)` over a period. -/
theorem sum_root_zpow (hn : n ≠ 0) (d : ℤ) :
    ∑ c ∈ range (2 * n), root n ^ (d * c) = if (2 * n : ℤ) ∣ d then (2 * n : ℂ) else 0 := by
  have h := isPrimitiveRoot_root hn
  have hd : root n ^ d = 1 ↔ (2 * n : ℤ) ∣ d := by
    simpa using h.zpow_eq_one_iff_dvd d
  simp only [zpow_mul, zpow_natCast]
  split_ifs with hdvd
  · simp [hd.2 hdvd]
  · rw [geom_sum_eq (mt hd.1 hdvd)]
    have : (root n ^ d) ^ (2 * n) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow]
    simp [this]

/-- A sum over a period of a symmetric function vanishing at `0` and `n`. -/
theorem sum_range_two_mul {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℝ) (h₀ : f 0 = 0) (hmid : f n = 0)
    (hsym : ∀ c, 0 < c → c < n → f (2 * n - c) = f c) :
    ∑ c ∈ range (2 * n), f c = 2 * ∑ c ∈ Ioo 0 n, f c := by
  have hsplit : range (2 * n) = ({0, n} : Finset ℕ) ∪ (Ioo 0 n ∪ Ioo n (2 * n)) := by
    ext c; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ioo]; omega
  have hhi : ∑ c ∈ Ioo n (2 * n), f c = ∑ c ∈ Ioo 0 n, f c := by
    refine sum_nbij' (fun c => 2 * n - c) (fun c => 2 * n - c) ?_ ?_ ?_ ?_ ?_
    iterate 4 intro c hc; simp only [mem_Ioo] at hc ⊢; omega
    intro c hc
    simp only [mem_Ioo] at hc
    have := hsym (2 * n - c) (by omega) (by omega)
    rwa [show 2 * n - (2 * n - c) = c by omega] at this
  rw [hsplit, sum_union, sum_union, hhi, sum_pair hn.symm, h₀, hmid]
  · ring
  · rw [disjoint_left]; intro c; simp only [mem_Ioo]; omega
  · rw [disjoint_left]; intro c; simp only [mem_union, mem_insert, mem_singleton, mem_Ioo]; omega

/-- Orthogonality of the kernel on `0 < c < n`. -/
theorem sum_sn_mul_sn {a b : ℕ} (ha₀ : 0 < a) (ha : a < n) (hb₀ : 0 < b) (hb : b < n) :
    ∑ c ∈ Ioo 0 n, sn n ((a : ℤ) * c) * sn n ((b : ℤ) * c) = if a = b then (n : ℝ) / 2 else 0 := by
  have hn : n ≠ 0 := by omega
  have key : (-4 : ℂ) * ↑(∑ c ∈ range (2 * n), sn n ((a : ℤ) * c) * sn n ((b : ℤ) * c)) =
      if a = b then (-4 * n : ℂ) else 0 := by
    rw [Complex.ofReal_sum, mul_sum]
    have : ∀ c : ℕ, (-4 : ℂ) * ↑(sn n ((a : ℤ) * c) * sn n ((b : ℤ) * c)) =
        root n ^ (((a : ℤ) + b) * c) - root n ^ (((a : ℤ) - b) * c) -
          root n ^ (((b : ℤ) - a) * c) + root n ^ ((-(a : ℤ) - b) * c) := by
      intro c
      have hne : root n ≠ 0 := Complex.exp_ne_zero _
      calc (-4 : ℂ) * ↑(sn n ((a : ℤ) * c) * sn n ((b : ℤ) * c)) =
          (2 * Complex.I * (sn n ((a : ℤ) * c) : ℂ)) *
            (2 * Complex.I * (sn n ((b : ℤ) * c) : ℂ)) := by
            push_cast
            linear_combination (-4 * (sn n ((a : ℤ) * c) : ℂ) * sn n ((b : ℤ) * c)) *
              Complex.I_mul_I
        _ = _ := by
          rw [two_I_mul_sn, two_I_mul_sn, sub_mul, mul_sub, mul_sub, ← zpow_add₀ hne,
            ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
          ring_nf
    simp only [this, sum_add_distrib, sum_sub_distrib, sum_root_zpow hn]
    have h1 : ¬ (2 * n : ℤ) ∣ (a : ℤ) + b := fun ⟨t, ht⟩ => by
      rcases lt_or_ge t 1 with h | h <;> nlinarith
    have h2 : ¬ (2 * n : ℤ) ∣ -(a : ℤ) - b := fun h => h1 (by simpa [add_comm] using h.neg_right)
    by_cases hab : a = b
    · subst hab; simp [h1, h2]; ring
    · have h3 : ∀ {x y : ℕ}, x < n → y < n → x ≠ y → ¬ (2 * n : ℤ) ∣ (x : ℤ) - y :=
        fun hx hy hxy hdvd => hxy (by
          have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
          omega)
      simp [h1, h2, h3 ha hb hab, h3 hb ha (Ne.symm hab), hab]
  rw [sum_range_two_mul hn] at key
  · have key' : (-4 : ℝ) * (2 * ∑ c ∈ Ioo 0 n, sn n ((a : ℤ) * c) * sn n ((b : ℤ) * c)) =
        if a = b then (-4 * n : ℝ) else 0 := by
      split_ifs with h
      · rw [if_pos h] at key; exact_mod_cast key
      · rw [if_neg h] at key; exact_mod_cast key
    split_ifs at key' ⊢ <;> linarith
  · simp [sn]
  · rw [mul_comm (a : ℤ), sn_mul_self hn]; simp
  · intro c _ hc
    have (x : ℕ) : sn n ((x : ℤ) * ((2 * n - c : ℕ) : ℤ)) = -sn n ((x : ℤ) * c) := by
      rw [Nat.cast_sub (by omega), ← sn_neg,
        show (x : ℤ) * ((2 * n : ℕ) - (c : ℤ)) = -((x : ℤ) * c) + 2 * n * x by push_cast; ring,
        sn_add_mul hn]
    simp only [this, neg_mul_neg]

/-- Orthogonality against an arbitrary integer argument. -/
theorem sum_sn_mul_sn_int {a : ℕ} (ha₀ : 0 < a) (ha : a < n) (x : ℤ) :
    ∑ c ∈ Ioo 0 n, sn n ((a : ℤ) * c) * sn n (x * c) =
      if fold n x = a then (sgn n x : ℝ) * n / 2 else 0 := by
  have hn : n ≠ 0 := by omega
  simp only [sn_mul_eq hn x, mul_left_comm _ (sgn n x : ℝ), ← mul_sum]
  by_cases hs : sgn n x = 0
  · simp [hs]
  · obtain ⟨h₀, h₁⟩ := fold_pos_of_sgn_ne_zero hn hs
    rw [sum_sn_mul_sn ha₀ ha h₀ h₁]
    by_cases h : fold n x = a
    · rw [if_pos h.symm, if_pos h]; ring
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

/-- A linear relation with integer coefficients between kernel values stays true when all
arguments are multiplied by a number prime to `2n`. -/
theorem sum_sn_mul_eq_zero_of_coprime {ι : Type*} (hn : n ≠ 0) {h : ℕ} (hh : h.Coprime (2 * n))
    (s : Finset ι) (f g : ι → ℤ) (hfg : ∑ i ∈ s, (f i : ℝ) * sn n (g i) = 0) :
    ∑ i ∈ s, (f i : ℝ) * sn n (h * g i) = 0 := by
  have hζ := isPrimitiveRoot_root hn
  let e (x : ℤ) : ℕ := (x % (2 * n)).toNat
  have he {z : ℂ} (hz : IsPrimitiveRoot z (2 * n)) (x : ℤ) : z ^ e x = z ^ x := by
    have h0 := Int.emod_nonneg x (show (2 * n : ℤ) ≠ 0 by omega)
    have hz0 : z ≠ 0 := hz.ne_zero (by omega)
    have hxe : x = (e x : ℤ) + ((2 * n : ℕ) : ℤ) * (x / (2 * n)) := by
      simp only [e, Int.toNat_of_nonneg h0]; push_cast; exact (Int.emod_add_mul_ediv _ _).symm
    conv_rhs => rw [hxe, zpow_add₀ hz0, zpow_mul, zpow_natCast, zpow_natCast, hz.pow_eq_one,
      one_zpow, mul_one]
  let P : ℚ[X] := ∑ i ∈ s, (f i : ℚ[X]) * (X ^ e (g i) - X ^ e (-g i))
  have hP {z : ℂ} (hz : IsPrimitiveRoot z (2 * n)) :
      aeval z P = ∑ i ∈ s, (f i : ℂ) * (z ^ g i - z ^ (-g i)) := by
    simp [P, he hz]
  have h0 : aeval (root n) P = 0 := by
    rw [hP hζ]
    calc ∑ i ∈ s, (f i : ℂ) * (root n ^ g i - root n ^ (-g i)) =
        2 * Complex.I * ((∑ i ∈ s, (f i : ℝ) * sn n (g i) : ℝ) : ℂ) := by
          simp only [← two_I_mul_sn, Complex.ofReal_sum, mul_sum]
          exact sum_congr rfl fun i _ => by push_cast; ring
      _ = 0 := by simp [hfg]
  have hζh := hζ.pow_of_coprime h hh
  have h1 : aeval (root n ^ h) P = 0 := by
    obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ _ h0
    rw [← cyclotomic_eq_minpoly_rat hζ (by omega), cyclotomic_eq_minpoly_rat hζh (by omega)] at hQ
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  rw [hP hζh] at h1
  have h2 : 2 * Complex.I * ((∑ i ∈ s, (f i : ℝ) * sn n (h * g i) : ℝ) : ℂ) = 0 := by
    rw [← h1]
    simp only [Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_neg, ← two_I_mul_sn]
    push_cast; ring
  have h3 : ((∑ i ∈ s, (f i : ℝ) * sn n (h * g i) : ℝ) : ℂ) = 0 := by
    simpa [Complex.I_ne_zero] using h2
  exact_mod_cast h3

end ModularInvariant.SlTwo
