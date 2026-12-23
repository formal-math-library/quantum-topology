/-
Numerical data of a ribbon fusion category with natural dimensions.
-/
import Canon.Lemmas.ModularData.BurnsideStep
import Canon.Lemmas.ModularData.DoubleCentralizer
import Canon.Lemmas.ModularData.Nondegenerate

/-!
# Ribbon data with natural dimensions

`ModularData.IsRibbonData` bundles the numerical data of a ribbon fusion category whose simple
objects have natural dimensions: the fusion rule, the dimensions, the twists and the
`S`-matrix, over the complex numbers.  This file derives the first consequences:

* the unit laws of the fusion rule, the symmetry of `S` and its column of the unit;
* the rows of `S`, divided by the dimension, are multiplicative for the fusion rule and
  conjugated by the duality;
* `ModularData.IsRibbonData.S_eq_zero_or_norm_eq_of_coprime`: if the dimensions of `x` and `y`
  are coprime, `S x y` is zero or of absolute value `n x * n y`;
* `ModularData.Cent`: the labels that centralize a set of labels; they are closed under the
  fusion rule, and the sum of `n u * S z u` over a set `P` closed under the fusion rule is
  `n z * ∑ u ∈ P, n u ^ 2` or `0` according as `z` centralizes `P` or not;
* `ModularData.IsRibbonData.twist_eq_mul_of_S_eq`: the twist is multiplicative on the product
  of two labels that centralize each other;
* for data with trivial Müger centre: the value of `S * S`, the double centralizer theorem and
  Lagrange's theorem for sets closed under the fusion rule.
-/

namespace ModularData

open Finset
open scoped ComplexConjugate

/-- Numerical data of a ribbon fusion category with natural dimensions, over the complex
numbers: the fusion rule `N`, duality `dual` and unit `one` of the classes of simple objects,
their dimensions `n`, twists `θ` and the `S`-matrix `S`. -/
structure IsRibbonData {I : Type*} [Fintype I] (N : I → I → I → ℕ) (dual : I → I) (one : I)
    (n : I → ℕ) (θ : I → ℂ) (S : Matrix I I ℂ) : Prop where
  /-- The duality is an involution. -/
  hdual : Function.Involutive dual
  /-- The unit occurs once in the product of a label with its dual. -/
  hN1 : ∀ y, N y (dual y) one = 1
  /-- Frobenius reciprocity. -/
  hfrob : ∀ x y z, N x y z = N z (dual y) x
  /-- The fusion rule is commutative. -/
  hcomm : ∀ x y z, N x y z = N y x z
  /-- The fusion rule is associative. -/
  hassoc : ∀ x y z u, ∑ w, N x y w * N w z u = ∑ w, N y z w * N x w u
  /-- The dimension function is multiplicative. -/
  hn : ∀ x y, n x * n y = ∑ z, N x y z * n z
  /-- The unit has dimension one. -/
  hn1 : n one = 1
  /-- Dual labels have the same dimension. -/
  hndual : ∀ x, n (dual x) = n x
  /-- The dimensions are positive. -/
  hnpos : ∀ x, 0 < n x
  /-- The twists have absolute value one. -/
  hθ : ∀ x, ‖θ x‖ = 1
  /-- The unit has twist one. -/
  hθ1 : θ one = 1
  /-- Dual labels have the same twist. -/
  hθdual : ∀ x, θ (dual x) = θ x
  /-- The balancing equation. -/
  hbal : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : ℂ) * (θ z * n z)
  /-- The rows of the `S`-matrix are multiplicative, up to the dimension. -/
  hS : ∀ x y z, S x y * S x z = n x * ∑ w, (N y z w : ℂ) * S x w

/-- The labels that centralize every member of a set `P` of labels: `z` centralizes `u` when
`S z u = n z * n u`. -/
def Cent {I : Type*} (n : I → ℕ) (S : Matrix I I ℂ) (P : I → Prop) (z : I) : Prop :=
  ∀ u, P u → S z u = n z * n u

namespace IsRibbonData

variable {I : Type*} [Fintype I] {N : I → I → I → ℕ} {dual : I → I} {one : I} {n : I → ℕ}
  {θ : I → ℂ} {S : Matrix I I ℂ}

/-! ### The fusion rule -/

theorem natCast_ne_zero (h : IsRibbonData N dual one n θ S) (x : I) : (n x : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (h.hnpos x).ne'

theorem twist_ne_zero (h : IsRibbonData N dual one n θ S) (x : I) : θ x ≠ 0 := fun h0 => by
  have := h.hθ x
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- The unit label is its own dual. -/
theorem dual_one (h : IsRibbonData N dual one n θ S) : dual one = one := by
  classical
  by_contra hne
  have h1 : N one (dual one) one = 1 := h.hN1 one
  have h2 : N one (dual one) (dual one) = 1 :=
    (h.hfrob (dual one) one one).symm.trans ((h.hcomm one (dual one) one).symm.trans h1)
  have h3 := h.hn one (dual one)
  rw [h.hn1, one_mul] at h3
  have hle : ∑ z ∈ ({one, dual one} : Finset I), N one (dual one) z * n z ≤
      ∑ z, N one (dual one) z * n z := sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair (Ne.symm hne), h1, h2, h.hn1, ← h3] at hle
  omega

/-- The unit label is a left unit of the fusion rule. -/
theorem N_one_left (h : IsRibbonData N dual one n θ S) [DecidableEq I] (x z : I) :
    N one x z = if x = z then 1 else 0 := by
  have hxx : N one x x = 1 := by
    have := h.hfrob x (dual x) one
    rw [h.hN1, h.hdual x] at this
    exact this.symm
  split_ifs with hxz
  · rw [← hxz, hxx]
  · have h3 := h.hn one x
    rw [h.hn1, one_mul, ← add_sum_erase univ _ (mem_univ x), hxx, one_mul] at h3
    have h4 : ∑ z ∈ univ.erase x, N one x z * n z = 0 := by omega
    have h5 := (sum_eq_zero_iff.mp h4) z (mem_erase.mpr ⟨Ne.symm hxz, mem_univ z⟩)
    rcases Nat.mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · exact absurd h6 (h.hnpos z).ne'

/-- The unit label is a right unit of the fusion rule. -/
theorem N_one_right (h : IsRibbonData N dual one n θ S) [DecidableEq I] (x z : I) :
    N x one z = if x = z then 1 else 0 := by
  rw [h.hcomm, h.N_one_left]

/-- The unit label occurs in the product of `y` and `z` once if `z` is the dual of `y`, and
not at all otherwise. -/
theorem N_unit (h : IsRibbonData N dual one n θ S) [DecidableEq I] (y z : I) :
    N y z one = if z = dual y then 1 else 0 := by
  rw [h.hfrob y z one, h.N_one_left]
  refine if_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ rfl rfl
  · rw [← h1, h.hdual]
  · rw [h1, h.hdual]

/-- The dimension function is multiplicative, over the real numbers. -/
theorem natCast_mul_real (h : IsRibbonData N dual one n θ S) (x y : I) :
    (n x : ℝ) * n y = ∑ z, (N x y z : ℝ) * n z := by
  exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (h.hn x y)

/-- The dimension function is multiplicative, over the complex numbers. -/
theorem natCast_mul_complex (h : IsRibbonData N dual one n θ S) (x y : I) :
    (n x : ℂ) * n y = ∑ z, (N x y z : ℂ) * n z := by
  exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) (h.hn x y)

/-! ### The `S`-matrix -/

/-- The `S`-matrix is symmetric. -/
theorem S_symm (h : IsRibbonData N dual one n θ S) (x y : I) : S x y = S y x := by
  have h1 := h.hbal x y
  have h2 := h.hbal y x
  have h3 : ∑ z, (N x y z : ℂ) * (θ z * n z) = ∑ z, (N y x z : ℂ) * (θ z * n z) :=
    sum_congr rfl fun z _ => by rw [h.hcomm x y z]
  rw [h3, ← h2] at h1
  exact mul_left_cancel₀ (mul_ne_zero (h.twist_ne_zero x) (h.twist_ne_zero y))
    (by linear_combination h1)

/-- The column of the unit label is the dimension function. -/
theorem S_one (h : IsRibbonData N dual one n θ S) (x : I) : S x one = n x := by
  classical
  have h1 := h.hbal x one
  rw [h.hθ1, mul_one, sum_eq_single x (fun z _ hz => by
    rw [h.N_one_right, if_neg (Ne.symm hz), Nat.cast_zero, zero_mul])
    (fun hx => absurd (mem_univ x) hx), h.N_one_right, if_pos rfl, Nat.cast_one, one_mul] at h1
  exact mul_left_cancel₀ (h.twist_ne_zero x) h1

/-- The rows of `S`, divided by the dimension, are multiplicative for the fusion rule. -/
theorem row_mul (h : IsRibbonData N dual one n θ S) (x y z : I) :
    S x y / n x * (S x z / n x) = ∑ w, (N y z w : ℂ) * (S x w / n x) :=
  div_mul_div_eq_sum (d := fun x => (n x : ℂ)) h.hS h.natCast_ne_zero x y z

/-- The rows of `S`, divided by the dimension, take the value `1` at the unit label. -/
theorem row_one (h : IsRibbonData N dual one n θ S) (x : I) : S x one / n x = 1 := by
  rw [h.S_one, div_self (h.natCast_ne_zero x)]

/-- The rows of `S`, divided by the dimension, are not zero. -/
theorem row_ne_zero (h : IsRibbonData N dual one n θ S) (x : I) :
    (fun y => S x y / n x) ≠ 0 := fun h0 => by
  have h1 := congrFun h0 one
  rw [h.row_one] at h1
  exact one_ne_zero h1

/-- The entries of the `S`-matrix at dual labels are conjugate. -/
theorem S_dual_right (h : IsRibbonData N dual one n θ S) (x y : I) :
    S x (dual y) = conj (S x y) := by
  have h1 := conj_apply_eq_apply_dual h.hdual h.hfrob h.hcomm (h.row_mul x) (h.row_ne_zero x) y
  rw [map_div₀, Complex.conj_natCast] at h1
  have hx := h.natCast_ne_zero x
  field_simp at h1
  exact h1.symm

/-- The `S`-matrix is invariant under the duality. -/
theorem S_dual_dual (h : IsRibbonData N dual one n θ S) (x y : I) :
    S (dual x) (dual y) = S x y := by
  rw [h.S_dual_right, h.S_symm (dual x) y, h.S_dual_right, Complex.conj_conj, h.S_symm]

/-! ### Centralizers -/

/-- The labels that centralize a given set of labels are closed under the fusion rule. -/
theorem isFusionClosed_cent (h : IsRibbonData N dual one n θ S) (P : I → Prop) :
    IsFusionClosed N dual one (Cent n S P) := by
  have key : ∀ u, IsFusionClosed N dual one fun z => S u z / n u = ((n z : ℝ) : ℂ) := fun u =>
    isFusionClosed_eq (δ := fun x => (n x : ℝ)) h.hdual h.hfrob h.hcomm h.natCast_mul_real
      (fun x => Nat.cast_pos.mpr (h.hnpos x)) (by simp [h.hn1]) (fun x => by simp [h.hndual])
      (h.row_mul u) (h.row_one u)
  have hiff : ∀ u z, S z u = n z * n u ↔ S u z / n u = ((n z : ℝ) : ℂ) := fun u z => by
    have hu := h.natCast_ne_zero u
    rw [h.S_symm z u, div_eq_iff hu, Complex.ofReal_natCast]
  refine ⟨fun u _ => (hiff u one).mpr (key u).one_mem,
    fun z hz u hu => (hiff u _).mpr ((key u).dual_mem z ((hiff u z).mp (hz u hu))),
    fun x y z hx hy hz u hu => (hiff u z).mpr
      ((key u).mul_mem x y z ((hiff u x).mp (hx u hu)) ((hiff u y).mp (hy u hu)) hz)⟩

/-- **Müger's Lemma 2.13**, numerical form: for a set `P` of labels closed under the fusion
rule, the sum of `n u * S z u` over `P` is `n z` times the dimension of `P` if `z` centralizes
`P`, and zero otherwise. -/
theorem sum_natCast_mul_S (h : IsRibbonData N dual one n θ S) {P : I → Prop} [DecidablePred P]
    (hP : IsFusionClosed N dual one P) (z : I) [Decidable (Cent n S P z)] :
    ∑ u with P u, (n u : ℂ) * S z u =
      if Cent n S P z then (n z : ℂ) * ∑ u with P u, (n u : ℂ) ^ 2 else 0 := by
  split_ifs with hz
  · rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hz u (mem_filter.mp hu).2]
    ring
  · have h1 := sum_filter_mul_dual_eq_zero_of_ne (k := ℂ) h.hdual h.hfrob h.hcomm hP
      (χ₁ := fun y => S z y / n z) (χ₂ := fun y => (n y : ℂ)) (h.row_mul z)
      h.natCast_mul_complex (fun hall => hz fun u hu => by
        have := hall u hu
        rw [div_eq_iff (h.natCast_ne_zero z)] at this
        rw [this]
        ring)
    have h2 : ∑ u with P u, (n u : ℂ) * S z u =
        (n z : ℂ) * ∑ u with P u, S z u / n z * (n (dual u) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [h.hndual]
      have hz := h.natCast_ne_zero z
      field_simp
    rw [h2, h1, mul_zero]

/-! ### The twist of a product -/

/-- If `x` centralizes `y`, the twist of every label that occurs in their product is the
product of their twists. -/
theorem twist_eq_mul_of_S_eq (h : IsRibbonData N dual one n θ S) {x y z : I}
    (hxy : S x y = n x * n y) (hz : N x y z ≠ 0) : θ z = θ x * θ y := by
  have hu1 : ‖θ x * θ y‖ = 1 := by rw [norm_mul, h.hθ, h.hθ, one_mul]
  have hu0 : θ x * θ y ≠ 0 := mul_ne_zero (h.twist_ne_zero x) (h.twist_ne_zero y)
  have hw1 : ∀ w, ‖θ w / (θ x * θ y)‖ = 1 := fun w => by rw [norm_div, hu1, h.hθ, div_one]
  have h3 : (((n x * n y : ℕ) : ℝ) : ℂ) =
      ∑ w, (((N x y w * n w : ℕ) : ℝ) : ℂ) * (θ w / (θ x * θ y)) := by
    have h4 : (((n x * n y : ℕ) : ℝ) : ℂ) = θ x * θ y * S x y / (θ x * θ y) := by
      rw [hxy, mul_div_cancel_left₀ _ hu0]
      push_cast
      rfl
    rw [h4, h.hbal x y, sum_div]
    refine sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have h5 := congrArg Complex.re h3
  rw [Complex.re_sum, Complex.ofReal_re] at h5
  simp only [Complex.re_ofReal_mul] at h5
  have hterm : ∀ w ∈ univ, ((N x y w * n w : ℕ) : ℝ) * (θ w / (θ x * θ y)).re ≤
      ((N x y w * n w : ℕ) : ℝ) := fun w _ =>
    mul_le_of_le_one_right (Nat.cast_nonneg _) ((Complex.re_le_norm _).trans (hw1 w).le)
  have hsum : ∑ w, ((N x y w * n w : ℕ) : ℝ) * (θ w / (θ x * θ y)).re =
      ∑ w, ((N x y w * n w : ℕ) : ℝ) := by
    rw [← h5, h.hn x y, Nat.cast_sum]
  have h6 := (sum_eq_sum_iff_of_le hterm).mp hsum z (mem_univ z)
  have h7 : (θ z / (θ x * θ y)).re = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hz (h.hnpos z).ne'))
      (h6.trans (mul_one _).symm)
  have h8 : (θ z / (θ x * θ y)).im = 0 := by
    have h9 := Complex.sq_norm_sub_sq_re (θ z / (θ x * θ y))
    rw [hw1, h7] at h9
    have : (θ z / (θ x * θ y)).im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have h10 : θ z / (θ x * θ y) = 1 := Complex.ext (by simpa using h7) (by simpa using h8)
  exact (div_eq_one_iff_eq hu0).mp h10

/-! ### Coprime dimensions -/

/-- **Burnside's lemma for the `S`-matrix.** If the dimensions of `x` and `y` are coprime,
then `S x y` is zero or has absolute value `n x * n y`. -/
theorem S_eq_zero_or_norm_eq_of_coprime (h : IsRibbonData N dual one n θ S) (x y : I)
    (hcop : Nat.Coprime (n x) (n y)) : S x y = 0 ∨ ‖S x y‖ = (n x : ℝ) * n y := by
  have hx0 := h.natCast_ne_zero x
  have hy0 := h.natCast_ne_zero y
  have hxR : (0 : ℝ) < n x := Nat.cast_pos.mpr (h.hnpos x)
  have hyR : (0 : ℝ) < n y := Nat.cast_pos.mpr (h.hnpos y)
  have hint1 : IsIntegral ℤ (S x y / n x) :=
    isIntegral_of_mul_eq_sum (χ := fun y => S x y / n x) (h.row_mul x) (h.row_ne_zero x) y
  have hint2 : IsIntegral ℤ (S x y / n y) := by
    rw [h.S_symm x y]
    exact isIntegral_of_mul_eq_sum (χ := fun x => S y x / n y) (h.row_mul y) (h.row_ne_zero y) x
  obtain ⟨u, v, huv⟩ : IsCoprime (n x : ℤ) (n y : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hα : IsIntegral ℤ (S x y / n x / n y) := by
    have huv' : (u : ℂ) * n x + v * n y = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) huv
    have e : S x y / n x / n y = (u : ℂ) * (S x y / n y) + (v : ℂ) * (S x y / n x) := by
      field_simp
      linear_combination (-S x y) * huv'
    rw [e]
    exact ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := u)).mul hint2).add
      ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := v)).mul hint1)
  by_cases h0 : S x y = 0
  · exact Or.inl h0
  right
  have hα0 : S x y / n x / n y ≠ 0 := div_ne_zero (div_ne_zero h0 hx0) hy0
  have hnorm : ‖S x y / n x / n y‖ = 1 := by
    refine norm_eq_one_of_isIntegral_of_forall_aeval hα hα0 fun r hr => ?_
    let P : MvPolynomial I ℚ := MvPolynomial.C (1 / (n y : ℚ)) * MvPolynomial.X y
    have hP : ∀ ψ : I → ℂ, MvPolynomial.aeval ψ P = ψ y / n y := fun ψ => by
      simp [P, div_eq_inv_mul]
    rw [← hP fun y => S x y / n x] at hr
    obtain ⟨χ', hχ', -, rfl⟩ :=
      exists_mul_eq_sum_of_aeval_minpoly (h.row_mul x) (h.row_ne_zero x) P hr
    rw [hP χ', norm_div, Complex.norm_natCast, div_le_one hyR]
    exact norm_le_of_mul_eq_sum (δ := fun x => (n x : ℝ)) h.natCast_mul_real
      (fun x => Nat.cast_pos.mpr (h.hnpos x)) hχ' y
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_div,
    div_eq_one_iff_eq (mul_pos hxR hyR).ne'] at hnorm
  exact hnorm

/-! ### Data with trivial Müger centre -/

section Nondegenerate

variable (h : IsRibbonData N dual one n θ S)
  (hnd : ∀ x, (∀ y, S x y = n x * n y) → x = one)

include h in
/-- The sum of the squares of the dimensions is not zero. -/
theorem sum_sq_ne_zero : (∑ x, (n x : ℂ) ^ 2) ≠ 0 := by
  have h1 : (∑ x, (n x : ℂ) ^ 2) = ((∑ x, n x ^ 2 : ℕ) : ℂ) := by push_cast; rfl
  rw [h1, Nat.cast_ne_zero]
  have h2 : n one ^ 2 ≤ ∑ x, n x ^ 2 :=
    single_le_sum (f := fun x => n x ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ one)
  rw [h.hn1] at h2
  omega

include h hnd in
/-- The square of the `S`-matrix of data with trivial Müger centre. -/
theorem S_mul_S [DecidableEq I] (y z : I) :
    (S * S) y z = if z = dual y then ∑ x, (n x : ℂ) ^ 2 else 0 := by
  classical
  refine S_mul_S_apply_of_sum_dim_mul_S (d := fun x => (n x : ℂ)) h.N_unit h.hS h.S_symm
    (fun w => ?_) y z
  have hT : IsFusionClosed N dual one fun _ : I => True := ⟨trivial, fun _ _ => trivial,
    fun _ _ _ _ _ _ => trivial⟩
  have h1 := h.sum_natCast_mul_S hT w
  simp only [filter_true] at h1
  have h2 : ∑ x, (n x : ℂ) * S x w = ∑ u, (n u : ℂ) * S w u :=
    sum_congr rfl fun x _ => by rw [h.S_symm]
  rw [h2, h1]
  by_cases hw : w = one
  · have hc : Cent n S (fun _ => True) w := fun u _ => by
      rw [hw, h.S_symm, h.S_one, h.hn1, Nat.cast_one, one_mul]
    rw [if_pos hw, if_pos hc, hw, h.hn1, Nat.cast_one, one_mul]
  · rw [if_neg hw, if_neg fun hc => hw (hnd w fun y => hc y trivial)]

include h hnd in
/-- The `S`-matrix of data with trivial Müger centre is invertible. -/
theorem isUnit_det_S [DecidableEq I] : IsUnit S.det :=
  isUnit_det_of_S_mul_S_apply h.sum_sq_ne_zero h.hdual (h.S_mul_S hnd)

include h hnd in
/-- **Double centralizer theorem, dimension part.** For a set `P` of labels closed under the
fusion rule, the product of the dimensions of `P` and of its centralizer is the dimension of
the whole. -/
theorem sum_sq_mul_sum_sq_cent {P : I → Prop} [DecidablePred P] [DecidablePred (Cent n S P)]
    (hP : IsFusionClosed N dual one P) :
    (∑ u with P u, n u ^ 2) * (∑ u with Cent n S P u, n u ^ 2) = ∑ x, n x ^ 2 := by
  classical
  have key := sum_dim_sq_mul_sum_dim_sq (one := one) (d := fun x => (n x : ℂ))
    (K := univ.filter P) (K' := univ.filter (Cent n S P))
    (K'' := univ.filter (Cent n S (Cent n S P))) h.hdual (h.S_mul_S hnd)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, hP.dual_mem x (mem_filter.mp hx).2⟩)
    (fun z => by
      rw [h.sum_natCast_mul_S hP z]
      exact if_congr (by simp) rfl rfl)
    (fun x => by
      rw [h.sum_natCast_mul_S (h.isFusionClosed_cent P) x]
      exact if_congr (by simp) rfl rfl)
    h.dual_one (by simp [h.hn1]) h.sum_sq_ne_zero (mem_filter.mpr ⟨mem_univ _, hP.one_mem⟩)
  exact_mod_cast key

include h hnd in
/-- **Double centralizer theorem.** A set of labels closed under the fusion rule is the
centralizer of its centralizer. -/
theorem cent_cent {P : I → Prop} (hP : IsFusionClosed N dual one P) (x : I) :
    Cent n S (Cent n S P) x ↔ P x := by
  classical
  have key := double_centralizer_eq (one := one) (d := fun x => (n x : ℂ))
    (K := univ.filter P) (K' := univ.filter (Cent n S P))
    (K'' := univ.filter (Cent n S (Cent n S P))) h.hdual (h.S_mul_S hnd) h.natCast_ne_zero
    (fun x hx => mem_filter.mpr ⟨mem_univ _, hP.dual_mem x (mem_filter.mp hx).2⟩)
    (fun z => by
      rw [h.sum_natCast_mul_S hP z]
      exact if_congr (by simp) rfl rfl)
    (fun x => by
      rw [h.sum_natCast_mul_S (h.isFusionClosed_cent P) x]
      exact if_congr (by simp) rfl rfl)
    h.dual_one h.sum_sq_ne_zero (mem_filter.mpr ⟨mem_univ _, hP.one_mem⟩)
  have := congrArg (fun K : Finset I => x ∈ K) key
  simpa using this

include h hnd in
/-- **Lagrange's theorem.** The dimension of a set of labels closed under the fusion rule
divides the dimension of the whole. -/
theorem sum_sq_dvd_sum_sq {P : I → Prop} [DecidablePred P]
    (hP : IsFusionClosed N dual one P) : (∑ u with P u, n u ^ 2) ∣ ∑ x, n x ^ 2 := by
  classical
  exact Dvd.intro _ (h.sum_sq_mul_sum_sq_cent hnd hP)

include h hnd in
/-- The square of the dimension of a label divides the dimension of the whole. -/
theorem sq_dvd_sum_sq (x : I) : n x ^ 2 ∣ ∑ y, n y ^ 2 := by
  classical
  have h1 := isIntegral_sum_dim_sq_div_sq (d := fun x => (n x : ℂ)) (h.isUnit_det_S hnd)
    h.hdual h.hN1 h.hfrob h.hcomm h.hS h.S_symm h.S_one h.S_dual_dual h.natCast_ne_zero
    (fun x => by rw [h.hndual]) (by simp [h.hn1]) x
  refine dvd_of_natCast_mul_eq_natCast (pow_pos (h.hnpos x) 2) h1 ?_
  have hx := h.natCast_ne_zero x
  push_cast
  field_simp

end Nondegenerate

end IsRibbonData

end ModularData
