/-
Simple highest-weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` and
their tensor products with the one-dimensional modules `C^H_{kr}`.
-/
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Simple highest-weight modules and their shifts by `C^H_{kr}`

Let `r ≥ 2`. The weight module `ofHighestWeight r μ n` of the restricted unrolled quantum group of
`sl(2)` at `q = e^{iπ/r}` has the basis `e_0, …, e_{n-1}` with `F e_j = e_{j+1}` and
`E e_j = eCoeff r μ j • e_{j-1}`.

## Main results

* `highestWeightAction_invariant_eq_bot_or_eq_top`, `ofHighestWeight_invariant_eq_bot_or_eq_top`:
  if `eCoeff r μ m ≠ 0` for `1 ≤ m < n`, a subspace stable under `E` and `F` is zero or everything,
  so the module is simple.
* `standardSimpleShift_invariant_eq_bot_or_eq_top`: the module of highest weight `i + k r` and
  dimension `i + 1`, `0 ≤ i < r`, is simple for every integer `k`; in the language of morphisms,
  `standardSimpleShift_hom_eq_zero_or_injective` and
  `hom_standardSimpleShift_eq_zero_or_surjective`.
* `nonempty_iso_tensorObj_of_linearEquiv`: a criterion for a weight module to be the tensor product
  of a weight module with a one-dimensional one.
* `nonempty_iso_ofHighestWeight_add_tensorObj_oneDim`, `nonempty_iso_standardSimpleShift_tensorObj`:
  the module of highest weight `μ + k r` is the tensor product of the module of highest weight `μ`
  with `C^H_{kr}`; in particular `standardSimpleShift r i k ≅ S_i ⊗ C^H_{kr}`.
-/

universe u

open Complex TensorProduct

namespace QuantumSl2

/-! ### The bracket and the powers of `q` under a shift by `k r` -/

/-- For `r ≠ 0` the bracket `{x} = q^x - q^{-x}` vanishes exactly when `x` is an integer multiple
of `r`. -/
theorem qBracket_eq_zero_iff_exists_int {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    qBracket r x = 0 ↔ ∃ k : ℤ, x = k * r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  unfold qBracket qPow
  rw [sub_eq_zero, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    field_simp at h
    linear_combination h / 2
  · rintro rfl
    field_simp
    ring

/-- The bracket of an integer that `r` does not divide is not zero. -/
theorem qBracket_intCast_ne_zero {r : ℕ} (hr : r ≠ 0) {m : ℤ} (hm : ¬ (r : ℤ) ∣ m) :
    qBracket r (m : ℂ) ≠ 0 := by
  rw [Ne, qBracket_eq_zero_iff_exists_int hr]
  rintro ⟨k, hk⟩
  exact hm ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩

/-- `q^{x + k r} = (-1)^k q^x`. -/
theorem qPow_add_int_mul (r : ℕ) (hr : r ≠ 0) (x : ℂ) (k : ℤ) :
    qPow r (x + k * r) = (-1) ^ k * qPow r x := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  unfold qPow
  rw [show (Real.pi : ℂ) * I * (x + k * r) / r = Real.pi * I * x / r + k * (Real.pi * I) by
    field_simp, exp_add, exp_int_mul, exp_pi_mul_I, mul_comm]

/-- The bracket changes by the sign `(-1)^k` under a shift by `k r`. -/
theorem qBracket_add_int_mul (r : ℕ) (hr : r ≠ 0) (x : ℂ) (k : ℤ) :
    qBracket r (x + k * r) = (-1) ^ k * qBracket r x := by
  have h1 := qPow_add_int_mul r hr (-(x + k * r)) k
  rw [show -(x + (k : ℂ) * r) + k * r = -x by ring] at h1
  have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [qBracket, qBracket, qPow_add_int_mul r hr, h1, mul_sub, ← mul_assoc, h2, one_mul]

/-- The coefficients of `E` change by the sign `(-1)^k` when the highest weight is moved by
`k r`. -/
theorem eCoeff_add_int_mul (r : ℕ) (hr : r ≠ 0) (μ : ℂ) (k : ℤ) (m : ℕ) :
    eCoeff r (μ + k * r) m = (-1) ^ k * eCoeff r μ m := by
  unfold eCoeff
  rw [show μ + (k : ℂ) * r - m + 1 = μ - m + 1 + k * r by ring, qBracket_add_int_mul r hr]
  ring

/-- The coefficients of `E` on the module of highest weight `i + k r` and dimension `i + 1`,
`0 ≤ i < r`, do not vanish: `{m} {i + k r - m + 1} ≠ 0` for `1 ≤ m ≤ i`. -/
theorem eCoeff_add_int_mul_ne_zero (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ) (m : ℕ)
    (h1 : 1 ≤ m) (hm : m < (i : ℕ) + 1) : eCoeff r ((i : ℕ) + k * r) m ≠ 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  have hi := i.isLt
  have hA : qBracket r (m : ℂ) ≠ 0 := by
    have := qBracket_intCast_ne_zero hr (m := (m : ℤ)) (by
      intro hdvd
      have := Int.le_of_dvd (by omega) hdvd
      omega)
    exact_mod_cast this
  have hB : qBracket r (((i : ℕ) : ℂ) + k * r - m + 1) ≠ 0 := by
    have e : (((i : ℕ) : ℂ) + k * r - m + 1) = (((i : ℕ) - m + 1 : ℤ) : ℂ) + k * r := by
      push_cast; ring
    rw [e, qBracket_add_int_mul r hr]
    refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (qBracket_intCast_ne_zero hr ?_)
    intro hdvd
    have := Int.le_of_dvd (by omega) hdvd
    omega
  unfold eCoeff
  exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero 2 (qBracket_one_ne_zero r))

/-! ### Powers of `E` and `F` on a highest-weight module -/

/-- A vector `v` of `ℂⁿ` continued by zero to all natural indices. -/
noncomputable def zeroExtend {n : ℕ} (v : Fin n → ℂ) (j : ℕ) : ℂ :=
  if h : j < n then v ⟨j, h⟩ else 0

/-- The continuation by zero of a vector `v` of `ℂⁿ` agrees with `v` at the indices below `n`. -/
theorem zeroExtend_apply {n : ℕ} (v : Fin n → ℂ) (i : Fin n) : zeroExtend v i = v i := by
  simp [zeroExtend]

/-- The continuation by zero of a vector of `ℂⁿ` vanishes at every index `j` with `n ≤ j`. -/
theorem zeroExtend_of_le {n : ℕ} (v : Fin n → ℂ) {j : ℕ} (h : n ≤ j) : zeroExtend v j = 0 := by
  simp [zeroExtend, Nat.not_lt.mpr h]

/-- The operator `E` of a highest-weight module moves the coordinates down by one step, with
the coefficients `eCoeff`. -/
theorem zeroExtend_highestWeightAction_E (r : ℕ) (μ : ℂ) {n : ℕ} (v : Fin n → ℂ) (j : ℕ)
    (hj : j < n) :
    zeroExtend (highestWeightAction r μ n .E v) j = eCoeff r μ (j + 1) * zeroExtend v (j + 1) := by
  rw [zeroExtend, dif_pos hj]
  show (if h : j + 1 < n then eCoeff r μ ((j : ℕ) + 1) * v ⟨j + 1, h⟩ else 0) = _
  by_cases h : j + 1 < n
  · rw [dif_pos h, zeroExtend, dif_pos h]
  · rw [dif_neg h, zeroExtend, dif_neg h, mul_zero]

/-- The coordinates of `Eᵗ v`: the coordinate `j + t` of `v` times the product of the
coefficients met on the way down. -/
theorem zeroExtend_highestWeightAction_E_pow (r : ℕ) (μ : ℂ) {n : ℕ} (t : ℕ) (v : Fin n → ℂ)
    (j : ℕ) (hj : j < n) :
    zeroExtend ((highestWeightAction r μ n .E ^ t) v) j =
      (∏ m ∈ Finset.range t, eCoeff r μ (j + 1 + m)) * zeroExtend v (j + t) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, zeroExtend_highestWeightAction_E r μ _ j hj]
    by_cases h : j + 1 < n
    · have e : ∀ m ∈ Finset.range t, eCoeff r μ (j + 1 + 1 + m) = eCoeff r μ (j + 1 + (m + 1)) :=
        fun m _ => by rw [show j + 1 + 1 + m = j + 1 + (m + 1) by ring]
      rw [ih (j + 1) h, Finset.prod_range_succ', show j + 1 + t = j + (t + 1) by ring,
        add_zero, Finset.prod_congr rfl e]
      ring
    · rw [zeroExtend_of_le _ (Nat.not_lt.mp h), mul_zero,
        zeroExtend_of_le v (by omega : n ≤ j + (t + 1)), mul_zero]

/-- The operator `F` of a highest-weight module moves the basis vector `e_j` to `e_{j+1}`. -/
theorem highestWeightAction_F_single (r : ℕ) (μ : ℂ) {n : ℕ} (j : ℕ) (hj : j + 1 < n) :
    highestWeightAction r μ n .F (Pi.single ⟨j, by omega⟩ 1) = Pi.single ⟨j + 1, hj⟩ 1 := by
  funext i
  show (if h : (i : ℕ) = 0 then (0 : ℂ)
    else (Pi.single (⟨j, by omega⟩ : Fin n) (1 : ℂ) : Fin n → ℂ)
      ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = _
  by_cases h : (i : ℕ) = 0
  · rw [dif_pos h, Pi.single_apply, if_neg]
    intro hi
    rw [hi] at h
    simp at h
  · rw [dif_neg h]
    simp only [Pi.single_apply, Fin.ext_iff]
    have : (i : ℕ) - 1 = j ↔ (i : ℕ) = j + 1 := by omega
    simp only [this]

/-- `Fʲ` moves the highest-weight vector `e_0` to `e_j`. -/
theorem highestWeightAction_F_pow_single (r : ℕ) (μ : ℂ) {n : ℕ} (j : ℕ) (hj : j < n) :
    (highestWeightAction r μ n .F ^ j) (Pi.single ⟨0, by omega⟩ 1) = Pi.single ⟨j, hj⟩ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), highestWeightAction_F_single r μ j hj]

/-- A subspace of `ℂⁿ` stable under the operators `E` and `F` of the highest-weight module of
weight `μ` is zero or everything, as soon as the coefficients `eCoeff r μ m`, `1 ≤ m < n`, of `E`
do not vanish: from a non-zero vector, a power of `E` reaches the highest-weight vector, and the
powers of `F` then give the whole basis. -/
theorem highestWeightAction_invariant_eq_bot_or_eq_top (r : ℕ) (μ : ℂ) {n : ℕ}
    (hc : ∀ m, 1 ≤ m → m < n → eCoeff r μ m ≠ 0) (W : Submodule ℂ (Fin n → ℂ))
    (hE : ∀ w ∈ W, highestWeightAction r μ n .E w ∈ W)
    (hF : ∀ w ∈ W, highestWeightAction r μ n .F w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  refine Or.inr ?_
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hEt : ∀ t : ℕ, ∀ x ∈ W, (highestWeightAction r μ n .E ^ t) x ∈ W := by
    intro t
    induction t with
    | zero => intro x hx; simpa using hx
    | succ t ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hE _ (ih x hx)
  have hFt : ∀ t : ℕ, ∀ x ∈ W, (highestWeightAction r μ n .F ^ t) x ∈ W := by
    intro t
    induction t with
    | zero => intro x hx; simpa using hx
    | succ t ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hF _ (ih x hx)
  -- the last non-zero coordinate of `w`
  have hne : (Finset.univ.filter fun i : Fin n => w i ≠ 0).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    exact hw0 (funext fun i => not_not.mp (hcon (Finset.mem_univ i)))
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_maximal hne
  rw [Finset.mem_filter] at hj₀
  have hlast : ∀ j : ℕ, (j₀ : ℕ) < j → zeroExtend w j = 0 := by
    intro j hj
    by_cases hjn : j < n
    · rw [zeroExtend, dif_pos hjn]
      by_contra hcon
      exact absurd (hmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
        (show j₀ ≤ (⟨j, hjn⟩ : Fin n) from hj.le)) (by simp [Fin.le_def]; omega)
    · exact zeroExtend_of_le w (Nat.not_lt.mp hjn)
  have hn : 0 < n := j₀.pos
  set c : ℂ := ∏ m ∈ Finset.range (j₀ : ℕ), eCoeff r μ (0 + 1 + m) with hcdef
  have hc0 : c ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm => hc _ (by omega) ?_
    have := Finset.mem_range.mp hm
    have := j₀.isLt
    omega
  -- `E ^ j₀` takes `w` to a non-zero multiple of the highest-weight vector
  have hx : (highestWeightAction r μ n .E ^ (j₀ : ℕ)) w =
      (c * w j₀) • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) := by
    funext i
    rw [← zeroExtend_apply ((highestWeightAction r μ n .E ^ (j₀ : ℕ)) w) i,
      zeroExtend_highestWeightAction_E_pow r μ _ w _ i.isLt]
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = ⟨0, hn⟩ := Fin.ext hi
      rw [hi, ← hcdef, zero_add, zeroExtend_apply, hi', Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
    · have hi' : i ≠ ⟨0, hn⟩ := fun h => hi (congrArg Fin.val h)
      rw [hlast _ (by omega), mul_zero, Pi.smul_apply, Pi.single_eq_of_ne hi', smul_zero]
  have he0 : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) ∈ W := by
    have h1 := W.smul_mem (c * w j₀)⁻¹ (hx ▸ hEt _ w hwW)
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 hj₀.2), one_smul] at h1
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  refine W.sum_mem fun i _ => ?_
  have h2 := W.smul_mem (v i) (highestWeightAction_F_pow_single r μ i i.isLt ▸ hFt i _ he0)
  have h3 : v i • (Pi.single (⟨i, i.isLt⟩ : Fin n) (1 : ℂ) : Fin n → ℂ) = Pi.single i (v i) := by
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  rwa [h3] at h2

/-! ### The highest-weight action under a shift of the weight by `k r` -/

/-- Moving the highest weight by `k r` multiplies `E` by the sign `(-1)^k`. -/
theorem highestWeightAction_E_add_int_mul (r : ℕ) (hr : r ≠ 0) (μ : ℂ) (k : ℤ) (n : ℕ) :
    highestWeightAction r (μ + k * r) n .E = ((-1 : ℂ) ^ k) • highestWeightAction r μ n .E := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show (if h : (i : ℕ) + 1 < n then eCoeff r (μ + k * r) (i + 1) * v ⟨i + 1, h⟩ else 0) =
    (-1 : ℂ) ^ k * (if h : (i : ℕ) + 1 < n then eCoeff r μ (i + 1) * v ⟨i + 1, h⟩ else 0)
  split_ifs
  · rw [eCoeff_add_int_mul r hr, mul_assoc]
  · rw [mul_zero]

/-- Moving the highest weight by `k r` multiplies `K` by the sign `(-1)^k`. -/
theorem highestWeightAction_K_add_int_mul (r : ℕ) (hr : r ≠ 0) (μ : ℂ) (k : ℤ) (n : ℕ) :
    highestWeightAction r (μ + k * r) n .K = ((-1 : ℂ) ^ k) • highestWeightAction r μ n .K := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show qPow r (μ + k * r - 2 * ((i : ℕ) : ℂ)) * v i =
    (-1 : ℂ) ^ k * (qPow r (μ - 2 * ((i : ℕ) : ℂ)) * v i)
  rw [show μ + (k : ℂ) * r - 2 * ((i : ℕ) : ℂ) = μ - 2 * ((i : ℕ) : ℂ) + k * r by ring,
    qPow_add_int_mul r hr, mul_assoc]

/-- Moving the highest weight by `k r` multiplies `K⁻¹` by the sign `(-1)^k`. -/
theorem highestWeightAction_Kinv_add_int_mul (r : ℕ) (hr : r ≠ 0) (μ : ℂ) (k : ℤ) (n : ℕ) :
    highestWeightAction r (μ + k * r) n .Kinv =
      ((-1 : ℂ) ^ k) • highestWeightAction r μ n .Kinv := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show qPow r (-(μ + k * r - 2 * ((i : ℕ) : ℂ))) * v i =
    (-1 : ℂ) ^ k * (qPow r (-(μ - 2 * ((i : ℕ) : ℂ))) * v i)
  rw [show -(μ + (k : ℂ) * r - 2 * ((i : ℕ) : ℂ)) =
      -(μ - 2 * ((i : ℕ) : ℂ)) + ((-k : ℤ) : ℂ) * r by push_cast; ring,
    qPow_add_int_mul r hr, mul_assoc, zpow_neg, ← inv_zpow]
  norm_num

/-- Moving the highest weight by `k r` adds the scalar `k r` to `H`. -/
theorem highestWeightAction_H_add_int_mul (r : ℕ) (μ : ℂ) (k : ℤ) (n : ℕ) :
    highestWeightAction r (μ + k * r) n .H =
      highestWeightAction r μ n .H + ((k : ℂ) * r) • (1 : Module.End ℂ (Fin n → ℂ)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show (μ + k * r - 2 * ((i : ℕ) : ℂ)) * v i =
    (μ - 2 * ((i : ℕ) : ℂ)) * v i + (k : ℂ) * r * v i
  ring

/-! ### The one-dimensional modules -/

/-- On a one-dimensional highest-weight module `E` acts by zero. -/
theorem highestWeightAction_E_one (r : ℕ) (μ : ℂ) : highestWeightAction r μ 1 .E = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show (if h : (i : ℕ) + 1 < 1 then eCoeff r μ (i + 1) * v ⟨i + 1, h⟩ else 0) = 0
  rw [dif_neg (by omega)]

/-- On a one-dimensional highest-weight module `F` acts by zero. -/
theorem highestWeightAction_F_one (r : ℕ) (μ : ℂ) : highestWeightAction r μ 1 .F = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show (if h : (i : ℕ) = 0 then (0 : ℂ) else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = 0
  rw [dif_pos (by omega)]

/-- On a one-dimensional module of highest weight `μ`, `K` acts by the scalar `q^μ`. -/
theorem highestWeightAction_K_one (r : ℕ) (μ : ℂ) :
    highestWeightAction r μ 1 .K = qPow r μ • (1 : Module.End ℂ (Fin 1 → ℂ)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show qPow r (μ - 2 * ((i : ℕ) : ℂ)) * v i = qPow r μ * v i
  rw [show (i : ℕ) = 0 by omega, Nat.cast_zero, mul_zero, sub_zero]

/-- On a one-dimensional module of highest weight `μ`, `K⁻¹` acts by the scalar `q^{-μ}`. -/
theorem highestWeightAction_Kinv_one (r : ℕ) (μ : ℂ) :
    highestWeightAction r μ 1 .Kinv = qPow r (-μ) • (1 : Module.End ℂ (Fin 1 → ℂ)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show qPow r (-(μ - 2 * ((i : ℕ) : ℂ))) * v i = qPow r (-μ) * v i
  rw [show (i : ℕ) = 0 by omega, Nat.cast_zero, mul_zero, sub_zero]

/-- On a one-dimensional module of highest weight `μ`, `H` acts by the scalar `μ`. -/
theorem highestWeightAction_H_one (r : ℕ) (μ : ℂ) :
    highestWeightAction r μ 1 .H = μ • (1 : Module.End ℂ (Fin 1 → ℂ)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  show (μ - 2 * ((i : ℕ) : ℂ)) * v i = μ * v i
  rw [show (i : ℕ) = 0 by omega, Nat.cast_zero, mul_zero, sub_zero]

namespace WeightModule

/-! ### Simple highest-weight modules -/

/-- On a highest-weight module the five generators act by `highestWeightAction`. -/
theorem ofHighestWeight_rho_gen (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (g : GeneratorH) :
    (ofHighestWeight r μ n hn h).ρ (Restricted.gen g) = highestWeightAction r μ n g := by
  show highestWeightRep r μ n hn h (Restricted.gen g) = highestWeightAction r μ n g
  rw [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- A highest-weight module on which the coefficients `eCoeff r μ m`, `1 ≤ m < n`, of `E` do not
vanish is simple: a subspace stable under the action of the algebra is zero or everything. -/
theorem ofHighestWeight_invariant_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ)
    (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r)
    (hc : ∀ m, 1 ≤ m → m < n → eCoeff r μ m ≠ 0)
    (W : Submodule ℂ (ofHighestWeight r μ n hn h))
    (hW : ∀ a, ∀ w ∈ W, (ofHighestWeight r μ n hn h).ρ a w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine highestWeightAction_invariant_eq_bot_or_eq_top r μ hc W (fun w hw => ?_) fun w hw => ?_
  · rw [← ofHighestWeight_rho_gen r μ n hn h]
    exact hW _ w hw
  · rw [← ofHighestWeight_rho_gen r μ n hn h]
    exact hW _ w hw

/-- The module `standardSimpleShift r i k`, of highest weight `i + k r` and dimension `i + 1`, is
simple for every `k`: a subspace stable under the action of the algebra is zero or everything. -/
theorem standardSimpleShift_invariant_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ)
    (W : Submodule ℂ (standardSimpleShift r i k))
    (hW : ∀ a, ∀ w ∈ W, (standardSimpleShift r i k).ρ a w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  ofHighestWeight_invariant_eq_bot_or_eq_top r _ _ _ _
    (fun m h1 hm => eCoeff_add_int_mul_ne_zero r i k m h1 hm) W hW

/-- A morphism of weight modules out of `standardSimpleShift r i k` is zero or injective. -/
theorem standardSimpleShift_hom_eq_zero_or_injective (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ)
    {N : WeightModule.{0} r} (f : standardSimpleShift r i k ⟶ N) :
    f = 0 ∨ Function.Injective f.toLinearMap := by
  have hker : ∀ a, ∀ w ∈ LinearMap.ker f.toLinearMap,
      (standardSimpleShift r i k).ρ a w ∈ LinearMap.ker f.toLinearMap := by
    intro a w hw
    have h := LinearMap.congr_fun (f.comm a) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hw, map_zero] at h
    exact LinearMap.mem_ker.mpr h
  rcases standardSimpleShift_invariant_eq_bot_or_eq_top r i k _ hker with h | h
  · exact Or.inr (LinearMap.ker_eq_bot.mp h)
  · exact Or.inl (Hom.ext (LinearMap.ker_eq_top.mp h))

/-- A morphism of weight modules into `standardSimpleShift r i k` is zero or surjective. -/
theorem hom_standardSimpleShift_eq_zero_or_surjective (r : ℕ) [r.AtLeastTwo] (i : Fin r)
    (k : ℤ) {N : WeightModule.{0} r} (f : N ⟶ standardSimpleShift r i k) :
    f = 0 ∨ Function.Surjective f.toLinearMap := by
  have hrange : ∀ a, ∀ w ∈ LinearMap.range f.toLinearMap,
      (standardSimpleShift r i k).ρ a w ∈ LinearMap.range f.toLinearMap := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨N.ρ a x, LinearMap.congr_fun (f.comm a) x⟩
  rcases standardSimpleShift_invariant_eq_bot_or_eq_top r i k _ hrange with h | h
  · exact Or.inl (Hom.ext (LinearMap.range_eq_bot.mp h))
  · exact Or.inr (LinearMap.range_eq_top.mp h)

variable {r : ℕ}

/-! ### Morphisms given on the generators -/

/-- A linear map between weight modules that commutes with the five generators commutes with the
whole algebra. -/
theorem comp_rho_eq_of_gen {M N : WeightModule.{u} r} (f : M →ₗ[ℂ] N)
    (hf : ∀ g : GeneratorH, f ∘ₗ M.ρ (Restricted.gen g) = N.ρ (Restricted.gen g) ∘ₗ f)
    (a : Restricted ℂ (qRootUnit r) r) : f ∘ₗ M.ρ a = N.ρ a ∘ₗ f := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (qRootUnit r) r) a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    ext v
    simp [Module.algebraMap_end_apply]
  | grade1 g => exact hf g
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- A linear equivalence between weight modules that commutes with the five generators is an
isomorphism of weight modules. -/
noncomputable def isoOfLinearEquiv {M N : WeightModule.{u} r} (e : M ≃ₗ[ℂ] N)
    (he : ∀ g : GeneratorH,
      e.toLinearMap ∘ₗ M.ρ (Restricted.gen g) = N.ρ (Restricted.gen g) ∘ₗ e.toLinearMap) :
    M ≅ N where
  hom := ⟨e.toLinearMap, comp_rho_eq_of_gen e.toLinearMap he⟩
  inv := ⟨e.symm.toLinearMap, fun a => by
    have h := comp_rho_eq_of_gen e.toLinearMap he a
    ext v
    apply e.injective
    have h' := LinearMap.congr_fun h (e.symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h' ⊢
    exact h'.symm⟩
  hom_inv_id := Hom.ext (by
    show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id
    ext v; simp)
  inv_hom_id := Hom.ext (by
    show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id
    ext v; simp)

/-! ### The action of the generators on a tensor product -/

/-- `E (v ⊗ w) = v ⊗ E w + E v ⊗ K w`. -/
theorem tensorObj_rho_E_tmul (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .E) (v ⊗ₜ[ℂ] w) =
      v ⊗ₜ[ℂ] N.ρ (Restricted.gen .E) w +
        M.ρ (Restricted.gen .E) v ⊗ₜ[ℂ] N.ρ (Restricted.gen .K) w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .E) (v ⊗ₜ[ℂ] w) = _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Δ.comul_E, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
    Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply]
  rfl

/-- `F (v ⊗ w) = K⁻¹ v ⊗ F w + F v ⊗ w`. -/
theorem tensorObj_rho_F_tmul (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .F) (v ⊗ₜ[ℂ] w) =
      M.ρ (Restricted.gen .Kinv) v ⊗ₜ[ℂ] N.ρ (Restricted.gen .F) w +
        M.ρ (Restricted.gen .F) v ⊗ₜ[ℂ] w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .F) (v ⊗ₜ[ℂ] w) = _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Δ.comul_F, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
    Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply]
  rfl

/-- `K (v ⊗ w) = K v ⊗ K w`. -/
theorem tensorObj_rho_K_tmul (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .K) (v ⊗ₜ[ℂ] w) =
      M.ρ (Restricted.gen .K) v ⊗ₜ[ℂ] N.ρ (Restricted.gen .K) w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .K) (v ⊗ₜ[ℂ] w) = _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Δ.comul_K, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  rfl

/-- `K⁻¹ (v ⊗ w) = K⁻¹ v ⊗ K⁻¹ w`. -/
theorem tensorObj_rho_Kinv_tmul (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .Kinv) (v ⊗ₜ[ℂ] w) =
      M.ρ (Restricted.gen .Kinv) v ⊗ₜ[ℂ] N.ρ (Restricted.gen .Kinv) w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .Kinv) (v ⊗ₜ[ℂ] w) = _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Δ.comul_Kinv, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  rfl

/-- `H (v ⊗ w) = H v ⊗ w + v ⊗ H w`. -/
theorem tensorObj_rho_H_tmul (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .H) (v ⊗ₜ[ℂ] w) =
      M.ρ (Restricted.gen .H) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] N.ρ (Restricted.gen .H) w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .H) (v ⊗ₜ[ℂ] w) = _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Δ.comul_H, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one,
    Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply]
  rfl

/-! ### Tensoring with a one-dimensional module -/

/-- Let `C` be a weight module spanned by one vector, on which `E` and `F` act by zero, `K` and
`K⁻¹` by a scalar `ε` and `H` by a scalar `c`. Let `f : T ≃ S` be a linear equivalence of weight
modules that carries the operators `E`, `F`, `K`, `K⁻¹`, `H` of `T` to the operators `ε E`, `F`,
`ε K`, `ε K⁻¹`, `H + c` of `S`. Then `v ↦ f v ⊗ φ 1` is an isomorphism from `T` to `S ⊗ C`. -/
theorem nonempty_iso_tensorObj_of_linearEquiv (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    {T S C : WeightModule.{u} r} (f : T ≃ₗ[ℂ] S) (φ : ℂ ≃ₗ[ℂ] C) (ε c : ℂ)
    (hCE : C.ρ (Restricted.gen .E) = 0) (hCF : C.ρ (Restricted.gen .F) = 0)
    (hCK : C.ρ (Restricted.gen .K) = ε • (1 : Module.End ℂ C))
    (hCKinv : C.ρ (Restricted.gen .Kinv) = ε • (1 : Module.End ℂ C))
    (hCH : C.ρ (Restricted.gen .H) = c • (1 : Module.End ℂ C))
    (hE : ∀ v, f (T.ρ (Restricted.gen .E) v) = ε • S.ρ (Restricted.gen .E) (f v))
    (hF : ∀ v, f (T.ρ (Restricted.gen .F) v) = S.ρ (Restricted.gen .F) (f v))
    (hK : ∀ v, f (T.ρ (Restricted.gen .K) v) = ε • S.ρ (Restricted.gen .K) (f v))
    (hKinv : ∀ v, f (T.ρ (Restricted.gen .Kinv) v) = ε • S.ρ (Restricted.gen .Kinv) (f v))
    (hH : ∀ v, f (T.ρ (Restricted.gen .H) v) = S.ρ (Restricted.gen .H) (f v) + c • f v) :
    Nonempty (T ≅ tensorObj Δ S C) := by
  let e : T ≃ₗ[ℂ] tensorObj Δ S C :=
    f ≪≫ₗ (TensorProduct.rid ℂ S).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℂ S) φ
  have he : ∀ v : T, e v = f v ⊗ₜ[ℂ] φ 1 := fun v => rfl
  refine ⟨isoOfLinearEquiv e fun g => LinearMap.ext fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he, he]
  cases g with
  | E =>
    rw [tensorObj_rho_E_tmul, hCE, hCK, hE, LinearMap.zero_apply, tmul_zero, zero_add,
      LinearMap.smul_apply, Module.End.one_apply, tmul_smul, smul_tmul']
  | F =>
    rw [tensorObj_rho_F_tmul, hCF, hF, LinearMap.zero_apply, tmul_zero, zero_add]
  | K =>
    rw [tensorObj_rho_K_tmul, hCK, hK, LinearMap.smul_apply, Module.End.one_apply, tmul_smul,
      smul_tmul']
  | Kinv =>
    rw [tensorObj_rho_Kinv_tmul, hCKinv, hKinv, LinearMap.smul_apply, Module.End.one_apply,
      tmul_smul, smul_tmul']
  | H =>
    rw [tensorObj_rho_H_tmul, hCH, hH, LinearMap.smul_apply, Module.End.one_apply, tmul_smul,
      add_tmul, smul_tmul']

/-- The module of highest weight `μ + k r` is the tensor product of the module of highest weight
`μ` and the same dimension with the one-dimensional module `C^H_{kr}`: on `v ⊗ 1` the operators
`E`, `K`, `K⁻¹` pick up the sign `(-1)^k = q^{kr}` by which `K` acts on `C^H_{kr}`, the operator
`H` picks up the scalar `k r`, and `F` is unchanged. -/
theorem nonempty_iso_ofHighestWeight_add_tensorObj_oneDim (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (μ : ℂ) (n : ℕ) (hn : n ≤ r) (k : ℤ)
    (h : ∃ l : ℤ, (n : ℂ) = l * r ∨ μ - n + 1 = l * r)
    (h' : ∃ l : ℤ, (n : ℂ) = l * r ∨ μ + k * r - n + 1 = l * r) :
    Nonempty (ofHighestWeight r (μ + k * r) n hn h' ≅
      tensorObj Δ (ofHighestWeight r μ n hn h) (oneDim r k)) := by
  have hr : r ≠ 0 := NeZero.ne r
  have hq : qPow r ((k : ℂ) * r) = (-1) ^ k := by
    have := qPow_add_int_mul r hr 0 k
    rwa [zero_add, show qPow r 0 = 1 by simp [qPow], mul_one] at this
  have hq' : qPow r (-((k : ℂ) * r)) = (-1) ^ k := by
    have := qPow_add_int_mul r hr 0 (-k)
    rw [zero_add, show qPow r 0 = 1 by simp [qPow], mul_one, zpow_neg, ← inv_zpow] at this
    rw [show -((k : ℂ) * r) = ((-k : ℤ) : ℂ) * r by push_cast; ring, this]
    norm_num
  let f : ofHighestWeight r (μ + k * r) n hn h' ≃ₗ[ℂ] ofHighestWeight r μ n hn h :=
    LinearEquiv.refl ℂ (Fin n → ℂ)
  let φ : ℂ ≃ₗ[ℂ] oneDim r k := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  refine nonempty_iso_tensorObj_of_linearEquiv Δ f φ ((-1) ^ k) (k * r) ?_ ?_ ?_ ?_ ?_
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) fun v => ?_
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_E_one]
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_F_one]
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_K_one, hq]
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_Kinv_one, hq']
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_H_one]
    rfl
  · rw [ofHighestWeight_rho_gen, ofHighestWeight_rho_gen, highestWeightAction_E_add_int_mul r hr]
    rfl
  · rw [ofHighestWeight_rho_gen, ofHighestWeight_rho_gen]
    rfl
  · rw [ofHighestWeight_rho_gen, ofHighestWeight_rho_gen, highestWeightAction_K_add_int_mul r hr]
    rfl
  · rw [ofHighestWeight_rho_gen, ofHighestWeight_rho_gen,
      highestWeightAction_Kinv_add_int_mul r hr]
    rfl
  · rw [ofHighestWeight_rho_gen, ofHighestWeight_rho_gen, highestWeightAction_H_add_int_mul]
    rfl

/-- The module `standardSimpleShift r i k` is the tensor product `S_i ⊗ C^H_{kr}` of the standard
simple module `S_i` with the one-dimensional module `C^H_{kr}`, for every Hopf structure on the
restricted unrolled quantum group. -/
theorem nonempty_iso_standardSimpleShift_tensorObj (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (i : Fin r) (k : ℤ) :
    Nonempty (standardSimpleShift r i k ≅ tensorObj Δ (standardSimple r i) (oneDim r k)) :=
  nonempty_iso_ofHighestWeight_add_tensorObj_oneDim r Δ (i : ℕ) ((i : ℕ) + 1) i.isLt k _ _

end WeightModule

end QuantumSl2
