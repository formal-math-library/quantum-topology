/-
Power series in `q` cut off at a degree, as lists of integers.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.Lemmas.Computability.WordPrimrec
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Truncated power series as lists

The coefficients of a power series below a degree `d` form a list of `d` integers.  Multiplying
or dividing by `1 - q ^ i`, by a power of `q`, by a sign, and adding are primitive recursive
operations on such lists, and so are multiplying and dividing by `(q)_M`.

## Main definitions

* `StandardForms.JonesTail.truncList d p`: the list of a series.
* `StandardForms.JonesTail.mulOneSub`, `StandardForms.JonesTail.divOneSub`,
  `StandardForms.JonesTail.shiftCoeffs`, `StandardForms.JonesTail.pochMul`,
  `StandardForms.JonesTail.pochDiv`: the operations.
-/

open Finset PowerSeries

namespace StandardForms.JonesTail

/-- The coefficients of a series below `d`. -/
noncomputable def truncList (d : ℕ) (p : PowerSeries ℤ) : List ℤ :=
  (List.range d).map fun j => coeff j p

/-- The sum of a list of integers from the left. -/
def intSum (L : List ℤ) : ℤ := L.foldl (fun s x => s + x) 0

/-- The list of the series `1`. -/
def oneCoeffs (d : ℕ) : List ℤ := (List.range d).map fun j => if j = 0 then 1 else 0

/-- Multiplication by `1 - q ^ i`. -/
def mulOneSub (i : ℕ) (L : List ℤ) : List ℤ :=
  (List.range L.length).map fun j => L.getD j 0 - if i ≤ j then L.getD (j - i) 0 else 0

/-- Division by `1 - q ^ i`. -/
def divOneSub (i : ℕ) (L : List ℤ) : List ℤ :=
  (List.range L.length).map fun j =>
    intSum ((List.range (j + 1)).map fun k => if (j - k) % i = 0 then L.getD k 0 else 0)

/-- Multiplication by `q ^ e`, with the sign `-1` when `b` holds. -/
def shiftCoeffs (b : Bool) (e : ℕ) (L : List ℤ) : List ℤ :=
  (List.range L.length).map fun j =>
    if e ≤ j then (if b then -L.getD (j - e) 0 else L.getD (j - e) 0) else 0

/-- Addition. -/
def addCoeffs (L L' : List ℤ) : List ℤ :=
  (List.range L.length).map fun j => L.getD j 0 + L'.getD j 0

/-- Multiplication by `(q)_M`. -/
def pochMul (M : ℕ) (L : List ℤ) : List ℤ :=
  ((List.range M).map fun j => j + 1).foldl (fun L i => mulOneSub i L) L

/-- Division by `(q)_M`. -/
def pochDiv (M : ℕ) (L : List ℤ) : List ℤ :=
  ((List.range M).map fun j => j + 1).foldl (fun L i => divOneSub i L) L

theorem intSum_eq_sum (L : List ℤ) : intSum L = L.sum := List.sum_eq_foldl.symm

/-- The coefficients of a truncated series. -/
theorem getD_truncList {d j : ℕ} (h : j < d) (p : PowerSeries ℤ) :
    (truncList d p).getD j 0 = coeff j p := by
  simp [truncList, List.getD_eq_getElem?_getD, h]

/-- The length of a truncated series. -/
theorem length_truncList (d : ℕ) (p : PowerSeries ℤ) : (truncList d p).length = d := by
  simp [truncList]

/-- The list of the series `1`. -/
theorem oneCoeffs_eq (d : ℕ) : oneCoeffs d = truncList d 1 := by
  refine List.map_congr_left fun j _ => ?_
  rw [coeff_one]

/-- Multiplication by `1 - q ^ i` on lists. -/
theorem mulOneSub_truncList (i d : ℕ) (p : PowerSeries ℤ) :
    mulOneSub i (truncList d p) = truncList d ((1 - X ^ i) * p) := by
  rw [mulOneSub, length_truncList]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [getD_truncList hj, sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  split_ifs with h
  · rw [getD_truncList (by omega)]
  · rfl

/-- The series of `1 / (1 - q ^ i)`. -/
theorem invOfUnit_one_sub_X_pow {i : ℕ} (hi : 0 < i) :
    invOfUnit (1 - X ^ i : PowerSeries ℤ) 1 = mk fun j => if j % i = 0 then 1 else 0 := by
  have h1 : (1 - X ^ i : PowerSeries ℤ) * invOfUnit (1 - X ^ i) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [hi.ne'])
  have h2 : (1 - X ^ i : PowerSeries ℤ) * (mk fun j => if j % i = 0 then 1 else 0) = 1 := by
    ext j
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk, coeff_one]
    by_cases hij : i ≤ j
    · rw [if_pos hij, coeff_mk, ← Nat.mod_eq_sub_mod hij, sub_self, if_neg (by omega)]
    · rw [if_neg hij, sub_zero, Nat.mod_eq_of_lt (by omega)]
  calc invOfUnit (1 - X ^ i : PowerSeries ℤ) 1
      = invOfUnit (1 - X ^ i) 1 * ((1 - X ^ i) * mk fun j => if j % i = 0 then 1 else 0) := by
        rw [h2, mul_one]
    _ = (mk fun j => if j % i = 0 then 1 else 0) := by rw [← mul_assoc, mul_comm _ (1 - X ^ i), h1, one_mul]

/-- Division by `1 - q ^ i` on lists. -/
theorem divOneSub_truncList {i : ℕ} (hi : 0 < i) (d : ℕ) (p : PowerSeries ℤ) :
    divOneSub i (truncList d p) = truncList d (p * invOfUnit (1 - X ^ i) 1) := by
  rw [divOneSub, length_truncList]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [intSum_eq_sum, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    invOfUnit_one_sub_X_pow hi, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [getD_truncList (by omega), coeff_mk, mul_ite, mul_one, mul_zero]

/-- The shift on lists. -/
theorem shiftCoeffs_truncList (b : Bool) (e d : ℕ) (p : PowerSeries ℤ) :
    shiftCoeffs b e (truncList d p) = truncList d ((if b then -1 else 1) * X ^ e * p) := by
  rw [shiftCoeffs, length_truncList]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  cases b
  · simp only [Bool.false_eq_true, if_false, one_mul, coeff_X_pow_mul']
    split_ifs with h
    · rw [getD_truncList (by omega)]
    · rfl
  · simp only [if_true, neg_mul, one_mul, map_neg, coeff_X_pow_mul']
    split_ifs with h
    · rw [getD_truncList (by omega)]
    · simp

/-- The addition on lists. -/
theorem addCoeffs_truncList (d : ℕ) (p p' : PowerSeries ℤ) :
    addCoeffs (truncList d p) (truncList d p') = truncList d (p + p') := by
  rw [addCoeffs, length_truncList]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [getD_truncList hj, getD_truncList hj, map_add]

/-- Multiplication by `(q)_M` on lists. -/
theorem pochMul_truncList (M d : ℕ) (p : PowerSeries ℤ) :
    pochMul M (truncList d p) = truncList d (p * qPochhammerSelf X M) := by
  induction M with
  | zero => simp [pochMul, qPochhammerSelf]
  | succ M ih =>
    have e : pochMul (M + 1) (truncList d p) = mulOneSub (M + 1) (pochMul M (truncList d p)) := by
      simp [pochMul, List.range_succ]
    rw [e, ih, mulOneSub_truncList, qPochhammerSelf, qPochhammerSelf,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 M)]
    congr 1
    ring

/-- Division by `(q)_M` on lists. -/
theorem pochDiv_truncList (M d : ℕ) (p : PowerSeries ℤ) :
    pochDiv M (truncList d p) = truncList d (p * invOfUnit (qPochhammerSelf X M) 1) := by
  have hc : ∀ M : ℕ, constantCoeff (qPochhammerSelf (X : PowerSeries ℤ) M) = 1 := fun M => by
    rw [qPochhammerSelf, map_prod]
    refine prod_eq_one fun i hi => ?_
    have : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
    simp [this]
  induction M with
  | zero =>
    have : invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) 0) 1 = 1 := by
      have := mul_invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) 0) 1 (by simp [hc])
      simpa [qPochhammerSelf] using this
    simp [pochDiv, this]
  | succ M ih =>
    have e : pochDiv (M + 1) (truncList d p) = divOneSub (M + 1) (pochDiv M (truncList d p)) := by
      simp [pochDiv, List.range_succ]
    rw [e, ih, divOneSub_truncList (Nat.succ_pos M), mul_assoc]
    congr 2
    have h1 := mul_invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) M) 1 (by simp [hc])
    have h2 := mul_invOfUnit (1 - X ^ (M + 1) : PowerSeries ℤ) 1 (by simp)
    have h3 := mul_invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) (M + 1)) 1 (by simp [hc])
    have hs : qPochhammerSelf (X : PowerSeries ℤ) (M + 1) =
        qPochhammerSelf X M * (1 - X ^ (M + 1)) := by
      rw [qPochhammerSelf, qPochhammerSelf, Finset.prod_Icc_succ_top (Nat.le_add_left 1 M)]
    rw [hs] at h3 ⊢
    linear_combination invOfUnit (qPochhammerSelf X M * (1 - X ^ (M + 1)) : PowerSeries ℤ) 1 *
      ((1 - X ^ (M + 1)) * invOfUnit (1 - X ^ (M + 1) : PowerSeries ℤ) 1 * h1 + h2) -
      invOfUnit (qPochhammerSelf X M : PowerSeries ℤ) 1 *
      invOfUnit (1 - X ^ (M + 1) : PowerSeries ℤ) 1 * h3

/-! ### Primitive recursion -/

open Primrec

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- The length of a mapped range. -/
theorem primrec_mapRange {f : α → ℕ} {g : α → ℕ → β} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (List.range (f a)).map (g a) :=
  list_map (list_range.comp hf) hg

/-- The sum of integers is primitive recursive. -/
theorem primrec_intSum : Primrec intSum :=
  list_foldl Primrec.id (const 0) (int_add.comp (fst.comp snd) (snd.comp snd)).to₂

/-- The series `1` is primitive recursive. -/
theorem primrec_oneCoeffs : Primrec oneCoeffs :=
  primrec_mapRange Primrec.id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1) (const 0)).to₂

/-- An entry of a list of integers. -/
theorem primrec_intGetD {f : α → List ℤ} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).getD (g a) 0 :=
  (list_getD (0 : ℤ)).comp hf hg

/-- Multiplication by `1 - q ^ i` is primitive recursive. -/
theorem primrec_mulOneSub : Primrec₂ mulOneSub :=
  (primrec_mapRange (α := ℕ × List ℤ) (list_length.comp snd)
    (int_sub.comp (primrec_intGetD (snd.comp fst) snd)
      (Primrec.ite (nat_le.comp (fst.comp fst) snd)
        (primrec_intGetD (snd.comp fst) (nat_sub.comp snd (fst.comp fst))) (const 0))).to₂).to₂

/-- Division by `1 - q ^ i` is primitive recursive. -/
theorem primrec_divOneSub : Primrec₂ divOneSub := by
  have hterm : Primrec₂ fun (q : (ℕ × List ℤ) × ℕ) (k : ℕ) =>
      if (q.2 - k) % q.1.1 = 0 then q.1.2.getD k 0 else 0 :=
    (Primrec.ite (Primrec.eq.comp
      (nat_mod.comp (nat_sub.comp (snd.comp fst) snd) (fst.comp (fst.comp fst))) (const 0))
      (primrec_intGetD (snd.comp (fst.comp fst)) snd) (const 0)).to₂
  have hentry : Primrec₂ fun (p : ℕ × List ℤ) (j : ℕ) =>
      intSum ((List.range (j + 1)).map fun k => if (j - k) % p.1 = 0 then p.2.getD k 0 else 0) :=
    (primrec_intSum.comp (primrec_mapRange (succ.comp snd) hterm)).to₂
  exact (primrec_mapRange (list_length.comp snd) hentry).to₂

/-- The shift is primitive recursive. -/
theorem primrec_shiftCoeffs :
    Primrec fun q : Bool × ℕ × List ℤ => shiftCoeffs q.1 q.2.1 q.2.2 := by
  refine primrec_mapRange (list_length.comp (snd.comp snd)) ?_
  have hx : Primrec fun q : (Bool × ℕ × List ℤ) × ℕ => q.1.2.2.getD (q.2 - q.1.2.1) 0 :=
    primrec_intGetD (snd.comp (snd.comp fst)) (nat_sub.comp snd (fst.comp (snd.comp fst)))
  exact (Primrec.ite (nat_le.comp (fst.comp (snd.comp fst)) snd)
    (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const true)) (int_neg.comp hx) hx)
    (const 0)).to₂

/-- The addition is primitive recursive. -/
theorem primrec_addCoeffs : Primrec₂ addCoeffs :=
  (primrec_mapRange (α := List ℤ × List ℤ) (list_length.comp fst)
    (int_add.comp (primrec_intGetD (fst.comp fst) snd)
      (primrec_intGetD (snd.comp fst) snd)).to₂).to₂

/-- A fold of an operation indexed by `1, …, M`. -/
theorem primrec_foldRange {op : ℕ → List ℤ → List ℤ} (h : Primrec₂ op) :
    Primrec₂ fun M L => ((List.range M).map fun j => j + 1).foldl (fun L i => op i L) L :=
  (list_foldl (primrec_mapRange fst (succ.comp snd).to₂) snd
    (h.comp (snd.comp snd) (fst.comp snd)).to₂).to₂

/-- Multiplication by `(q)_M` is primitive recursive. -/
theorem primrec_pochMul : Primrec₂ pochMul := primrec_foldRange primrec_mulOneSub

/-- Division by `(q)_M` is primitive recursive. -/
theorem primrec_pochDiv : Primrec₂ pochDiv := primrec_foldRange primrec_divOneSub

end StandardForms.JonesTail
