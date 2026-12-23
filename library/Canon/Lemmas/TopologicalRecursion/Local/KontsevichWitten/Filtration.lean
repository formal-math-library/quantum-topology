/-
Orders and degrees of series in the times and the genus variable.
-/
import Canon.Lemmas.TopologicalRecursion.Local.Flow
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.SModEq.Basic

/-!
# Orders of series in the times

A time has order `1` and the genus variable `ħ` order `2`, so the order of the coefficient of a
correlator of genus `g` with `n` points is `2 g + n`.  A time `t d` has degree `d - 1` and `ħ`
degree `-3`, so the correlators live in degree `-3`.  The derivatives `D k = (2 k + 1)!! ∂ k` and
the operations of the loop equations at a point without deformation respect both.

## Main definitions

* `TopologicalRecursion.Local.below`, `TopologicalRecursion.Local.graded`.
* `TopologicalRecursion.Local.timeSum`: `∑ d, t d * Y d`.
* `TopologicalRecursion.Local.oddDeriv`, `TopologicalRecursion.Local.shiftSum`,
  `TopologicalRecursion.Local.pairSum`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

/-- The order of a variable. -/
def varOrder : Var → ℕ :=
  Sum.elim (fun _ => 1) fun b => if b then 2 else 0

/-- The degree of a variable. -/
def varExcess : Var → ℤ :=
  Sum.elim (fun d => (d : ℤ) - 1) fun b => if b then -3 else 0

/-- The series without coefficients of order below `m`. -/
def below (m : ℕ) : Submodule ℂ Series where
  carrier := {F | ∀ n, weight varOrder n < m → coeff n F = 0}
  add_mem' hF hG n hn := by rw [map_add, hF n hn, hG n hn, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c F hF n hn := by rw [map_smul, hF n hn, smul_zero]

theorem mem_below {m : ℕ} {F : Series} :
    F ∈ below m ↔ ∀ n, weight varOrder n < m → coeff n F = 0 :=
  Iff.rfl

theorem below_antitone {m m' : ℕ} (h : m ≤ m') {F : Series} (hF : F ∈ below m') : F ∈ below m :=
  fun n hn => hF n (hn.trans_le h)

theorem mem_below_zero (F : Series) : F ∈ below 0 :=
  fun _ hn => absurd hn (Nat.not_lt_zero _)

/-- A series in all filtration steps vanishes. -/
theorem eq_zero_of_mem_below {F : Series} (h : ∀ m, F ∈ below m) : F = 0 :=
  MvPowerSeries.ext fun n => h _ n (Nat.lt_succ_self _)

theorem mul_mem_below {a b m : ℕ} {F G : Series} (hF : F ∈ below a) (hG : G ∈ below b)
    (h : m ≤ a + b) : F * G ∈ below m := by
  classical
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, map_add] at hn
  rcases Nat.lt_or_ge (weight varOrder p.1) a with h1 | h1
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem hbar_mem_below : hbar ∈ below 2 := by
  classical
  intro n hn
  rw [hbar, coeff_X, if_neg]
  rintro rfl
  simp [weight_single, varOrder] at hn

theorem X_time_mem_below (d : ℕ) : (X (timeVar d) : Series) ∈ below 1 := by
  classical
  intro n hn
  rw [coeff_X, if_neg]
  rintro rfl
  simp [weight_single, varOrder] at hn

theorem dT_mem_below {m : ℕ} {F : Series} (hF : F ∈ below (m + 1)) (k : ℕ) : dT k F ∈ below m :=
  fun n hn => by
    rw [coeff_pderiv, hF _ (by rw [map_add, weight_single]; simpa [varOrder] using hn), zero_mul]

/-- The series whose coefficients are free of `u` and have degree `c`. -/
def graded (c : ℤ) : Submodule ℂ Series where
  carrier := {F | ∀ n, coeff n F ≠ 0 → n flowVar = 0 ∧ weight varExcess n = c}
  add_mem' {F G} hF hG n hn := by
    by_cases h : coeff n F = 0
    · exact hG n (by rwa [map_add, h, zero_add] at hn)
    · exact hF n h
  zero_mem' n hn := absurd (map_zero _) hn
  smul_mem' c F hF n hn := hF n fun h => hn (by rw [map_smul, h, smul_zero])

theorem mem_graded {c : ℤ} {F : Series} :
    F ∈ graded c ↔ ∀ n, coeff n F ≠ 0 → n flowVar = 0 ∧ weight varExcess n = c :=
  Iff.rfl

theorem mul_mem_graded {a b c : ℤ} {F G : Series} (hF : F ∈ graded a) (hG : G ∈ graded b)
    (h : a + b = c) : F * G ∈ graded c := by
  classical
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h1, h2⟩ := hF _ (left_ne_zero_of_mul hne)
  obtain ⟨h3, h4⟩ := hG _ (right_ne_zero_of_mul hne)
  rw [← Finset.mem_antidiagonal.1 hp, map_add, Finsupp.add_apply]
  exact ⟨by omega, by omega⟩

theorem hbar_mem_graded : hbar ∈ graded (-3) := by
  classical
  intro n hn
  rw [hbar, coeff_X] at hn
  obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hn
  simp [weight_single, varExcess]

theorem X_time_mem_graded (d : ℕ) : (X (timeVar d) : Series) ∈ graded ((d : ℤ) - 1) := by
  classical
  intro n hn
  rw [coeff_X] at hn
  obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hn
  simp [weight_single, varExcess]

theorem dT_mem_graded {c c' : ℤ} {F : Series} (hF : F ∈ graded c) (k : ℕ)
    (h : c' + ((k : ℤ) - 1) = c) : dT k F ∈ graded c' := fun n hn => by
  rw [coeff_pderiv] at hn
  obtain ⟨h1, h2⟩ := hF _ (left_ne_zero_of_mul hn)
  rw [map_add, weight_single, one_smul, show varExcess (timeVar k) = (k : ℤ) - 1 from rfl] at h2
  exact ⟨by simpa using h1, by omega⟩

/-! ### Sums over the times -/

/-- The sum `∑ d, t d * Y d` over all `d`. -/
def timeSum (Y : ℕ → Series) : Series :=
  qSum Y + Y 1

theorem coeff_timeSum (Y : ℕ → Series) (n : Var →₀ ℕ) :
    coeff n (timeSum Y) = ∑ d ∈ timeSupport n, coeff (n - single (timeVar d) 1) (Y d) := by
  rw [timeSum, map_add, coeff_qSum, sub_add_cancel]

theorem timeSum_mem_below {m : ℕ} {Y : ℕ → Series} (h : ∀ d, Y d ∈ below m) :
    timeSum Y ∈ below (m + 1) := by
  intro n hn
  rw [coeff_timeSum]
  refine Finset.sum_eq_zero fun d hd => h d _ ?_
  have := congrArg (weight varOrder) (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (mem_timeSupport.1 hd))) :
      n - single (timeVar d) 1 + single (timeVar d) 1 = n)
  rw [map_add, weight_single, one_smul, show varOrder (timeVar d) = 1 from rfl] at this
  omega

theorem timeSum_mem_graded {c : ℤ} {Y : ℕ → Series} (h : ∀ d : ℕ, Y d ∈ graded (c - ((d : ℤ) - 1))) :
    timeSum Y ∈ graded c := by
  intro n hn
  rw [coeff_timeSum] at hn
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h1, h2⟩ := h d _ hne
  have := congrArg (weight varExcess) (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (mem_timeSupport.1 hd))) :
      n - single (timeVar d) 1 + single (timeVar d) 1 = n)
  rw [map_add, weight_single, one_smul, show varExcess (timeVar d) = (d : ℤ) - 1 from rfl] at this
  exact ⟨by simpa [Finsupp.tsub_apply] using h1, by omega⟩

theorem timeSum_add (Y Z : ℕ → Series) :
    timeSum (fun d => Y d + Z d) = timeSum Y + timeSum Z := by
  simp only [timeSum, qSum_add]
  ring

theorem timeSum_sub (Y Z : ℕ → Series) :
    timeSum (fun d => Y d - Z d) = timeSum Y - timeSum Z := by
  simp only [timeSum, qSum_sub]
  ring

theorem timeSum_zero : timeSum (fun _ => 0) = 0 := by
  simp [timeSum, qSum_zero]

theorem timeSum_smul (c : ℂ) (Y : ℕ → Series) :
    timeSum (fun d => c • Y d) = c • timeSum Y := by
  simp only [timeSum, qSum_smul, smul_add]

theorem timeSum_mul_left (F : Series) (Y : ℕ → Series) :
    timeSum (fun d => F * Y d) = F * timeSum Y := by
  simp only [timeSum, qSum_mul_left, mul_add]

theorem timeSum_comm (Y : ℕ → ℕ → Series) :
    timeSum (fun d => timeSum (Y d)) = timeSum fun e => timeSum fun d => Y d e := by
  simp only [timeSum, qSum_add]
  rw [qSum_comm]
  ring

/-- A time as a sum. -/
theorem X_time_mul (d : ℕ) (F : Series) :
    X (timeVar d) * F = timeSum fun e => if e = d then F else 0 := by
  rw [timeSum, ← shiftedTime_mul_eq_qSum, shiftedTime]
  rcases eq_or_ne d 1 with rfl | h
  · simp only [if_true]
    ring
  · simp [h, h.symm]

theorem dT_timeSum (k : ℕ) (Y : ℕ → Series) :
    dT k (timeSum Y) = Y k + timeSum fun d => dT k (Y d) := by
  simp only [timeSum, map_add, pderiv_qSum]
  ring

/-! ### The operations of the loop equations -/

/-- The derivative `(2 k + 1)!! ∂ k`. -/
def oddDeriv (k : ℕ) : Derivation ℂ Series Series :=
  modeNum k • dT k

theorem oddDeriv_apply (k : ℕ) (F : Series) : oddDeriv k F = modeNum k • dT k F :=
  rfl

theorem oddDeriv_comm (a b : ℕ) (F : Series) :
    oddDeriv a (oddDeriv b F) = oddDeriv b (oddDeriv a F) := by
  simp only [oddDeriv_apply, Derivation.map_smul, dT]
  rw [pderiv_comm (timeVar a) (timeVar b) F, smul_comm]

theorem oddDeriv_hbar_mul (k : ℕ) (F : Series) : oddDeriv k (hbar * F) = hbar * oddDeriv k F := by
  simp only [oddDeriv_apply, dT_hbar_mul, mul_smul_comm]

theorem oddDeriv_mem_below {m : ℕ} {F : Series} (hF : F ∈ below (m + 1)) (k : ℕ) :
    oddDeriv k F ∈ below m :=
  Submodule.smul_mem _ _ (dT_mem_below hF k)

theorem oddDeriv_mem_graded {c c' : ℤ} {F : Series} (hF : F ∈ graded c) (k : ℕ)
    (h : c' + ((k : ℤ) - 1) = c) : oddDeriv k F ∈ graded c' :=
  Submodule.smul_mem _ _ (dT_mem_graded hF k h)

/-- `1 / (2 d - 1)!!`. -/
def invOdd (d : ℕ) : ℂ :=
  (∏ p ∈ Finset.range d, (2 * (p : ℂ) + 1))⁻¹

theorem modeNum_natCast_eq_prod (k : ℕ) : modeNum k = ∏ p ∈ Finset.range (k + 1), (2 * (p : ℂ) + 1) := by
  rw [modeNum, if_pos (Int.natCast_nonneg k), Int.toNat_natCast]

theorem modeNum_natCast_ne_zero (k : ℕ) : modeNum k ≠ 0 := by
  rw [modeNum_natCast_eq_prod]
  exact Finset.prod_ne_zero_iff.2 fun p _ => by exact_mod_cast (Nat.succ_ne_zero (2 * p))

theorem modeNum_mul_invOdd (k : ℕ) : modeNum k * invOdd k = 2 * (k : ℂ) + 1 := by
  rw [modeNum_natCast_eq_prod, invOdd, Finset.prod_range_succ, mul_right_comm, mul_inv_cancel₀, one_mul]
  exact Finset.prod_ne_zero_iff.2 fun p _ => by exact_mod_cast (Nat.succ_ne_zero (2 * p))

/-- The member at an integer, zero at negative integers. -/
def extZero (Y : ℕ → Series) (i : ℤ) : Series :=
  if 0 ≤ i then Y i.toNat else 0

theorem extZero_natCast (Y : ℕ → Series) (k : ℕ) : extZero Y k = Y k := by
  simp [extZero]

theorem extZero_of_neg (Y : ℕ → Series) {i : ℤ} (h : i < 0) : extZero Y i = 0 :=
  if_neg (not_le.2 h)

theorem map_extZero {L : Type*} [FunLike L Series Series] [ZeroHomClass L Series Series] (φ : L)
    (Y : ℕ → Series) (i : ℤ) : φ (extZero Y i) = extZero (fun x => φ (Y x)) i := by
  rw [extZero, extZero]
  split_ifs <;> simp

theorem extZero_mem {p : Submodule ℂ Series} {Y : ℕ → Series} (i : ℤ)
    (h : ∀ x : ℕ, (x : ℤ) = i → Y x ∈ p) : extZero Y i ∈ p := by
  rw [extZero]
  split_ifs with hi
  · exact h _ (Int.toNat_of_nonneg hi)
  · exact zero_mem _

/-- The part of the loop equation of level `j` linear in the times and in `Y`:
`∑ d, t d / (2 d - 1)!! * Y (j + d - 1)`. -/
def shiftSum (j : ℕ) (Y : ℕ → Series) : Series :=
  timeSum fun d => invOdd d • extZero Y ((j : ℤ) + d - 1)

theorem shiftSum_add (j : ℕ) (Y Z : ℕ → Series) :
    shiftSum j (fun x => Y x + Z x) = shiftSum j Y + shiftSum j Z := by
  simp only [shiftSum, ← timeSum_add]
  congr 1
  funext d
  rw [← smul_add, extZero, extZero, extZero]
  split_ifs <;> simp

theorem shiftSum_smul (j : ℕ) (c : ℂ) (Y : ℕ → Series) :
    shiftSum j (fun x => c • Y x) = c • shiftSum j Y := by
  simp only [shiftSum, ← timeSum_smul]
  congr 1
  funext d
  rw [smul_comm, extZero, extZero]
  split_ifs <;> simp

theorem shiftSum_sub (j : ℕ) (Y Z : ℕ → Series) :
    shiftSum j (fun x => Y x - Z x) = shiftSum j Y - shiftSum j Z := by
  simp only [shiftSum, ← timeSum_sub]
  congr 1
  funext d
  rw [← smul_sub, extZero, extZero, extZero]
  split_ifs <;> simp

theorem shiftSum_mul_left (j : ℕ) (F : Series) (Y : ℕ → Series) :
    shiftSum j (fun x => F * Y x) = F * shiftSum j Y := by
  simp only [shiftSum, ← timeSum_mul_left]
  congr 1
  funext d
  rw [mul_smul_comm, extZero, extZero]
  split_ifs <;> simp

theorem shiftSum_zero (j : ℕ) : shiftSum j (fun _ => 0) = 0 := by
  simp [shiftSum, extZero, timeSum_zero]

theorem shiftSum_sum {ι : Type*} (j : ℕ) (s : Finset ι) (Y : ι → ℕ → Series) :
    shiftSum j (fun x => ∑ i ∈ s, Y i x) = ∑ i ∈ s, shiftSum j (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftSum_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, shiftSum_add, ih]

/-- The derivative of the linear part. -/
theorem oddDeriv_shiftSum (j k : ℕ) (Y : ℕ → Series) :
    oddDeriv k (shiftSum j Y) = (2 * (k : ℂ) + 1) • extZero Y ((j : ℤ) + k - 1) +
      shiftSum j fun x => oddDeriv k (Y x) := by
  rw [oddDeriv_apply, shiftSum, dT_timeSum, smul_add, smul_smul, modeNum_mul_invOdd, shiftSum,
    ← timeSum_smul]
  congr 2
  funext d
  rw [Derivation.map_smul, map_extZero, smul_comm]
  congr 1
  rw [extZero, extZero]
  split_ifs <;> simp [oddDeriv_apply]

/-- Two linear parts commute. -/
theorem shiftSum_comm (j k : ℕ) (Y : ℕ → ℕ → Series) :
    shiftSum j (fun x => shiftSum k (Y x)) = shiftSum k fun y => shiftSum j fun x => Y x y := by
  have h : ∀ (j k : ℕ) (Y : ℕ → ℕ → Series), shiftSum j (fun x => shiftSum k (Y x)) =
      timeSum fun d => timeSum fun e => (invOdd d * invOdd e) •
        (if 0 ≤ (j : ℤ) + d - 1 then extZero (Y ((j : ℤ) + d - 1).toNat) ((k : ℤ) + e - 1)
          else 0) := by
    intro j k Y
    rw [shiftSum]
    congr 1
    funext d
    rw [extZero]
    split_ifs
    · rw [shiftSum, ← timeSum_smul]
      simp only [smul_smul]
    · simp [timeSum_zero]
  rw [h, h, timeSum_comm]
  congr 1
  funext d
  congr 1
  funext e
  rw [mul_comm, extZero, extZero]
  split_ifs <;> simp

theorem shiftSum_mem_below {m : ℕ} (j : ℕ) {Y : ℕ → Series} (h : ∀ x, Y x ∈ below m) :
    shiftSum j Y ∈ below (m + 1) :=
  timeSum_mem_below fun _ => Submodule.smul_mem _ _ (extZero_mem _ fun x _ => h x)

theorem shiftSum_mem_graded {c : ℤ} (j : ℕ) {Y : ℕ → Series}
    (h : ∀ x : ℕ, Y x ∈ graded (c + j - x)) : shiftSum j Y ∈ graded c :=
  timeSum_mem_graded fun d => Submodule.smul_mem _ _ (extZero_mem _ fun x hx => by
    have := h x
    rwa [show c + (j : ℤ) - x = c - ((d : ℤ) - 1) by omega] at this)

/-- The sum over `a + b = j - 2`. -/
def pairSum (j : ℕ) (f : ℕ → ℕ → Series) : Series :=
  ∑ a ∈ Finset.range (j - 1), f a (j - 2 - a)

theorem pairSum_swap (j : ℕ) (f : ℕ → ℕ → Series) :
    pairSum j (fun a b => f b a) = pairSum j f := by
  rw [pairSum, pairSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.mem_range.1 ha
  rw [show j - 1 - 1 - a = j - 2 - a by omega, show j - 2 - (j - 2 - a) = a by omega]

theorem pairSum_add (j : ℕ) (f g : ℕ → ℕ → Series) :
    pairSum j (fun a b => f a b + g a b) = pairSum j f + pairSum j g :=
  Finset.sum_add_distrib

theorem pairSum_smul (j : ℕ) (c : ℂ) (f : ℕ → ℕ → Series) :
    pairSum j (fun a b => c • f a b) = c • pairSum j f :=
  Finset.smul_sum.symm

theorem pairSum_mul_left (j : ℕ) (F : Series) (f : ℕ → ℕ → Series) :
    pairSum j (fun a b => F * f a b) = F * pairSum j f :=
  (Finset.mul_sum ..).symm

theorem pairSum_comm (j k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Series) :
    pairSum j (fun a b => pairSum k fun c e => f a b c e) =
      pairSum k fun c e => pairSum j fun a b => f a b c e :=
  Finset.sum_comm

theorem pairSum_mem {p : Submodule ℂ Series} (j : ℕ) {f : ℕ → ℕ → Series}
    (h : ∀ a b, a + b + 2 = j → f a b ∈ p) : pairSum j f ∈ p :=
  Submodule.sum_mem _ fun a ha => h _ _ (by have := Finset.mem_range.1 ha; omega)

theorem shiftSum_pairSum (j k : ℕ) (f : ℕ → ℕ → ℕ → Series) :
    shiftSum j (fun x => pairSum k (f x)) = pairSum k fun a b => shiftSum j fun x => f x a b :=
  shiftSum_sum _ _ _

theorem oddDeriv_pairSum (i j : ℕ) (f : ℕ → ℕ → Series) :
    oddDeriv i (pairSum j f) = pairSum j fun a b => oddDeriv i (f a b) :=
  map_sum ..

theorem pairSum_sub (j : ℕ) (f g : ℕ → ℕ → Series) :
    pairSum j (fun a b => f a b - g a b) = pairSum j f - pairSum j g :=
  Finset.sum_sub_distrib ..

end TopologicalRecursion.Local
