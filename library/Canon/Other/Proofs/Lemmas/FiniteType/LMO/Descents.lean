import Canon.Other.Proofs.FiniteType.LMO.CombTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descents and the weights of combs

How descents change when two neighbouring values are exchanged, when an element is doubled and
when a least element is inserted, and the identities between the weights of combs that follow.
-/

namespace Canon.FiniteType.LMO

open LeggedGraph

variable {k : ℕ}

open scoped Classical in
/-- Whether `i` is a descent. -/
def IsDescent (τ : Equiv.Perm (Fin k)) (i : ℕ) : Prop :=
  ∃ h : i + 1 < k, τ ⟨i + 1, h⟩ < τ ⟨i, Nat.lt_of_succ_lt h⟩

open scoped Classical in
/-- The descents, counted. -/
theorem descents_eq_count (τ : Equiv.Perm (Fin k)) : descents τ = Nat.count (IsDescent τ) k := by
  unfold descents IsDescent
  congr!

open scoped Classical in
/-- Predicates agreeing below `n` have the same count. -/
theorem count_congr {p q : ℕ → Prop} {n : ℕ} (h : ∀ i < n, (p i ↔ q i)) :
    Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih fun i hi => h i (hi.trans (Nat.lt_succ_self n)),
      if_congr (h n (Nat.lt_succ_self n)) rfl rfl]

open scoped Classical in
/-- Splitting a count at one place. -/
theorem count_split (p : ℕ → Prop) {a b n : ℕ} (h : n = a + 1 + b) :
    Nat.count p n =
      Nat.count p a + (if p a then 1 else 0) + Nat.count (fun i => p (a + 1 + i)) b := by
  rw [h, Nat.count_add, Nat.count_succ]

/-- The last place is never a descent. -/
theorem descents_lt {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) : descents τ ≤ k := by
  classical
  rw [descents_eq_count, Nat.count_succ, if_neg fun ⟨h, _⟩ => lt_irrefl _ h, add_zero]
  exact Nat.count_le _

/-- Exchanging two neighbouring values keeps the order of every other pair. -/
theorem swap_lt_iff (j : Fin k) {x y : Fin (k + 1)}
    (h : ¬(x = j.castSucc ∧ y = j.succ)) (h' : ¬(x = j.succ ∧ y = j.castSucc)) :
    Equiv.swap j.castSucc j.succ x < Equiv.swap j.castSucc j.succ y ↔ x < y := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  simp only [Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Exchanging two values that are not next to each other keeps the descents. -/
theorem descents_swap_of_not_adjacent (τ : Equiv.Perm (Fin (k + 1))) (j : Fin k)
    (h : ∀ a : Fin k, ¬(τ a.castSucc = j.castSucc ∧ τ a.succ = j.succ))
    (h' : ∀ a : Fin k, ¬(τ a.castSucc = j.succ ∧ τ a.succ = j.castSucc)) :
    descents (Equiv.swap j.castSucc j.succ * τ) = descents τ := by
  classical
  rw [descents_eq_count, descents_eq_count]
  refine count_congr fun i _ => exists_congr fun hi => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact swap_lt_iff j (fun e => h' ⟨i, by omega⟩ ⟨e.2, e.1⟩)
    fun e => h ⟨i, by omega⟩ ⟨e.2, e.1⟩

/-- Exchanging two neighbouring values that follow each other in order adds one descent. -/
theorem descents_swap_of_adjacent (τ : Equiv.Perm (Fin (k + 1))) (j a : Fin k)
    (ha : τ a.castSucc = j.castSucc) (ha' : τ a.succ = j.succ) :
    descents (Equiv.swap j.castSucc j.succ * τ) = descents τ + 1 := by
  classical
  have hk : k + 1 = a + 1 + (k - a) := by omega
  have key : ∀ i, i ≠ (a : ℕ) →
      (IsDescent (Equiv.swap j.castSucc j.succ * τ) i ↔ IsDescent τ i) := by
    refine fun i hia => exists_congr fun hi => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    refine swap_lt_iff j (fun e => ?_) fun e => hia ?_
    · have h1 : (⟨i + 1, hi⟩ : Fin (k + 1)) = a.castSucc := τ.injective (e.1.trans ha.symm)
      have h2 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (k + 1)) = a.succ :=
        τ.injective (e.2.trans ha'.symm)
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · simpa using congrArg Fin.val (τ.injective (e.2.trans ha.symm) :
        (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (k + 1)) = a.castSucc)
  have hnew : IsDescent (Equiv.swap j.castSucc j.succ * τ) a := by
    refine ⟨by omega, ?_⟩
    show Equiv.swap j.castSucc j.succ (τ a.succ) < Equiv.swap j.castSucc j.succ (τ a.castSucc)
    rw [ha, ha', Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact Fin.castSucc_lt_succ
  have hold : ¬IsDescent τ a := by
    rintro ⟨h, hlt⟩
    change τ a.succ < τ a.castSucc at hlt
    rw [ha, ha'] at hlt
    exact absurd hlt (not_lt.2 Fin.castSucc_lt_succ.le)
  rw [descents_eq_count, descents_eq_count, count_split _ hk, count_split _ hk, if_pos hnew,
    if_neg hold, count_congr (q := IsDescent τ) fun i hi => key i hi.ne,
    count_congr (p := fun i => IsDescent (Equiv.swap j.castSucc j.succ * τ) (a + 1 + i))
      fun i _ => key _ (by omega)]
  omega

/-- A permutation with the place `a` and the value `σ a` doubled. -/
def double (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) : Equiv.Perm (Fin (k + 2)) :=
  (graftEquiv a).symm.trans ((σ.sumCongr (Equiv.refl _)).trans (graftEquiv (σ a)))

/-- The values of a doubled permutation away from the new place. -/
theorem double_succAbove (σ : Equiv.Perm (Fin (k + 1))) (a j : Fin (k + 1)) :
    double σ a (a.castSucc.succAbove j) = (σ a).castSucc.succAbove (σ j) := by
  simp [double, show (graftEquiv a).symm (a.castSucc.succAbove j) = .inl j from
    (graftEquiv a).symm_apply_eq.2 rfl]

/-- The value at the new place. -/
theorem double_castSucc (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) :
    double σ a a.castSucc = (σ a).castSucc := by
  simp [double, show (graftEquiv a).symm a.castSucc = .inr 0 from
    (graftEquiv a).symm_apply_eq.2 rfl]

/-- The value after the new place. -/
theorem double_succ (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) :
    double σ a a.succ = (σ a).succ := by
  rw [← Fin.succAbove_castSucc_self a, double_succAbove, Fin.succAbove_castSucc_self]

/-- The places of the doubled permutation below and above the new one. -/
theorem double_apply_ne (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) (i : ℕ)
    (hi : i < k + 1) :
    double σ a ⟨if i < a then i else i + 1, by split_ifs <;> omega⟩ =
      (σ a).castSucc.succAbove (σ ⟨i, hi⟩) := by
  rw [← double_succAbove]
  refine congrArg _ (Fin.ext ?_)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- Doubling keeps the number of descents. -/
theorem descents_double (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) :
    descents (double σ a) = descents σ := by
  classical
  have hmono : ∀ x y, (σ a).castSucc.succAbove x < (σ a).castSucc.succAbove y ↔ x < y :=
    fun x y => (Fin.strictMono_succAbove _).lt_iff_lt
  have hnot : ¬IsDescent (double σ a) a := by
    rintro ⟨h, hlt⟩
    change double σ a a.succ < double σ a a.castSucc at hlt
    rw [double_succ, double_castSucc] at hlt
    exact absurd hlt (not_lt.2 Fin.castSucc_lt_succ.le)
  have hlt : ∀ i, i < (a : ℕ) → (IsDescent (double σ a) i ↔ IsDescent σ i) := by
    intro i hi
    have hy := double_apply_ne σ a i (by omega)
    simp only [hi, if_true] at hy
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with e | e
    · have : (⟨i + 1, by omega⟩ : Fin (k + 2)) = a.castSucc := Fin.ext e
      refine ⟨fun ⟨h, h'⟩ => ⟨by omega, ?_⟩, fun ⟨h, h'⟩ => ⟨by omega, ?_⟩⟩
      · rw [this, double_castSucc, hy] at h'
        rw [show (⟨i + 1, _⟩ : Fin (k + 1)) = a from Fin.ext e]
        by_contra hc
        rcases (not_lt.1 hc).eq_or_lt with hc | hc
        · exact hi.ne (congrArg Fin.val (σ.injective hc))
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hc)] at h'
          exact lt_asymm (Fin.castSucc_lt_castSucc_iff.1 h') hc
      · rw [show (⟨i + 1, h⟩ : Fin (k + 1)) = a from Fin.ext e] at h'
        rw [show (⟨i + 1, _⟩ : Fin (k + 2)) = a.castSucc from this, double_castSucc, hy,
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h'.le)]
        exact (Fin.castSucc_lt_castSucc_iff.2 h').trans Fin.castSucc_lt_succ
    · have hx := double_apply_ne σ a (i + 1) (by omega)
      simp only [show i + 1 < (a : ℕ) from e, if_true] at hx
      refine ⟨fun ⟨h, h'⟩ => ⟨by omega, ?_⟩, fun ⟨h, h'⟩ => ⟨by omega, ?_⟩⟩
      · rwa [hx, hy, hmono] at h'
      · rwa [hx, hy, hmono]
  have hgt : ∀ i, (IsDescent (double σ a) (a + 1 + i) ↔ IsDescent σ (a + i)) := by
    intro i
    refine ⟨fun ⟨h, h'⟩ => ⟨by omega, ?_⟩, fun ⟨h, h'⟩ => ⟨by omega, ?_⟩⟩
    all_goals
      have hy := double_apply_ne σ a (a + i) (by omega)
      have hx := double_apply_ne σ a (a + i + 1) (by omega)
      simp only [show ¬((a : ℕ) + i < a) by omega, show ¬((a : ℕ) + i + 1 < a) by omega,
        if_false] at hx hy
      simp only [show (a : ℕ) + 1 + i = a + i + 1 by omega] at *
      first
        | (rw [hx, hy, hmono] at h'; exact h')
        | (rw [hx, hy, hmono]; exact h')
  obtain ⟨b, hb⟩ : ∃ b, k + 1 = a + b := ⟨k + 1 - a, by omega⟩
  rw [descents_eq_count, descents_eq_count,
    count_split _ (show k + 2 = a + 1 + b by omega),
    if_neg hnot, count_congr hlt, count_congr (q := fun i => IsDescent σ (a + i)) fun i _ => hgt i,
    congrArg (Nat.count (IsDescent σ)) hb, Nat.count_add, add_zero]

/-- A permutation with a least value inserted at the place `a`. -/
def insertMin (a : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv' a).trans (σ.optionCongr.trans (finSuccEquiv' 0).symm)

/-- The least value is at the given place. -/
theorem insertMin_self (a : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) : insertMin a σ a = 0 := by
  simp [insertMin, finSuccEquiv'_at]

/-- The other values move up by one. -/
theorem insertMin_succAbove (a : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    insertMin a σ (a.succAbove i) = (σ i).succ := by
  simp [insertMin, finSuccEquiv'_succAbove]

/-- Permutations are least values inserted into permutations of one less. -/
theorem insertMin_bijective :
    Function.Bijective fun x : Fin (k + 1) × Equiv.Perm (Fin k) => insertMin x.1 x.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, σ⟩ ⟨b, ρ⟩ h
    simp only at h
    obtain rfl : a = b := (insertMin a σ).injective <| by
      rw [insertMin_self, h, insertMin_self]
    refine Prod.ext rfl (Equiv.ext fun i => Fin.succ_injective _ ?_)
    rw [← insertMin_succAbove a, h, insertMin_succAbove]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Inserting a least value in front keeps the descents. -/
theorem descents_insertMin_zero (σ : Equiv.Perm (Fin k)) :
    descents (insertMin 0 σ) = descents σ := by
  classical
  have h0 : ¬IsDescent (insertMin 0 σ) 0 := by
    rintro ⟨h, hlt⟩
    rw [show (⟨0, _⟩ : Fin (k + 1)) = 0 from rfl, insertMin_self] at hlt
    exact absurd hlt (Fin.not_lt_zero _)
  have hsucc : ∀ i, IsDescent (insertMin 0 σ) (0 + 1 + i) ↔ IsDescent σ i := by
    intro i
    have h : ∀ (j : ℕ) (hj : j < k),
        insertMin 0 σ ⟨j + 1, by omega⟩ = (σ ⟨j, hj⟩).succ :=
      fun j hj => by rw [← insertMin_succAbove 0 σ]; rfl
    simp only [show 0 + 1 + i = i + 1 by omega]
    refine ⟨fun ⟨hi, h'⟩ => ⟨by omega, ?_⟩, fun ⟨hi, h'⟩ => ⟨by omega, ?_⟩⟩
    · rwa [h i (by omega), h (i + 1) (by omega), Fin.succ_lt_succ_iff] at h'
    · rwa [h i (by omega), h (i + 1) hi, Fin.succ_lt_succ_iff]
  rw [descents_eq_count, descents_eq_count, count_split _ (show k + 1 = 0 + 1 + k by omega),
    if_neg h0, count_congr (q := IsDescent σ) fun i _ => hsucc i]
  simp

open scoped Classical in
/-- Inserting a least value after the place `b` adds a descent unless `b` was one. -/
theorem descents_insertMin_succ (σ : Equiv.Perm (Fin k)) (b : Fin k) :
    descents (insertMin b.succ σ) + (if IsDescent σ b then 1 else 0) = descents σ + 1 := by
  have hb : ∀ (j : ℕ) (hj : j < k),
      insertMin b.succ σ ⟨if j ≤ b then j else j + 1, by split_ifs <;> omega⟩ =
        (σ ⟨j, hj⟩).succ := fun j hj => by
    rw [← insertMin_succAbove b.succ σ]
    refine congrArg _ (Fin.ext ?_)
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  have hs : insertMin b.succ σ ⟨b + 1, by omega⟩ = 0 := insertMin_self _ _
  have hnew : IsDescent (insertMin b.succ σ) b := by
    refine ⟨by omega, ?_⟩
    have := hb b b.2
    simp only [le_refl, if_true] at this
    rw [hs, this]
    exact Fin.succ_pos _
  have hnot : ¬IsDescent (insertMin b.succ σ) (b + 1) := by
    rintro ⟨h, hlt⟩
    rw [hs] at hlt
    exact absurd hlt (Fin.not_lt_zero _)
  have hlt : ∀ i, i < (b : ℕ) → (IsDescent (insertMin b.succ σ) i ↔ IsDescent σ i) := by
    intro i hi
    refine ⟨fun ⟨h, h'⟩ => ⟨by omega, ?_⟩, fun ⟨h, h'⟩ => ⟨by omega, ?_⟩⟩
    all_goals
      have hy := hb i (by omega)
      have hx := hb (i + 1) (by omega)
      simp only [show i ≤ (b : ℕ) by omega, show i + 1 ≤ (b : ℕ) by omega, if_true] at hx hy
      first
        | (rw [hx, hy, Fin.succ_lt_succ_iff] at h'; exact h')
        | (rw [hx, hy, Fin.succ_lt_succ_iff]; exact h')
  have hgt : ∀ i,
      (IsDescent (insertMin b.succ σ) (b + 1 + 1 + i) ↔ IsDescent σ (b + 1 + i)) := by
    intro i
    refine ⟨fun ⟨h, h'⟩ => ⟨by omega, ?_⟩, fun ⟨h, h'⟩ => ⟨by omega, ?_⟩⟩
    all_goals
      have hy := hb (b + 1 + i) (by omega)
      have hx := hb (b + 1 + i + 1) (by omega)
      simp only [show ¬((b : ℕ) + 1 + i ≤ b) by omega,
        show ¬((b : ℕ) + 1 + i + 1 ≤ b) by omega,
        if_false] at hx hy
      simp only [show (b : ℕ) + 1 + 1 + i = b + 1 + i + 1 by omega] at *
      first
        | (rw [hx, hy, Fin.succ_lt_succ_iff] at h'; exact h')
        | (rw [hx, hy, Fin.succ_lt_succ_iff]; exact h')
  obtain ⟨c, hc⟩ : ∃ c, k = b + 1 + c := ⟨k - b - 1, by omega⟩
  rw [descents_eq_count, descents_eq_count,
    count_split _ (show k + 1 = (b : ℕ) + 1 + (1 + c) by omega), count_split _ hc, if_pos hnew,
    count_congr hlt, Nat.count_add, Nat.count_one, if_neg (by simpa using hnot),
    count_congr (p := fun i => IsDescent (insertMin b.succ σ) (b + 1 + (1 + i)))
      (q := fun i => IsDescent σ (b + 1 + i)) fun i _ => by
        rw [← Nat.add_assoc]; exact hgt i]
  omega

/-- Neighbouring weights of one size differ by a weight of one size less. -/
theorem combWeight_sub_succ {k d : ℕ} (h : d ≤ k) :
    combWeight (k + 1) d - combWeight (k + 1) (d + 1) = combWeight k d := by
  have h1 : ((k + 1).choose (d + 1) : ℚ) * (d + 1) = (k + 1) * k.choose d := by
    exact_mod_cast (Nat.add_one_mul_choose_eq k d).symm
  have h2 : ((k + 1).choose d : ℚ) * (k + 1 - d) = (k + 1) * k.choose d := by
    have := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq k d)
    push_cast [Nat.cast_sub (show d ≤ k + 1 by omega)] at this
    linarith
  have p1 : (0 : ℚ) < (k + 1).choose (d + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℚ) < (k + 1).choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have p3 : (0 : ℚ) < k.choose d := by exact_mod_cast Nat.choose_pos h
  simp only [combWeight, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -((k + 1).choose (d + 1) : ℚ) * h2 - ((k + 1).choose d : ℚ) * h1

/-- The weights of consecutive numbers of descents are in the ratio `-(d + 1) / (k + 1 - d)`. -/
theorem add_one_mul_combWeight {k d : ℕ} (h : d ≤ k) :
    ((d : ℚ) + 1) * combWeight (k + 1) d +
      ((k : ℚ) + 1 - d) * combWeight (k + 1) (d + 1) = 0 := by
  have h1 : ((k + 1).choose (d + 1) : ℚ) * (d + 1) = (k + 1).choose d * (k + 1 - d) := by
    have := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (k + 1) d)
    push_cast [Nat.cast_sub (show d ≤ k + 1 by omega)] at this
    exact this
  have p1 : (0 : ℚ) < (k + 1).choose (d + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℚ) < (k + 1).choose d := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [combWeight, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination (-1 : ℚ) ^ d * h1

/-- The weights summed over all permutations, with those fixing the first value counted twice,
give the sum one size down. -/
theorem sum_combWeight (k : ℕ) :
    ∑ τ : Equiv.Perm (Fin (k + 1)), combWeight (k + 1) (descents τ) +
        ∑ σ : Equiv.Perm (Fin k), combWeight (k + 1) (descents (insertMin 0 σ)) =
      ∑ σ : Equiv.Perm (Fin k), combWeight k (descents σ) := by
  classical
  rw [← (insertMin_bijective (k := k)).sum_comp fun τ => combWeight (k + 1) (descents τ),
    Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set d := descents σ with hd
  have hdk : d ≤ k := by rw [hd, descents_eq_count]; exact Nat.count_le _
  have hcount : (Finset.univ.filter fun b : Fin k => IsDescent σ b).card = d := by
    rw [hd, descents_eq_count, Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun b _ => (b : ℕ)) (fun b hb => by simpa using hb)
      (fun a _ b _ e => Fin.ext e) fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨⟨i, hi.1⟩, by simpa using hi.2, rfl⟩
  have hsum : ∑ b : Fin k, combWeight (k + 1) (descents (insertMin b.succ σ)) =
      d * combWeight (k + 1) d + (k - d : ℚ) * combWeight (k + 1) (d + 1) := by
    have hterm : ∀ b : Fin k, combWeight (k + 1) (descents (insertMin b.succ σ)) =
        if IsDescent σ b then combWeight (k + 1) d else combWeight (k + 1) (d + 1) := fun b => by
      have := descents_insertMin_succ σ b
      split_ifs with hb <;> simp only [hb, if_true, if_false] at this <;>
        congr 1 <;> omega
    simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [hcount, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      hcount, Finset.card_univ, Fintype.card_fin, Nat.cast_sub hdk]
  rw [Fin.sum_univ_succ, hsum, descents_insertMin_zero, ← hd]
  linear_combination add_one_mul_combWeight hdk + combWeight_sub_succ hdk

/-- Reversing both places and values keeps the descents. -/
theorem descents_rev_mul_mul_rev (τ : Equiv.Perm (Fin k)) :
    descents (Fin.revPerm * τ * Fin.revPerm) = descents τ := by
  classical
  have key : ∀ (n : ℕ) (p q : ℕ → Prop), (∀ i < n, (q i ↔ p (n - 1 - i))) →
      Nat.count q n = Nat.count p n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro p q h
      rw [Nat.count_succ, Nat.count_succ', ih (fun i => p (i + 1)) q fun i hi => by
        rw [h i (by omega), show n + 1 - 1 - i = n - 1 - i + 1 by omega]]
      rw [if_congr ((h n (by omega)).trans (by rw [show n + 1 - 1 - n = 0 by omega])) rfl rfl]
  rcases k with _ | k
  · simp [descents_eq_count]
  rw [descents_eq_count, descents_eq_count, Nat.count_succ, Nat.count_succ (p := IsDescent τ),
    if_neg (by rintro ⟨h, -⟩; omega), if_neg (by rintro ⟨h, -⟩; omega)]
  refine congrArg (· + 0) (key k _ _ fun i hi => ?_)
  simp only [IsDescent, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  refine ⟨fun ⟨h, h'⟩ => ⟨by omega, ?_⟩, fun ⟨h, h'⟩ => ⟨by omega, ?_⟩⟩
  · convert! h' using 2 <;> ext <;> simp [Fin.val_rev] <;> omega
  · convert! h' using 2 <;> ext <;> simp [Fin.val_rev] <;> omega

end Canon.FiniteType.LMO
