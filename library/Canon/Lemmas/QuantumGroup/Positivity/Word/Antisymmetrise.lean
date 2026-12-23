/-
Antisymmetrisation by a cascade of exchanges of neighbours.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin

/-!
# Antisymmetrisation by a cascade of exchanges of neighbours

The divided difference at two neighbouring positions is the sum over the two ways to fill them,
each divided by the difference of the values there.  A round of them carries any of the first
entries to a given position, and the rounds of decreasing length together antisymmetrise and
divide by the product of the differences.

## Main definitions and results

* `QuantumGroup.PositivityRoute.Cascade.step`, `roundOp`, `cascade`
* `QuantumGroup.PositivityRoute.Cascade.cascade_apply`
-/

open Finset

namespace QuantumGroup.PositivityRoute.Cascade

variable {n : ℕ} {κ K : Type*} [Field K] (v : κ → K)

/-- The divided difference at two positions. -/
def step (a b : Fin n) (G : (Fin n → κ) → K) (z : Fin n → κ) : K :=
  (G z - G (z ∘ Equiv.swap a b)) / (v (z a) - v (z b))

/-- The round of exchanges that ends at the position `m`. -/
def roundOp : ∀ m, m < n → ((Fin n → κ) → K) → (Fin n → κ) → K
  | 0, _, G => G
  | m + 1, h, G => roundOp m (Nat.lt_of_succ_lt h) (step v ⟨m, Nat.lt_of_succ_lt h⟩ ⟨m + 1, h⟩ G)

/-- The rounds on the first `m` positions, the longest first. -/
def cascade : ∀ m, m ≤ n → ((Fin n → κ) → K) → (Fin n → κ) → K
  | 0, _, F => F
  | m + 1, h, F => roundOp v m h (cascade m (Nat.le_of_succ_le h) F)

/-- The permutations of the first `m` positions. -/
def perms (n m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ i : Fin n, m ≤ i → σ i = i

/-- The product of the differences among the first `m` positions. -/
def delta (m : ℕ) (z : Fin n → κ) : K :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, if (j : ℕ) < m then v (z i) - v (z j) else 1

theorem mem_perms {m : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ perms n m ↔ ∀ i : Fin n, m ≤ i → σ i = i := by simp [perms]

theorem lt_of_mem_perms {m : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ perms n m) {i : Fin n}
    (hi : (i : ℕ) < m) : (σ i : ℕ) < m := by
  by_contra h
  have := σ.injective (mem_perms.1 hσ (σ i) (not_lt.1 h))
  omega

theorem swap_mem_perms {m : ℕ} {a b : Fin n} (ha : (a : ℕ) < m) (hb : (b : ℕ) < m) :
    Equiv.swap a b ∈ perms n m :=
  mem_perms.2 fun i hi => Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)

theorem mul_mem_perms {m : ℕ} {σ τ : Equiv.Perm (Fin n)} (hσ : σ ∈ perms n m)
    (hτ : τ ∈ perms n m) : σ * τ ∈ perms n m :=
  mem_perms.2 fun i hi => by
    rw [Equiv.Perm.mul_apply, mem_perms.1 hτ i hi, mem_perms.1 hσ i hi]

theorem delta_comp {m : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ perms n m) (z : Fin n → κ) :
    delta v m (z ∘ σ) = Equiv.Perm.sign σ * delta v m z := by
  let f : Fin n → Fin n → K := fun i j =>
    if (i : ℕ) < m ∧ (j : ℕ) < m then v (z i) - v (z j) else
      if i < j then 1 else if j < i then -1 else 0
  have hf : ∀ i j, f i j = -f j i := by
    intro i j
    simp only [f, and_comm (a := (j : ℕ) < m)]
    split_ifs with h1 h2 h3 h4 <;> simp_all [lt_asymm]
  have := σ.prod_Ioi_comp_eq_sign_mul_prod hf
  convert this using 2
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    rw [mem_Ioi] at hj
    simp only [Function.comp_apply, f]
    by_cases hjm : (j : ℕ) < m
    · rw [if_pos hjm, if_pos ⟨lt_of_mem_perms hσ (lt_trans (Fin.lt_def.1 hj) hjm),
        lt_of_mem_perms hσ hjm⟩]
    · have hj' := mem_perms.1 hσ j (not_lt.1 hjm)
      rw [if_neg hjm, hj', if_neg (fun h => hjm h.2), if_pos]
      by_cases him : (i : ℕ) < m
      · exact Fin.lt_def.2 ((lt_of_mem_perms hσ him).trans_le (not_lt.1 hjm))
      · rwa [mem_perms.1 hσ i (not_lt.1 him)]
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    rw [mem_Ioi] at hj
    simp only [f]
    by_cases hjm : (j : ℕ) < m
    · rw [if_pos hjm, if_pos ⟨lt_trans (Fin.lt_def.1 hj) hjm, hjm⟩]
    · rw [if_neg hjm, if_neg (fun h => hjm h.2), if_pos hj]

theorem delta_succ {m : ℕ} (hm : m < n) (z : Fin n → κ) :
    delta v (m + 1) z = delta v m z * ∏ i ∈ Iio ⟨m, hm⟩, (v (z i) - v (z ⟨m, hm⟩)) := by
  simp only [delta]
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => i < ⟨m, hm⟩),
    ← prod_filter_mul_prod_filter_not univ (fun i : Fin n => i < ⟨m, hm⟩)
      (f := fun i => ∏ j ∈ Ioi i, if (j : ℕ) < m then v (z i) - v (z j) else 1),
    filter_gt_eq_Iio]
  have h1 : ∀ i ∈ Iio (⟨m, hm⟩ : Fin n),
      (∏ j ∈ Ioi i, if (j : ℕ) < m + 1 then v (z i) - v (z j) else 1) =
        (∏ j ∈ Ioi i, if (j : ℕ) < m then v (z i) - v (z j) else 1) *
          (v (z i) - v (z ⟨m, hm⟩)) := by
    intro i hi
    have hmem : (⟨m, hm⟩ : Fin n) ∈ Ioi i := mem_Ioi.2 (mem_Iio.1 hi)
    rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem, if_pos (Nat.lt_succ_self m),
      if_neg (lt_irrefl m), one_mul, mul_comm]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hjm : (j : ℕ) ≠ m := fun h => (mem_erase.1 hj).1 (Fin.ext h)
    exact if_congr (by omega) rfl rfl
  have h2 : ∀ k, k = m ∨ k = m + 1 → ∀ i ∈ univ.filter (fun i : Fin n => ¬i < ⟨m, hm⟩),
      (∏ j ∈ Ioi i, if (j : ℕ) < k then v (z i) - v (z j) else 1) = 1 := by
    intro k hk i hi
    refine prod_eq_one fun j hj => if_neg ?_
    have hij : (i : ℕ) < j := Fin.lt_def.1 (mem_Ioi.1 hj)
    have him : m ≤ i := not_lt.1 fun h => (mem_filter.1 hi).2 (Fin.lt_def.2 h)
    omega
  rw [prod_congr rfl h1, prod_eq_one (h2 _ (Or.inr rfl)), prod_eq_one (h2 _ (Or.inl rfl)),
    mul_one, mul_one, prod_mul_distrib]

theorem step_congr {a b : Fin n} {G G' : (Fin n → κ) → K} {z : Fin n → κ}
    (hz : Function.Injective (v ∘ z))
    (h : ∀ y, Function.Injective (v ∘ y) → G y = G' y) :
    step v a b G z = step v a b G' z := by
  rw [step, step, h z hz, h (z ∘ Equiv.swap a b) (hz.comp (Equiv.swap a b).injective)]

theorem roundOp_congr {m : ℕ} (hm : m < n) :
    ∀ {G G' : (Fin n → κ) → K}, (∀ y, Function.Injective (v ∘ y) → G y = G' y) →
      ∀ z, Function.Injective (v ∘ z) → roundOp v m hm G z = roundOp v m hm G' z := by
  induction m with
  | zero => exact fun h z hz => h z hz
  | succ m ih => exact fun h z hz => ih _ (fun y hy => step_congr v hy h) z hz

/-- A round carries each of the first entries to its last position. -/
theorem roundOp_apply (m : ℕ) (hm : m < n) :
    ∀ Φ : (Fin n → κ) → K,
      (∀ z a b, (a : Fin n) < ⟨m, hm⟩ → (b : Fin n) < ⟨m, hm⟩ →
        Φ (z ∘ Equiv.swap a b) = Φ z) →
      ∀ z, Function.Injective (v ∘ z) →
        roundOp v m hm (fun y => Φ y * ∏ i ∈ Iio ⟨m, hm⟩, (v (y i) - v (y ⟨m, hm⟩))) z =
          ∑ c ∈ Iic ⟨m, hm⟩, Φ (z ∘ Equiv.swap c ⟨m, hm⟩) := by
  induction m with
  | zero =>
    intro Φ _ z _
    have h0 : Iio (⟨0, hm⟩ : Fin n) = ∅ := by ext i; simp [Fin.lt_def]
    have h1 : Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by ext i; simp [Fin.le_def, Fin.ext_iff]
    simp [roundOp, h0, h1]
  | succ m ih =>
    intro Φ hΦ z hz
    let a : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    let b : Fin n := ⟨m + 1, hm⟩
    have hab : a < b := Fin.lt_def.2 (Nat.lt_succ_self m)
    have hIio : Iio b = insert a (Iio a) := by
      ext i
      have ha : (a : ℕ) = m := rfl
      have hb : (b : ℕ) = m + 1 := rfl
      simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff, ha, hb]
      omega
    have hIic : Iic b = insert b (Iic a) := by
      ext i; simp [a, b, Fin.le_def, Fin.ext_iff]; omega
    have hfix : ∀ i, i < a → Equiv.swap a b i = i := fun i hi =>
      Equiv.swap_apply_of_ne_of_ne hi.ne (hi.trans hab).ne
    let Φ' : (Fin n → κ) → K := fun y => Φ (y ∘ Equiv.swap a b) + Φ y *
      ((∏ i ∈ Iio a, (v (y i) - v (y b))) / ∏ i ∈ Iio a, (v (y i) - v (y a)))
    have hΦ' : ∀ y c d, c < a → d < a → Φ' (y ∘ Equiv.swap c d) = Φ' y := by
      intro y c d hc hd
      have hswap : Equiv.swap c d * Equiv.swap a b = Equiv.swap a b * Equiv.swap c d := by
        rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_of_ne_of_ne hc.ne' hd.ne',
          Equiv.swap_apply_of_ne_of_ne (hc.trans hab).ne' (hd.trans hab).ne']
      have hperm : ∀ f : Fin n → K, ∏ i ∈ Iio a, f (Equiv.swap c d i) = ∏ i ∈ Iio a, f i :=
        fun f => prod_equiv (Equiv.swap c d) (fun i => by
          simp only [mem_Iio, Equiv.swap_apply_def]
          split_ifs <;> simp_all) fun i _ => rfl
      simp only [Φ']
      congr 1
      · rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, hswap, Equiv.Perm.coe_mul,
          ← Function.comp_assoc]
        exact hΦ _ c d (hc.trans hab) (hd.trans hab)
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hc.ne' hd.ne',
          Equiv.swap_apply_of_ne_of_ne (hc.trans hab).ne' (hd.trans hab).ne']
        rw [hΦ y c d (hc.trans hab) (hd.trans hab), hperm fun i => v (y i) - v (y b),
          hperm fun i => v (y i) - v (y a)]
    have hstep : ∀ y, Function.Injective (v ∘ y) →
        step v a b (fun y => Φ y * ∏ i ∈ Iio b, (v (y i) - v (y b))) y =
          Φ' y * ∏ i ∈ Iio a, (v (y i) - v (y a)) := by
      intro y hy
      have hne : ∀ i, i ≠ a → v (y i) - v (y a) ≠ 0 := fun i hi =>
        sub_ne_zero.2 fun h => hi (hy h)
      have hP : ∏ i ∈ Iio a, (v (y i) - v (y a)) ≠ 0 :=
        prod_ne_zero_iff.2 fun i hi => hne i (mem_Iio.1 hi).ne
      have hba : v (y a) - v (y b) ≠ 0 := sub_ne_zero.2 fun h => hab.ne (hy h)
      have hs : ∏ i ∈ Iio a, (v (y (Equiv.swap a b i)) - v (y a)) =
          ∏ i ∈ Iio a, (v (y i) - v (y a)) :=
        prod_congr rfl fun i hi => by rw [hfix i (mem_Iio.1 hi)]
      simp only [step, Φ', hIio, prod_insert (fun h => lt_irrefl a (mem_Iio.1 h)),
        Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hs]
      field_simp
      ring
    show roundOp v m _ (step v a b fun y => Φ y * ∏ i ∈ Iio b, (v (y i) - v (y b))) z = _
    rw [roundOp_congr v _ hstep z hz, ih _ Φ' hΦ' z hz]
    change ∑ c ∈ Iic a, Φ' (z ∘ Equiv.swap c a) = ∑ c ∈ Iic b, Φ (z ∘ Equiv.swap c b)
    rw [hIic, sum_insert (fun h => (not_le.2 hab) (mem_Iic.1 h)), Equiv.swap_self]
    simp only [Φ', sum_add_distrib, Equiv.coe_refl, Function.comp_id]
    rw [add_comm]
    congr 1
    · -- the terms that keep the entry at `b`: Lagrange interpolation of `1`
      have hinv : ∀ c ∈ Iic a, Φ (z ∘ Equiv.swap c a) = Φ z := fun c hc =>
        hΦ z c a ((mem_Iic.1 hc).trans_lt hab) hab
      rw [sum_congr rfl fun c hc => by rw [hinv c hc], ← mul_sum]
      convert mul_one (Φ z)
      have h := congrArg (Polynomial.eval (v (z b)))
        (Lagrange.sum_basis (hz.injOn (s := (Iic a : Set (Fin n)))) ⟨a, mem_Iic.2 le_rfl⟩)
      rw [Polynomial.eval_one, Polynomial.eval_finsetSum] at h
      rw [← h]
      refine sum_congr rfl fun c hc => ?_
      have hc' := mem_Iic.1 hc
      have hsb : Equiv.swap c a b = b :=
        Equiv.swap_apply_of_ne_of_ne (hc'.trans_lt hab).ne' hab.ne'
      have hre : ∀ f : Fin n → K,
          ∏ i ∈ Iio a, f (Equiv.swap c a i) = ∏ i ∈ (Iic a).erase c, f i :=
        fun f => prod_equiv (Equiv.swap c a) (fun i => by
          simp only [mem_erase, mem_Iic, mem_Iio, Equiv.swap_apply_def, Fin.lt_def, Fin.le_def,
            Ne, Fin.ext_iff] at hc' ⊢
          split_ifs <;> simp_all <;> omega) fun i _ => rfl
      simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Function.comp_apply, hsb,
        Equiv.swap_apply_right]
      rw [hre fun i => v (z i) - v (z b), hre fun i => v (z i) - v (z c), ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul, ← neg_sub (v (z c)) (v (z i)), ← neg_sub (v (z b)) (v (z i)), inv_neg,
        neg_mul_neg]
    · -- the terms that carry an entry to `b`
      refine sum_congr rfl fun c hc => ?_
      have hc' := mem_Iic.1 hc
      rcases eq_or_ne c a with rfl | hca
      · rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      · have : Equiv.swap c a * Equiv.swap a b = Equiv.swap c b * Equiv.swap c a := by
          rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (hc'.trans_lt hab).ne' hab.ne']
        rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, this, Equiv.Perm.coe_mul,
          ← Function.comp_assoc]
        exact hΦ _ c a (hc'.trans_lt hab) hab

/-- The permutations of `m + 1` positions by the entry carried to the last one. -/
theorem sum_perms_succ {m : ℕ} (hm : m < n) (f : Equiv.Perm (Fin n) → K) :
    ∑ σ ∈ perms n (m + 1), f σ =
      ∑ c ∈ Iic (⟨m, hm⟩ : Fin n), ∑ π ∈ perms n m, f (Equiv.swap c ⟨m, hm⟩ * π) := by
  let M : Fin n := ⟨m, hm⟩
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => Equiv.swap p.1 M * p.2)
    (fun σ _ => (σ M, Equiv.swap (σ M) M * σ)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨c, π⟩ hp
    rw [mem_product] at hp
    refine mul_mem_perms (swap_mem_perms (Nat.lt_succ_of_le (Fin.le_def.1 (mem_Iic.1 hp.1)))
      (Nat.lt_succ_self m)) (mem_perms.2 fun i hi => mem_perms.1 hp.2 i (Nat.le_of_succ_le hi))
  · intro σ hσ
    have hlt : (σ M : ℕ) < m + 1 := lt_of_mem_perms hσ (Nat.lt_succ_self m)
    refine mem_product.2 ⟨mem_Iic.2 (Fin.le_def.2 (Nat.lt_succ_iff.1 hlt)),
      mem_perms.2 fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h | h
    · rw [Equiv.Perm.mul_apply, mem_perms.1 hσ i h, Equiv.swap_apply_of_ne_of_ne]
      · intro e; subst e; omega
      · intro e; subst e; exact lt_irrefl _ h
    · obtain rfl : i = M := Fin.ext h.symm
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · rintro ⟨c, π⟩ hp
    have h : π M = M := mem_perms.1 (mem_product.1 hp).2 M le_rfl
    simp only [Equiv.Perm.mul_apply, h, Equiv.swap_apply_right,
      ← mul_assoc, Equiv.swap_mul_self, one_mul]
  · intro σ _
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem swap_sum_perms {m : ℕ} {a b : Fin n} (ha : (a : ℕ) < m) (hb : (b : ℕ) < m) (hab : a ≠ b)
    (F : (Fin n → κ) → K) (z : Fin n → κ) :
    ∑ σ ∈ perms n m, ((Equiv.Perm.sign σ : ℤ) : K) * F ((z ∘ Equiv.swap a b) ∘ σ) =
      -∑ σ ∈ perms n m, ((Equiv.Perm.sign σ : ℤ) : K) * F (z ∘ σ) := by
  rw [← sum_neg_distrib]
  refine sum_nbij' (Equiv.swap a b * ·) (Equiv.swap a b * ·) (fun σ hσ =>
    mul_mem_perms (swap_mem_perms ha hb) hσ) (fun σ hσ => mul_mem_perms (swap_mem_perms ha hb) hσ)
    (fun σ _ => by simp [← mul_assoc]) (fun σ _ => by simp [← mul_assoc]) fun σ _ => ?_
  simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Function.comp_assoc]

/-- The cascade antisymmetrises and divides by the product of the differences. -/
theorem cascade_apply : ∀ (m : ℕ) (hm : m ≤ n) (F : (Fin n → κ) → K) (z : Fin n → κ),
    Function.Injective (v ∘ z) → cascade v m hm F z =
      (∑ σ ∈ perms n m, ((Equiv.Perm.sign σ : ℤ) : K) * F (z ∘ σ)) / delta v m z := by
  intro m
  induction m with
  | zero =>
    intro hm F z _
    have h : perms n 0 = {1} := by ext σ; simp [mem_perms, Equiv.Perm.ext_iff]
    simp [cascade, h, delta]
  | succ m ih =>
    intro hm F z hz
    let M : Fin n := ⟨m, hm⟩
    let A : (Fin n → κ) → K :=
      fun y => ∑ σ ∈ perms n m, ((Equiv.Perm.sign σ : ℤ) : K) * F (y ∘ σ)
    let Φ : (Fin n → κ) → K := fun y => A y / delta v (m + 1) y
    have hΦ : ∀ y c d, c < M → d < M → Φ (y ∘ Equiv.swap c d) = Φ y := by
      intro y c d hc hd
      rcases eq_or_ne c d with rfl | hcd
      · rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      · have hc' : (c : ℕ) < m := Fin.lt_def.1 hc
        have hd' : (d : ℕ) < m := Fin.lt_def.1 hd
        simp only [Φ, A]
        rw [swap_sum_perms hc' hd' hcd, delta_comp v (swap_mem_perms (Nat.lt_succ_of_lt hc')
          (Nat.lt_succ_of_lt hd')), Equiv.Perm.sign_swap hcd]
        simp [neg_div_neg_eq]
    show roundOp v m hm (cascade v m _ F) z = _
    rw [roundOp_congr v hm (G' := fun y => Φ y * ∏ i ∈ Iio M, (v (y i) - v (y M)))
      (fun y hy => ?_) z hz, roundOp_apply v m hm Φ hΦ z hz, sum_perms_succ hm, Finset.sum_div]
    · refine sum_congr rfl fun c hc => ?_
      have hmem : Equiv.swap c (⟨m, hm⟩ : Fin n) ∈ perms n (m + 1) :=
        swap_mem_perms (Nat.lt_succ_of_le (Fin.le_def.1 (mem_Iic.1 hc))) (Nat.lt_succ_self m)
      simp only [Φ, A]
      rw [delta_comp v hmem, Finset.sum_div, Finset.sum_div]
      refine sum_congr rfl fun π _ => ?_
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Function.comp_assoc,
        ← Equiv.Perm.coe_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap c (⟨m, hm⟩ : Fin n))) with h | h <;>
        simp [h, neg_div, div_neg]
    · have hne : ∏ i ∈ Iio M, (v (y i) - v (y M)) ≠ 0 := prod_ne_zero_iff.2 fun i hi =>
        sub_ne_zero.2 fun h => (mem_Iio.1 hi).ne (hy h)
      rw [ih _ F y hy]
      simp only [Φ, A, M, delta_succ v hm] at hne ⊢
      field_simp

end QuantumGroup.PositivityRoute.Cascade
