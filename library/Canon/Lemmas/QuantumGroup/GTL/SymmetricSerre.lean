/-
Symmetrised Serre expressions under derivations that shift the currents.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Symmetrised Serre expressions

If elements `H` shift two families of currents by commutators, a symmetrised Serre expression
that vanishes at the indices `(0, …, 0; l)` for all `l` vanishes at all indices.
-/

noncomputable section

open Finset

namespace QuantumGroup.GTL

variable {A : Type*} [Ring A]

/-- The commutator with an element on a product. -/
theorem commutator_prod_ofFn (h : A) {m : ℕ} (f : Fin m → A) :
    h * (List.ofFn f).prod - (List.ofFn f).prod * h =
      ∑ p, (List.ofFn (Function.update f p (h * f p - f p * h))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (List.ofFn (Function.update f 0 (h * f 0 - f 0 * h))).prod =
        (h * f 0 - f 0 * h) * (List.ofFn fun p : Fin m => f p.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons, Function.update_self]
      simp
    have hs : ∀ q : Fin m,
        (List.ofFn (Function.update f q.succ (h * f q.succ - f q.succ * h))).prod =
          f 0 * (List.ofFn (Function.update (fun p : Fin m => f p.succ) q
            (h * f q.succ - f q.succ * h))).prod := by
      intro q
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero q).symm]
      congr 2
      exact congrArg _ (Function.update_comp_eq_of_injective f (Fin.succ_injective _) q _)
    rw [h0]
    simp only [hs]
    rw [← mul_sum, ← ih, List.ofFn_succ, List.prod_cons]
    noncomm_ring

/-- A prefix of a product as a full product. -/
theorem prod_take_ofFn {m : ℕ} (f : Fin m → A) (t : ℕ) :
    ((List.ofFn f).take t).prod = (List.ofFn fun p => if (p : ℕ) < t then f p else 1).prod := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ t => simp [List.ofFn_succ, ih]

/-- A suffix of a product as a full product. -/
theorem prod_drop_ofFn {m : ℕ} (f : Fin m → A) (t : ℕ) :
    ((List.ofFn f).drop t).prod = (List.ofFn fun p => if (p : ℕ) < t then 1 else f p).prod := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ t => simp [List.ofFn_succ, ih]

/-- The word `f_1 ⋯ f_t y f_{t+1} ⋯ f_m`. -/
def serreWord {m : ℕ} (t : ℕ) (f : Fin m → A) (y : A) : A :=
  ((List.ofFn f).take t).prod * y * ((List.ofFn f).drop t).prod

/-- The commutator with an element on a word. -/
theorem commutator_serreWord (h : A) {m : ℕ} (t : ℕ) (f : Fin m → A) (y : A) :
    h * serreWord t f y - serreWord t f y * h =
      (∑ p, serreWord t (Function.update f p (h * f p - f p * h)) y) +
        serreWord t f (h * y - y * h) := by
  have hz : ∀ (g : Fin m → A) (p : Fin m), g p = 1 →
      (List.ofFn (Function.update g p (h * g p - g p * h))).prod = 0 := fun g p hg => by
    rw [hg, mul_one, one_mul, sub_self]
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨p, by simp⟩)
  set T : (Fin m → A) → A := fun g => (List.ofFn fun p => if (p : ℕ) < t then g p else 1).prod
  set D : (Fin m → A) → A := fun g => (List.ofFn fun p => if (p : ℕ) < t then 1 else g p).prod
  have hw : ∀ g z, serreWord t g z = T g * z * D g := fun g z => by
    rw [serreWord, prod_take_ofFn, prod_drop_ofFn]
  have hp : ∀ p, serreWord t (Function.update f p (h * f p - f p * h)) y =
      (if (p : ℕ) < t then T (Function.update f p (h * f p - f p * h)) else 0) * y * D f +
        T f * y * (if (p : ℕ) < t then 0 else D (Function.update f p (h * f p - f p * h))) := by
    intro p
    rw [hw]
    by_cases hlt : (p : ℕ) < t
    · simp only [if_pos hlt, mul_zero, add_zero]
      rw [show D (Function.update f p (h * f p - f p * h)) = D f from
        congrArg List.prod (List.ofFn_inj.2 (funext fun q => by
          rcases eq_or_ne q p with rfl | hne <;> simp [*]))]
    · simp only [if_neg hlt, zero_mul, zero_add]
      rw [show T (Function.update f p (h * f p - f p * h)) = T f from
        congrArg List.prod (List.ofFn_inj.2 (funext fun q => by
          rcases eq_or_ne q p with rfl | hne <;> simp [*]))]
  have hT : h * T f - T f * h =
      ∑ p : Fin m, if (p : ℕ) < t then T (Function.update f p (h * f p - f p * h)) else 0 := by
    rw [commutator_prod_ofFn]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hlt
    · refine congrArg _ (List.ofFn_inj.2 (funext fun q => ?_))
      rcases eq_or_ne q p with rfl | hne
      · simp [hlt]
      · simp [Function.update_of_ne hne]
    · simpa [hlt] using hz (fun q : Fin m => if (q : ℕ) < t then f q else 1) p (if_neg hlt)
  have hD : h * D f - D f * h =
      ∑ p : Fin m, if (p : ℕ) < t then 0 else D (Function.update f p (h * f p - f p * h)) := by
    rw [commutator_prod_ofFn]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hlt
    · simpa [hlt] using hz (fun q : Fin m => if (q : ℕ) < t then 1 else f q) p (if_pos hlt)
    · refine congrArg _ (List.ofFn_inj.2 (funext fun q => ?_))
      rcases eq_or_ne q p with rfl | hne
      · simp [hlt]
      · simp [Function.update_of_ne hne]
  simp only [hp, sum_add_distrib, ← sum_mul, ← mul_sum, ← hT, ← hD, hw]
  noncomm_ring

variable [Algebra ℂ A]

/-- A word is homogeneous in each letter. -/
theorem serreWord_update_smul {m : ℕ} (t : ℕ) (f : Fin m → A) (y : A) (p : Fin m) (c : ℂ)
    (x : A) :
    serreWord t (Function.update f p (c • x)) y = c • serreWord t (Function.update f p x) y := by
  simp only [serreWord, prod_take_ofFn, prod_drop_ofFn]
  by_cases hlt : (p : ℕ) < t
  · have e1 : ∀ z, (fun q : Fin m => if (q : ℕ) < t then Function.update f p z q else 1) =
        Function.update (fun q : Fin m => if (q : ℕ) < t then f q else 1) p z := fun z => by
      funext q
      rcases eq_or_ne q p with rfl | hne <;> simp [*]
    have e2 : ∀ z, (fun q : Fin m => if (q : ℕ) < t then (1 : A) else Function.update f p z q) =
        fun q : Fin m => if (q : ℕ) < t then 1 else f q := fun z => by
      funext q
      rcases eq_or_ne q p with rfl | hne <;> simp [*]
    simp only [e1, e2, ← MultilinearMap.mkPiAlgebraFin_apply (R := ℂ),
      MultilinearMap.map_update_smul, smul_mul_assoc]
  · have e1 : ∀ z, (fun q : Fin m => if (q : ℕ) < t then Function.update f p z q else 1) =
        fun q : Fin m => if (q : ℕ) < t then f q else 1 := fun z => by
      funext q
      rcases eq_or_ne q p with rfl | hne <;> simp [*]
    have e2 : ∀ z, (fun q : Fin m => if (q : ℕ) < t then (1 : A) else Function.update f p z q) =
        Function.update (fun q : Fin m => if (q : ℕ) < t then 1 else f q) p z := fun z => by
      funext q
      rcases eq_or_ne q p with rfl | hne <;> simp [*]
    simp only [e1, e2, ← MultilinearMap.mkPiAlgebraFin_apply (R := ℂ),
      MultilinearMap.map_update_smul, mul_smul_comm]

/-- **A symmetrised expression vanishes at all indices if it does at zero.** -/
theorem symmetrised_serre_eq_zero {m : ℕ} (coef : ℕ → ℂ) {X Y : ℤ → A} {H : ℤ → A}
    {c c' : ℤ → ℂ} (hX : ∀ s, s ≠ 0 → ∀ l, H s * X l - X l * H s = c s • X (l + s))
    (hY : ∀ s, s ≠ 0 → ∀ l, H s * Y l - Y l * H s = c' s • Y (l + s))
    (hc : ∀ s, s ≠ 0 → c s ≠ 0)
    (h0 : ∀ l, ∑ t ∈ range (m + 1), coef t • serreWord t (fun _ : Fin m => X 0) (Y l) = 0)
    (r : Fin m → ℤ) (l : ℤ) :
    ∑ π : Equiv.Perm (Fin m), ∑ t ∈ range (m + 1),
      coef t • serreWord t (fun p => X (r (π p))) (Y l) = 0 := by
  set W : (Fin m → ℤ) → ℤ → A := fun r l => ∑ π : Equiv.Perm (Fin m), ∑ t ∈ range (m + 1),
    coef t • serreWord t (fun p => X (r (π p))) (Y l) with hW
  have hsymm : ∀ (σ : Equiv.Perm (Fin m)) r l, W (r ∘ σ) l = W r l := fun σ r l =>
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => by simp
  have hder : ∀ s, s ≠ 0 → ∀ r l, H s * W r l - W r l * H s =
      c s • (∑ p, W (Function.update r p (r p + s)) l) + c' s • W r (l + s) := by
    intro s hs r l
    simp only [hW, mul_sum, sum_mul, ← sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      commutator_serreWord, hX s hs, hY s hs, serreWord_update_smul, smul_sum, smul_add,
      sum_add_distrib, smul_smul]
    congr 1
    · conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun π _ => ?_
      rw [sum_comm]
      refine Fintype.sum_equiv π _ _ fun p => sum_congr rfl fun t _ => ?_
      rw [mul_comm]
      congr 2
      funext q
      rcases eq_or_ne q p with rfl | hne <;> simp [*, π.injective.ne_iff]
    · refine sum_congr rfl fun π _ => sum_congr rfl fun t _ => ?_
      have : serreWord t (fun p => X (r (π p))) (c' s • Y (l + s)) =
          c' s • serreWord t (fun p => X (r (π p))) (Y (l + s)) := by
        simp only [serreWord, mul_smul_comm, smul_mul_assoc]
      rw [this, smul_smul, mul_comm]
  suffices ∀ (n : ℕ) r l, (univ.filter fun p : Fin m => r p ≠ 0).card ≤ n → W r l = 0 from
    this _ r l le_rfl
  intro n
  induction n with
  | zero =>
    intro r l hr
    have : r = 0 := funext fun p => by_contra fun hp =>
      notMem_empty p (card_eq_zero.1 (Nat.le_zero.1 hr) ▸ mem_filter.2 ⟨mem_univ p, hp⟩)
    simp [hW, this, h0]
  | succ n ih =>
    intro r l hr
    by_cases hle : (univ.filter fun p : Fin m => r p ≠ 0).card ≤ n
    · exact ih r l hle
    obtain ⟨p₀, hp₀⟩ : (univ.filter fun p : Fin m => r p ≠ 0).Nonempty :=
      card_pos.1 (by omega)
    set s := r p₀
    have hs : s ≠ 0 := (mem_filter.1 hp₀).2
    set v := Function.update r p₀ 0 with hv
    have hsupp : (univ.filter fun p => v p ≠ 0) = (univ.filter fun p => r p ≠ 0).erase p₀ := by
      ext p
      rcases eq_or_ne p p₀ with rfl | hne <;> simp [v, *]
    have hcard : (univ.filter fun p => v p ≠ 0).card ≤ n := by
      rw [hsupp, card_erase_of_mem hp₀]
      omega
    have key := hder s hs v l
    rw [ih v l hcard, ih v _ hcard, mul_zero, zero_mul, sub_self, smul_zero, add_zero,
      ← sum_filter_add_sum_filter_not univ (fun p => v p ≠ 0)] at key
    rw [sum_eq_zero fun p hp => ih _ l (le_trans (card_le_card fun q hq => ?_) hcard), zero_add]
      at key
    swap
    · simp only [mem_filter, mem_univ, true_and] at hp hq ⊢
      rcases eq_or_ne q p with rfl | hne
      · exact hp
      · simpa [Function.update_of_ne hne] using hq
    have hterm : ∀ p ∈ univ.filter (fun p => ¬v p ≠ 0),
        W (Function.update v p (v p + s)) l = W r l := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and, not_not] at hp
      rw [← hsymm (Equiv.swap p₀ p) r, hp, zero_add]
      congr 1
      funext q
      rcases eq_or_ne q p with rfl | hq
      · simp [s]
      rcases eq_or_ne q p₀ with rfl | hq'
      · simp only [v, Function.update_of_ne hq.symm] at hp
        simp [v, Function.update_of_ne hq, hp]
      · simp [v, Function.update_of_ne, hq, hq', Equiv.swap_apply_of_ne_of_ne hq' hq]
    rw [sum_congr rfl hterm, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, eq_comm,
      smul_eq_zero] at key
    refine key.resolve_left (mul_ne_zero (hc s hs) (Nat.cast_ne_zero.2 ?_))
    exact (card_pos.2 ⟨p₀, by simp [v]⟩).ne'

end QuantumGroup.GTL
