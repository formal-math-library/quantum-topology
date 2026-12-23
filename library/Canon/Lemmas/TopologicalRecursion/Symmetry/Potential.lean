/-
The numbers of the topological recursion are symmetric.
-/
import Canon.Lemmas.TopologicalRecursion.Symmetry.Closed
import Canon.Lemmas.TopologicalRecursion.Symmetry.Values

/-!
# The potential of the topological recursion

Up to any order there is a polynomial in times and in `ħ` that solves the recursion, as the
recursion is closed.  Its derivatives at time zero are the numbers of the recursion, which are
therefore symmetric in their indices.

## Main results

* `TopologicalRecursion.Symmetry.exists_potential`: the polynomial.
* `TopologicalRecursion.Symmetry.number_eq_value`: the numbers are its derivatives.
* `TopologicalRecursion.Symmetry.number_comp_perm`: the numbers are symmetric.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open MvPolynomial

variable {ι : Type*} {c : ι → PowerSeries ℂ} {β : ι × ℕ → ι × ℕ → ℂ}

/-- The Leibniz rule for all labels, in the form of the recursion. -/
theorem value_mul_univ {I : Type*} {n : ℕ} (t : Fin n → I) (h : ℕ) (f g : Potential I) :
    value h (Finset.univ.val.map t) (f * g) = ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
      value k (J.val.map t) f * value (h - k) (Jᶜ.val.map t) g := by
  rw [value_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range
    fun k => ∑ J ∈ Finset.univ.powerset, value k (J.val.map t) f *
      value (h - k) ((Finset.univ \ J).val.map t) g]
  simp only [Finset.powerset_univ, Finset.compl_eq_univ_sdiff]

theorem mode_sum_mul_sum {α : Type*} {n : ℕ} (t : Fin n → ι × ℕ) (h : ℕ) (i : ι × ℕ) (P : Finset α)
    (y : α → Potential (ι × ℕ)) (g : α → LaurentSeries ℂ) :
    mode c i (∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
      (∑ p ∈ P, HahnSeries.C (value k (J.val.map t) (y p)) * g p) *
        ∑ p ∈ P, HahnSeries.C (value (h - k) (Jᶜ.val.map t) (y p)) * g p) =
      ∑ p ∈ P, ∑ q ∈ P, value h (Finset.univ.val.map t) (y p * y q) * mode c i (g p * g q) := by
  have h1 : ∀ (k : Fin (h + 1)) (J : Finset (Fin n)),
      mode c i ((∑ p ∈ P, HahnSeries.C (value k (J.val.map t) (y p)) * g p) *
        ∑ p ∈ P, HahnSeries.C (value (h - k) (Jᶜ.val.map t) (y p)) * g p) =
      ∑ p ∈ P, ∑ q ∈ P, value k (J.val.map t) (y p) * value (h - k) (Jᶜ.val.map t) (y q) *
        mode c i (g p * g q) := fun k J => by
    rw [Finset.sum_mul_sum, mode_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mode_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_mul_mul_comm, ← map_mul, mode_C_mul]
  rw [mode_sum, Finset.sum_congr rfl fun k _ => (mode_sum i _ _).trans
    (Finset.sum_congr rfl fun J _ => h1 k J)]
  simp only [value_mul_univ, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]

/-- Only finitely many times occur in a polynomial. -/
theorem exists_pderiv_eq_zero (f : Potential (ι × ℕ)) :
    ∃ M, ∀ j : ι × ℕ, M ≤ j.2 → pderiv (some j) f = 0 :=
  ⟨∑ v ∈ f.vars, v.elim 0 fun j => j.2 + 1, fun j hj => pderiv_eq_zero_of_notMem_vars fun h => by
    have := Finset.single_le_sum (f := fun v : Option (ι × ℕ) => v.elim 0 fun j => j.2 + 1)
      (fun _ _ => Nat.zero_le _) h
    simp only [Option.elim_some] at this
    omega⟩

variable [Fintype ι]

/-- The even part at `a` of the form of genus `k` in its first point, given by the derivatives of
`Ω`. -/
def part (β : ι × ℕ → ι × ℕ → ℂ) (M : ℕ) (Ω : Potential (ι × ℕ)) (k : ℕ) (m : Multiset (ι × ℕ))
    (a : ι) : LaurentSeries ℂ :=
  ∑ j ∈ Finset.univ ×ˢ Finset.range M, HahnSeries.C (value k m (pderiv (some j) Ω)) * field β j a +
    ∑ j ∈ Finset.univ ×ˢ Finset.range M, HahnSeries.C (value k m (X (some j))) * dual j a

/-- The derivatives of the right-hand side of the recursion at time zero. -/
theorem value_step {n : ℕ} (t : Fin n → ι × ℕ) (h M : ℕ) (Ω : Potential (ι × ℕ)) (i : ι × ℕ) :
    value h (Finset.univ.val.map t) (step c β M Ω i) = mode c i (
      HahnSeries.C (value h (Finset.univ.val.map t) (X none)) *
        (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (i.1, 0) (i.1, 0))) +
      ∑ j ∈ Finset.univ ×ˢ Finset.range M, ∑ l ∈ Finset.univ ×ˢ Finset.range M,
        HahnSeries.C (value h (Finset.univ.val.map t)
          (X none * pderiv (some j) (pderiv (some l) Ω))) * (field β j i.1 * field β l i.1) +
      ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
        part β M Ω k (J.val.map t) i.1 * part β M Ω (h - k) (Jᶜ.val.map t) i.1) := by
  unfold step part
  generalize (Finset.univ ×ˢ Finset.range M : Finset (ι × ℕ)) = P
  generalize HahnSeries.single (-1) (1 / 4 : ℂ) + HahnSeries.single 0 (β (i.1, 0) (i.1, 0)) = K
  have h1 : ∀ k m, ∑ j ∈ P, HahnSeries.C (value k m (pderiv (some j) Ω)) * field β j i.1 +
      ∑ j ∈ P, HahnSeries.C (value k m (X (some j))) * dual j i.1 = ∑ p ∈ P.disjSum P,
      HahnSeries.C (value k m (Sum.elim (fun j => pderiv (some j) Ω) (fun j => X (some j)) p)) *
        Sum.elim (fun j => field β j i.1) (fun j => dual j i.1) p := fun k m => by
    rw [Finset.sum_disjSum]
    rfl
  have h2 : ∀ (r : ℂ) (f : Potential (ι × ℕ)), value h (Finset.univ.val.map t) (2 * C r * f) =
      2 * (r * value h (Finset.univ.val.map t) f) := fun r f => by
    rw [mul_assoc, two_mul, map_add, C_mul', map_smul, smul_eq_mul, two_mul]
  have h3 : ∑ j ∈ P, ∑ l ∈ P, value h (Finset.univ.val.map t) (X (some j) * pderiv (some l) Ω) *
        mode c i (dual j i.1 * field β l i.1) =
      ∑ j ∈ P, ∑ l ∈ P, value h (Finset.univ.val.map t) (pderiv (some j) Ω * X (some l)) *
        mode c i (field β j i.1 * dual l i.1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      rw [mul_comm (X _), mul_comm (dual _ _)]
  simp only [h1]
  rw [mode_add, mode_add, mode_sum_mul_sum, mode_C_mul]
  simp only [mode_sum, mode_C_mul]
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, map_sum, map_add, h2, C_mul', map_smul,
    smul_eq_mul, Finset.sum_add_distrib, smul_add, h3]
  simp only [← Finset.mul_sum, mul_comm (value h _ _)]
  ring

theorem map_subtuple {α : Type*} {n : ℕ} (J : Finset (Fin n)) (t : Fin n → α) :
    Finset.univ.val.map (J.subtuple t) = J.val.map t := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl, Finset.map_val, Multiset.map_map]
  rfl

theorem map_cons_univ {α : Type*} {n : ℕ} (a : α) (t : Fin n → α) :
    Finset.univ.val.map (Fin.cons a t : Fin (n + 1) → α) = a ::ₘ Finset.univ.val.map t := by
  rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe, Fin.univ_val_map]
  simp

variable {M₀ : ℕ} {Ω : Potential (ι × ℕ)}

/-- The fields of the recursion are those given by the derivatives of `Ω`. -/
theorem part_eq_factor (hΩ3 : Ω ∈ above 3) (hΩ : ∀ j : ι × ℕ, M₀ ≤ j.2 → pderiv (some j) Ω = 0)
    {M : ℕ} (hM : M₀ < M) {k p : ℕ} (m : Fin p → ι × ℕ) (hm : ∀ l, (m l).2 < M)
    (ih : ∀ j, number c β k (p + 1) (Fin.cons j m) =
      value k (Finset.univ.val.map (Fin.cons j m : Fin (p + 1) → ι × ℕ)) Ω) (a : ι) :
    part β M Ω k (Finset.univ.val.map m) a = factor c β k m a := by
  classical
  rw [part, factor]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have h1 : Finset.univ.val.map m = {m 0} := rfl
    rw [Finset.sum_eq_zero fun j _ => ?_, zero_add,
      Finset.sum_eq_single_of_mem (m 0) (by simp [hm]) fun j _ hj => ?_]
    · rw [value_X_some, if_pos ⟨rfl, h1⟩, map_one, one_mul]
      rfl
    · rw [value_X_some, if_neg, map_zero, zero_mul]
      rintro ⟨-, h2⟩
      exact hj (Multiset.singleton_inj.1 (h2.symm.trans h1))
    · rw [value_eq_zero (pderiv_mem_above hΩ3 j) (by simp), map_zero, zero_mul]
  · rw [Finset.sum_eq_zero (s := _) (f := fun j => HahnSeries.C (value k (Finset.univ.val.map m)
      (X (some j))) * dual j a) fun j _ => ?_, add_zero, finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih, map_cons_univ, value_cons]
    · intro j hj
      by_contra h1
      refine hj ?_
      beta_reduce
      rw [ih, map_cons_univ, value_cons, hΩ j (by simp at h1; omega), map_zero, map_zero, zero_mul]
    · rw [value_X_some, if_neg, map_zero, zero_mul]
      rintro ⟨rfl, h2⟩
      exact h ⟨rfl, by simpa using congrArg Multiset.card h2⟩

/-- **The numbers of the topological recursion are derivatives of one polynomial.** -/
theorem number_eq_value {r : ℕ} (hΩ3 : Ω ∈ above 3)
    (hΩ : ∀ j : ι × ℕ, M₀ ≤ j.2 → pderiv (some j) Ω = 0)
    (hr : ∀ M, M₀ < M → ∀ i, pderiv (some i) Ω - step c β M Ω i ∈ above r) {h n : ℕ} (hn : n ≠ 0)
    (hnr : 2 * h + n ≤ r) (i : Fin n → ι × ℕ) :
    number c β h n i = value h (Finset.univ.val.map i) Ω := by
  classical
  induction hN : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | h N ih =>
    subst hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    by_cases h2 : 2 < 2 * h + (n + 1)
    swap
    · obtain ⟨rfl, hn'⟩ : h = 0 ∧ n < 2 := by omega
      rw [value_eq_zero hΩ3 (by simp; omega)]
      interval_cases n
      · exact number.eq_2 ..
      · exact number.eq_3 ..
    obtain ⟨M, hM, ht⟩ : ∃ M, M₀ < M ∧ ∀ k, (Fin.tail i k).2 < M :=
      ⟨M₀ + 1 + ∑ k, (Fin.tail i k).2, by omega, fun k => by
        have := Finset.single_le_sum (f := fun k => (Fin.tail i k).2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
        omega⟩
    have e1 := value_eq_zero (hr M hM (i 0)) (h := h) (m := Finset.univ.val.map (Fin.tail i))
      (by simp; omega)
    rw [map_sub, sub_eq_zero] at e1
    rw [← Fin.cons_self_tail i, map_cons_univ, value_cons, Fin.cons_self_tail, e1, value_step,
      number_succ c β h2]
    refine congrArg (mode c (i 0)) (congrArg₂ _ ?_ ?_)
    · have h3 : value h (Finset.univ.val.map (Fin.tail i)) (X none) =
          if h = 1 ∧ n = 0 then 1 else 0 := by
        have h4 : Finset.univ.val.map (Fin.tail i) = 0 ↔ n = 0 := by
          rw [← Multiset.card_eq_zero, Multiset.card_map]
          simp
        rw [← mul_one (X none), value_X_none_mul, value_one]
        simp only [h4]
        split_ifs <;> first | rfl | omega
      rw [double, h3]
      by_cases h0 : h = 0
      · subst h0
        simp [value_X_none_mul]
      by_cases h1 : h = 1 ∧ n = 0
      · rw [if_neg h0, if_pos h1, if_pos h1, map_one, one_mul, left_eq_add]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
        rw [value_X_none_mul, if_neg h0, value_eq_zero
          (pderiv_mem_above (pderiv_mem_above hΩ3 l) j) (by simp; omega), map_zero, zero_mul]
      · have h4 : ∀ j l, number c β (h - 1) (n + 2) (Fin.cons j (Fin.cons l (Fin.tail i))) =
            value h (Finset.univ.val.map (Fin.tail i))
              (X none * pderiv (some j) (pderiv (some l) Ω)) := fun j l => by
          rw [ih _ (by omega) (Nat.succ_ne_zero _) (by omega) _ rfl, map_cons_univ, map_cons_univ,
            value_cons, value_cons, value_X_none_mul, if_neg h0, pderiv_pderiv_swap]
        rw [if_neg h0, if_neg h1, if_neg h1, map_zero, zero_mul, zero_add,
          finsum_eq_sum_of_support_subset (s := (Finset.univ ×ˢ Finset.range M) ×ˢ
            (Finset.univ ×ˢ Finset.range M)), Finset.sum_product]
        · simp only [h4]
        · rintro ⟨j, l⟩ hj
          by_contra h5
          refine hj ?_
          beta_reduce
          have h6 : M₀ ≤ j.2 ∨ M₀ ≤ l.2 := by simp at h5; omega
          have h7 : pderiv (some j) (pderiv (some l) Ω) = 0 := by
            rcases h6 with h6 | h6
            · rw [pderiv_pderiv_swap, hΩ j h6, map_zero]
            · rw [hΩ l h6, map_zero]
          rw [h4, h7, mul_zero, map_zero, map_zero, zero_mul]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => ?_
      have h3 : J.card + Jᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have h4 : part β M Ω 0 0 (i 0).1 = 0 := by
        rw [part, Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_, add_zero]
        · rw [value_X_some, if_neg (by simp), map_zero, zero_mul]
        · rw [value_eq_zero (pderiv_mem_above hΩ3 j) (by simp), map_zero, zero_mul]
      have h5 : ∀ (k' : ℕ) (J' : Finset (Fin n)), 2 * k' + J'.card < 2 * h + n →
          part β M Ω k' (J'.val.map (Fin.tail i)) (i 0).1 =
            factor c β k' (J'.subtuple (Fin.tail i)) (i 0).1 := fun k' J' hk => by
        rw [← map_subtuple]
        exact part_eq_factor hΩ3 hΩ hM _ (fun l => ht _) (fun j =>
          ih _ (by omega) (Nat.succ_ne_zero _) (by omega) _ rfl) _
      split_ifs with h6
      · rcases h6 with ⟨hk, hJ⟩ | ⟨hk, hJ⟩
        · rw [hk, Finset.card_eq_zero.1 hJ, Finset.empty_val, Multiset.map_zero, h4, zero_mul]
        · rw [hk, Nat.sub_self, Finset.card_eq_zero.1 (show Jᶜ.card = 0 by omega), Finset.empty_val,
            Multiset.map_zero, h4, mul_zero]
      · rw [h5 _ _ (by omega), h5 _ _ (by omega)]

/-! ### The polynomial -/

/-- The times of large index do not matter for the recursion. -/
theorem step_eq_step (hΩ : ∀ j : ι × ℕ, M₀ ≤ j.2 → pderiv (some j) Ω = 0) {M M' : ℕ} (hM : M₀ < M)
    (hM' : M ≤ M') (i : ι × ℕ) : step c β M' Ω i = step c β M Ω i := by
  rw [step, step, ← Finset.sum_product', ← Finset.sum_product']
  refine congrArg _ (Finset.sum_subset (fun p hp => ?_) fun p _ hp => ?_).symm
  · simp at hp ⊢
    omega
  · have h1 : M ≤ p.1.2 ∨ M ≤ p.2.2 := by simp at hp; omega
    have h2 : pderiv (some p.1) Ω = 0 ∨ mode c i (field β p.1 i.1 * dual p.2 i.1) = 0 := by
      by_cases h : M₀ ≤ p.1.2
      · exact Or.inl (hΩ _ h)
      · exact Or.inr (mode_eq_zero (mul_mem_orderGE (field_mem_orderGE _ _) (dual_mem_orderGE _ _))
          (by omega))
    have h3 : mode c i (dual p.1 i.1 * dual p.2 i.1) = 0 :=
      mode_eq_zero (mul_mem_orderGE (dual_mem_orderGE _ _) (dual_mem_orderGE _ _)) (by omega)
    have h4 : pderiv (some p.1) Ω = 0 ∨ pderiv (some p.2) Ω = 0 := by
      rcases h1 with h | h
      · exact Or.inl (hΩ _ (by omega))
      · exact Or.inr (hΩ _ (by omega))
    have h5 : pderiv (some p.1) (pderiv (some p.2) Ω) = 0 := by
      rcases h4 with h | h
      · rw [pderiv_pderiv_swap, h, map_zero]
      · rw [h, map_zero]
    rw [h3, h5]
    rcases h2 with h | h <;> rcases h4 with h' | h' <;> simp [h, h']

/-- Only finitely many of the right-hand sides are not zero. -/
theorem step_eq_zero {M : ℕ} (hM : 0 < M) {i : ι × ℕ} (hi : 2 * M < i.2) : step c β M Ω i = 0 := by
  rw [step, mode_eq_zero (N := -1) (Submodule.add_mem _ (single_mem_orderGE _ _)
    (orderGE_antitone (by omega) (single_mem_orderGE _ _))) (by omega), C_0, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
  have hj' : j.2 < M := by simpa using hj
  have hl' : l.2 < M := by simpa using hl
  rw [mode_eq_zero (mul_mem_orderGE (field_mem_orderGE _ _) (field_mem_orderGE _ _)) (by omega),
    mode_eq_zero (mul_mem_orderGE (field_mem_orderGE _ _) (dual_mem_orderGE _ _)) (by omega),
    mode_eq_zero (mul_mem_orderGE (dual_mem_orderGE _ _) (dual_mem_orderGE _ _)) (by omega)]
  simp

/-- A change of `Ω` of order `r + 1` does not change the right-hand sides below that order. -/
theorem step_sub_mem {r : ℕ} (hΩ3 : Ω ∈ above 3) {B : Potential (ι × ℕ)} (hr : 2 ≤ r)
    (hB : B ∈ above (r + 1)) (M : ℕ) (i : ι × ℕ) :
    step c β M (Ω - B) i - step c β M Ω i ∈ above (r + 1) := by
  rw [step, step, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have h1 := pderiv_mem_above hB j
  have h2 : X none * pderiv (some j) (pderiv (some l) B) ∈ above (r + 2) := by
    rw [add_comm]
    exact mul_mem_above X_none_mem_above (pderiv_mem_above (pderiv_mem_above hB l) j)
  have h3 : pderiv (some j) B * pderiv (some l) (Ω - B) ∈ above (r + 2) :=
    mul_mem_above (s := 1) h1 (pderiv_mem_above (Submodule.sub_mem _ (above_antitone (by omega) hΩ3)
      (above_antitone (by omega) hB)) l)
  have h4 : pderiv (some j) Ω * pderiv (some l) B ∈ above (r + 2) :=
    above_antitone (by omega) (mul_mem_above (pderiv_mem_above hΩ3 j) (pderiv_mem_above hB l))
  have h5 : pderiv (some j) B * X (some l) ∈ above (r + 2) :=
    mul_mem_above (s := 1) h1 (X_some_mem_above l)
  convert Submodule.neg_mem _ (Submodule.add_mem _
    (Ideal.mul_mem_left _ (C (mode c i (field β j i.1 * field β l i.1)))
      (Submodule.add_mem _ (Submodule.add_mem _ h2 h3) h4))
    (Ideal.mul_mem_left _ (2 * C (mode c i (field β j i.1 * dual l i.1))) h5)) using 1
  simp only [map_sub]
  ring

/-- **A polynomial solves the recursion** up to any order. -/
theorem exists_potential (hβ : ∀ i j, β i j = β j i) (r : ℕ) :
    ∃ (M₀ : ℕ) (Ω : Potential (ι × ℕ)), Ω ∈ above 3 ∧
      (∀ j : ι × ℕ, M₀ ≤ j.2 → pderiv (some j) Ω = 0) ∧
      ∀ M, M₀ < M → ∀ i, pderiv (some i) Ω - step c β M Ω i ∈ above (r + 2) := by
  induction r with
  | zero =>
    refine ⟨0, 0, Submodule.zero_mem _, fun j _ => map_zero _, fun M _ i => ?_⟩
    rw [map_zero, zero_sub, step]
    refine Submodule.neg_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ X_none_mem_above)
      (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => ?_))
    simpa using Ideal.mul_mem_left _ _ (mul_mem_above (X_some_mem_above j) (X_some_mem_above l))
  | succ r ih =>
    obtain ⟨M₀, Ω, hΩ3, hΩ, h⟩ := ih
    have hs : ∀ i ∉ (Finset.univ ×ˢ Finset.range (2 * M₀ + 3) : Finset (ι × ℕ)),
        pderiv (some i) Ω - step c β (M₀ + 1) Ω i = 0 := fun i hi => by
      have hi' : 2 * M₀ + 3 ≤ i.2 := by simpa using hi
      rw [hΩ i (by omega), step_eq_zero (by omega) (by omega), sub_zero]
    obtain ⟨B, hB, hB'⟩ := exists_pderiv_sub_mem_above hs (h _ M₀.lt_add_one) fun i j => by
      have h1 : _ ∈ above (r + 2) := pderiv_step_sub_mem (c := c) hβ M₀.lt_add_one hΩ
        (P := (above (r + 2)).restrictScalars ℂ)
        (fun f hf j l => above_antitone (by omega) (mul_mem_above X_none_mem_above
          (pderiv_mem_above (pderiv_mem_above (r := r + 1) hf l) j)))
        (fun f hf j l => above_antitone (by omega) (mul_mem_above (X_some_mem_above l)
          (pderiv_mem_above hf j)))
        (fun f hf j l => above_antitone (by omega) (mul_mem_above (pderiv_mem_above hΩ3 l)
          (pderiv_mem_above hf j))) (h _ M₀.lt_add_one) i j
      rw [map_sub, map_sub, pderiv_pderiv_swap]
      convert h1 using 1
      ring
    obtain ⟨M₁, hM₁⟩ := exists_pderiv_eq_zero B
    refine ⟨M₀ + M₁, Ω - B, Submodule.sub_mem _ hΩ3 (above_antitone (by omega) hB), fun j hj => by
      rw [map_sub, hΩ j (by omega), hM₁ j (by omega), sub_zero], fun M hM i => ?_⟩
    have h1 := hB' i
    have h2 := step_sub_mem (c := c) (β := β) hΩ3 (by omega) hB M i
    rw [step_eq_step hΩ M₀.lt_add_one (by omega)] at h2
    have h3 := Submodule.neg_mem _ (Submodule.add_mem _ h1 h2)
    rw [map_sub]
    convert h3 using 1
    ring

/-- **The numbers of the topological recursion are symmetric.** -/
theorem number_comp_perm (hβ : ∀ i j, β i j = β j i) (h : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin n → ι × ℕ) : number c β h n (i ∘ π) = number c β h n i := by
  obtain - | n := n
  · rw [number.eq_1, number.eq_1]
  · obtain ⟨M₀, Ω, hΩ3, hΩ, hr⟩ := exists_potential (c := c) hβ (2 * h + n)
    rw [number_eq_value hΩ3 hΩ hr n.succ_ne_zero (by omega),
      number_eq_value hΩ3 hΩ hr n.succ_ne_zero (by omega), ← Multiset.map_map,
      Multiset.map_univ_val_equiv]

end TopologicalRecursion.Symmetry
