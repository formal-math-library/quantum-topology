/-
The candidate for the invariants at one ramification point and the algebra of its loop equation.
-/
import Canon.Lemmas.TopologicalRecursion.Local.Expanded

/-!
# The algebra of the loop equation at one ramification point

The candidate for the invariants of the type `(g, n)` of a curve with one ramification point is
`lam ^ (2 g + n - 2)` times the sum of the numbers `F g K` times the moved functionals of heights
`K i` of the test functions.  The field of a part `J` of the labels is the expansion of its
differential in one more point.  The sum of the products of the fields over the splittings is, up
to a germ vanishing at `0`, the sum of the loop equations, hence vanishes.

## Main definitions

* `TopologicalRecursion.Local.candidate`, `TopologicalRecursion.Local.field`.

## Main results

* `TopologicalRecursion.Local.candidate_cons`: one more test function.
* `TopologicalRecursion.Local.sum_piFinset_mul`: sums over the two parts of a splitting.
* `TopologicalRecursion.Local.IsLoopSolution.vanishesAt_fields`: the loop equation.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Filter
open scoped Topology

theorem labels_cons {n : ℕ} (b : ℕ) (K : Fin n → ℕ) :
    labels (Fin.cons b K : Fin (n + 1) → ℕ) Finset.univ = b ::ₘ labels K Finset.univ := by
  simp only [labels, Fin.univ_val_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    ← Multiset.cons_coe]

theorem labels_comp_orderEmbOfFin {n : ℕ} (K : Fin n → ℕ) (J : Finset (Fin n)) :
    labels (K ∘ J.orderEmbOfFin rfl) Finset.univ = labels K J := by
  conv_rhs => rw [labels, ← Finset.map_orderEmbOfFin_univ J rfl, Finset.map_val, Multiset.map_map]
  rfl

/-- A sum over a box with one more label. -/
theorem sum_piFinset_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (s : Finset ℕ)
    (box : Fin n → Finset ℕ) (f : (Fin (n + 1) → ℕ) → M) :
    ∑ K ∈ Fintype.piFinset (Fin.cons s box), f K =
      ∑ b ∈ s, ∑ K ∈ Fintype.piFinset box, f (Fin.cons b K) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun K _ => (K 0, Fin.tail K)) (fun p _ => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro K hK
    rw [Fintype.mem_piFinset] at hK
    exact Finset.mem_product.2 ⟨by simpa using hK 0,
      Fintype.mem_piFinset.2 fun i => by simpa [Fin.tail] using hK i.succ⟩
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine Fintype.mem_piFinset.2 fun i => ?_
    cases i using Fin.cases <;> simp [hp.1, hp.2]
  · exact fun K _ => Fin.cons_self_tail K
  · exact fun p _ => by simp
  · exact fun K _ => by simp

/-- The candidate for the invariant of the type `(g, n)` at test functions. -/
def candidate (r : ℕ → ℂ) (τ : ℂ → ℂ) (lam : ℂ) (F : ℕ → Multiset ℕ → ℂ) (g : ℕ) {n : ℕ}
    (E : Fin n → ℂ → ℂ) : ℂ :=
  lam ^ (2 * g + n - 2) * ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range (3 * g + n),
    (∏ i, movedTest r τ (K i) (E i)) * F g (labels K Finset.univ)

variable {r : ℕ → ℂ} {F : ℕ → Multiset ℕ → ℂ} {τ : ℂ → ℂ}

/-- The box of the heights may be enlarged. -/
theorem IsLoopSolution.sum_piFinset_eq (hF : IsLoopSolution r F) (g : ℕ) {n : ℕ}
    (x : Fin n → ℕ → ℂ) {box : Fin n → Finset ℕ}
    (hbox : ∀ i, Finset.range (3 * g + n) ⊆ box i) :
    ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range (3 * g + n),
        (∏ i, x i (K i)) * F g (labels K Finset.univ) =
      ∑ K ∈ Fintype.piFinset box, (∏ i, x i (K i)) * F g (labels K Finset.univ) := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hbox) fun K _ hK => ?_
  rw [Fintype.mem_piFinset, not_forall] at hK
  obtain ⟨i, hi⟩ := hK
  suffices h0 : F g (labels K Finset.univ) = 0 by rw [h0, mul_zero]
  by_contra h
  have h1 := hF.bound g _ h
  rw [sum_labels, card_labels, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.mem_range, not_lt] at hi
  have h2 := Finset.single_le_sum (f := K) (fun j _ => Nat.zero_le (K j)) (Finset.mem_univ i)
  omega

/-- **One more test function.** -/
theorem IsLoopSolution.candidate_cons (hF : IsLoopSolution r F) (lam : ℂ) {g n : ℕ}
    (e : ℂ → ℂ) (E : Fin n → ℂ → ℂ) {N Λ : ℕ} (hN : 3 * g + n + 1 ≤ N)
    (hΛ : 3 * g + n + 1 ≤ Λ) :
    candidate r τ lam F g (Fin.cons e E) = ∑ b ∈ Finset.range N, movedTest r τ b e *
      (lam ^ (2 * g + n - 1) * ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) * F g (b ::ₘ labels K Finset.univ)) := by
  set box : Fin (n + 1) → Finset ℕ :=
    Fin.cons (Finset.range N) fun _ => Finset.range Λ with hbox
  rw [candidate, hF.sum_piFinset_eq g
    (fun i d => movedTest r τ d ((Fin.cons e E : Fin (n + 1) → ℂ → ℂ) i)) (box := box) ?_,
    show 2 * g + (n + 1) - 2 = 2 * g + n - 1 by omega]
  swap
  · intro i
    cases i using Fin.cases <;> simp only [hbox, Fin.cons_zero, Fin.cons_succ] <;>
      exact Finset.range_mono (by omega)
  rw [hbox, sum_piFinset_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, labels_cons, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => by ring

/-- A product of sums over the two parts of a splitting is a sum over all the heights. -/
theorem sum_piFinset_mul {n : ℕ} (J : Finset (Fin n)) (s : Finset ℕ) (x : Fin n → ℕ → ℂ)
    (f : (Fin J.card → ℕ) → ℂ) (f' : (Fin Jᶜ.card → ℕ) → ℂ) :
    (∑ K ∈ Fintype.piFinset fun _ : Fin J.card => s,
        (∏ i, x (J.orderEmbOfFin rfl i) (K i)) * f K) *
      (∑ K ∈ Fintype.piFinset fun _ : Fin Jᶜ.card => s,
        (∏ i, x (Jᶜ.orderEmbOfFin rfl i) (K i)) * f' K) =
    ∑ K ∈ Fintype.piFinset fun _ : Fin n => s, (∏ i, x i (K i)) *
      (f (K ∘ J.orderEmbOfFin rfl) * f' (K ∘ Jᶜ.orderEmbOfFin rfl)) := by
  classical
  set e := finSumEquivOfFinset (s := J) rfl rfl with he
  have hl : ∀ i, e (Sum.inl i) = J.orderEmbOfFin rfl i := fun i => by
    simp [he, finSumEquivOfFinset_inl]
  have hr : ∀ i, e (Sum.inr i) = Jᶜ.orderEmbOfFin rfl i := fun i => by
    simp [he, finSumEquivOfFinset_inr]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun K _ => (K ∘ J.orderEmbOfFin rfl, K ∘ Jᶜ.orderEmbOfFin rfl))
    (fun p _ => fun i => Sum.elim p.1 p.2 (e.symm i)) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    rw [Fintype.mem_piFinset] at hK
    simp only [Finset.mem_product, Fintype.mem_piFinset, Function.comp_apply]
    exact ⟨fun i => hK _, fun i => hK _⟩
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    refine Fintype.mem_piFinset.2 fun i => ?_
    rcases e.symm i with i | i
    · exact hp.1 i
    · exact hp.2 i
  · intro K _
    funext i
    conv_rhs => rw [← e.apply_symm_apply i]
    rcases e.symm i with i | i
    · simp [hl]
    · simp [hr]
  · intro p _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [← hl]
    · simp [← hr]
  · intro K _
    rw [← Fintype.prod_equiv e (fun i => x (e i) (K (e i))) _ (fun i => rfl), Fintype.prod_sum_type]
    simp only [hl, hr, Function.comp_apply]
    ring

/-- The expansion, in one more point, of the differential of the labels in `J`. -/
def field (r : ℕ → ℂ) (F : ℕ → Multiset ℕ → ℂ) (N Λ m : ℕ) {n : ℕ} (K : Fin n → ℕ)
    (J : Finset (Fin n)) (ζ : ℂ) : ℂ :=
  (∑ b ∈ Finset.range N, F m (b ::ₘ labels K J) * modePoly r Λ b ζ) +
    if m = 0 ∧ J.card = 1 then ∑ i ∈ J, (-1) ^ K i * modePoly r Λ (-1 - K i) ζ else 0

theorem field_comp (r : ℕ → ℂ) (F : ℕ → Multiset ℕ → ℂ) (N Λ m : ℕ) {n : ℕ} (K : Fin n → ℕ)
    (J : Finset (Fin n)) (ζ : ℂ) :
    field r F N Λ m (K ∘ J.orderEmbOfFin rfl) Finset.univ ζ = field r F N Λ m K J ζ := by
  rw [field, field, labels_comp_orderEmbOfFin, Finset.card_univ, Fintype.card_fin]
  congr 1
  split_ifs
  · conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl, Finset.sum_map]
    rfl
  · rfl

theorem IsLoopSolution.field_zero_empty (hF : IsLoopSolution r F) (N Λ : ℕ) {n : ℕ}
    (K : Fin n → ℕ) (ζ : ℂ) : field r F N Λ 0 K ∅ ζ = 0 := by
  rw [field, if_neg (by simp), add_zero]
  exact Finset.sum_eq_zero fun b _ => by rw [hF.unstable _ (by simp [labels]), zero_mul]

/-- A sum over the parts with one element. -/
theorem sum_card_eq_one {n : ℕ} (f : Finset (Fin n) → ℂ) :
    (∑ J : Finset (Fin n), if J.card = 1 then f J else 0) = ∑ i, f {i} := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro i _
    simp
  · intro i _ j _ h
    exact Finset.singleton_injective h
  · intro J hJ
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hJ).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _
    rfl

/-- The combination of the pairs of modes in the loop equation at `(g, K)`. -/
def modePairSum (F : ℕ → Multiset ℕ → ℂ) (g N : ℕ) {n : ℕ} (K : Fin n → ℕ) (X : ℤ → ℤ → ℂ) : ℂ :=
  (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, X a b * pairTerm F g K a b) +
    2 * ∑ b ∈ Finset.range N, (X (-2) b * F g (b ::ₘ labels K Finset.univ) +
      ∑ i, (-1) ^ K i * X (-1 - K i) b * F g (b ::ₘ labels K (Finset.univ.erase i))) +
    if g = 0 ∧ n = 2 then ∑ i, ∑ i' ∈ Finset.univ.erase i,
      (-1) ^ K i * (-1) ^ K i' * X (-1 - K i) (-1 - K i') else 0

theorem modePairSum_sum_mul (F : ℕ → Multiset ℕ → ℂ) (g N : ℕ) {n : ℕ} (K : Fin n → ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → ℤ → ℤ → ℂ) (x : ι → ℂ) :
    modePairSum F g N K (fun i i' => ∑ j ∈ s, c j i i' * x j) =
      ∑ j ∈ s, modePairSum F g N K (c j) * x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modePairSum]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← ih]
    simp only [modePairSum, add_mul, mul_add, Finset.sum_add_distrib]
    split_ifs <;>
      simp only [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] <;> ring

/-- **The loop equation** for the sum of the products of the fields. -/
theorem IsLoopSolution.vanishesAt_fields (hF : IsLoopSolution r F) (g : ℕ) {n : ℕ}
    (K : Fin n → ℕ) {N Λ : ℕ} (hN : 3 * g + n + 2 ≤ N) (hΛ : 2 * N < Λ) :
    VanishesAt (fun ζ =>
      (∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
        field r F N Λ m K J ζ * field r F N Λ (g - m) K Jᶜ ζ) +
      (if g = 0 then 0 else ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        F (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ) *
          (modePoly r Λ a ζ * modePoly r Λ b ζ)) +
      2 * modePoly r Λ (-2) ζ * (∑ b ∈ Finset.range N,
        F g (b ::ₘ labels K Finset.univ) * modePoly r Λ b ζ) +
      (if g = 1 ∧ n = 0 then 1 / (4 * ζ ^ 2) + r 1 else 0)) 0 := by
  classical
  set X : ℂ → ℤ → ℤ → ℂ := fun ζ i i' => modePoly r Λ i ζ * modePoly r Λ i' ζ with hX
  set C : ℂ → ℤ → ℤ → ℂ :=
    fun ζ i i' => ∑ j ∈ Finset.range (2 * N + 1), pairCoeff r j i i' * ζ ^ (-2 * (j : ℤ)) with hC
  -- the pairs of modes
  have hpair : ∀ i i' : ℤ, i < N → i' < N → VanishesAt (fun ζ => X ζ i i' - C ζ i i') 0 :=
    fun i i' hi hi' => vanishesAt_modePoly_mul r (by omega) (by omega)
  have hdiff : VanishesAt (fun ζ => modePairSum F g N K fun i i' => X ζ i i' - C ζ i i') 0 := by
    refine ((VanishesAt.sum (Finset.range N) fun a ha => VanishesAt.sum (Finset.range N) fun b hb =>
      (hpair a b (by have := Finset.mem_range.1 ha; omega)
        (by have := Finset.mem_range.1 hb; omega)).const_mul (pairTerm F g K a b)).add
      (((VanishesAt.sum (Finset.range N) fun b hb =>
        ((hpair (-2) b (by omega) (by have := Finset.mem_range.1 hb; omega)).const_mul
          (F g (b ::ₘ labels K Finset.univ))).add
        (VanishesAt.sum Finset.univ fun i _ =>
          (hpair (-1 - K i) b (by omega) (by have := Finset.mem_range.1 hb; omega)).const_mul
            ((-1) ^ K i * F g (b ::ₘ labels K (Finset.univ.erase i))))).const_mul 2).add
        ((VanishesAt.sum Finset.univ fun i _ => VanishesAt.sum (Finset.univ.erase i) fun i' _ =>
          (hpair (-1 - K i) (-1 - K i') (by omega) (by omega)).const_mul
            ((-1) ^ K i * (-1) ^ K i')).const_mul (if g = 0 ∧ n = 2 then 1 else 0)))).congr ?_
    refine Eventually.of_forall fun ζ => ?_
    simp only [modePairSum]
    rw [← add_assoc]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
      · congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
    · split_ifs <;> simp
  refine hdiff.congr ?_
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
  have hlin : modePairSum F g N K (fun i i' => X ζ i i' - C ζ i i') =
      modePairSum F g N K (X ζ) - modePairSum F g N K (C ζ) := by
    simp only [modePairSum, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    split_ifs <;> ring
  have hlast : (∑ j ∈ Finset.range (2 * N + 1),
      (if j = 1 then (1 : ℂ) / 4 else if j = 0 then r 1 else 0) * ζ ^ (-2 * (j : ℤ))) =
        1 / (4 * ζ ^ 2) + r 1 := by
    rw [← Finset.sum_subset (s₁ := {1, 0}) (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]
      omega) (fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]), Finset.sum_pair one_ne_zero]
    simp only [if_true, one_ne_zero, zero_ne_one, if_false, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, zpow_zero, zpow_neg]
    rw [zpow_ofNat]
    field_simp
  have hC0 : modePairSum F g N K (C ζ) = -if g = 1 ∧ n = 0 then 1 / (4 * ζ ^ 2) + r 1 else 0 := by
    rw [hC, modePairSum_sum_mul]
    have hterm : ∀ j : ℕ, modePairSum F g N K (pairCoeff r j) =
        -if g = 1 ∧ n = 0 then (if j = 1 then 1 / 4 else if j = 0 then r 1 else 0) else 0 := by
      intro j
      have h := hF.eqn g K j N hN
      rw [loopValue] at h
      rw [modePairSum]
      linear_combination h
    simp only [hterm]
    split_ifs
    · rw [← hlast, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => neg_mul _ _
    · simp
  rw [hlin, hC0, sub_neg_eq_add]
  congr 1
  -- the algebra of the fields
  set A : ℕ → Finset (Fin n) → ℂ := fun m J =>
    ∑ b ∈ Finset.range N, F m (b ::ₘ labels K J) * modePoly r Λ b ζ with hA
  set D : ℕ → Finset (Fin n) → ℂ := fun m J =>
    if m = 0 ∧ J.card = 1 then ∑ i ∈ J, (-1) ^ K i * modePoly r Λ (-1 - K i) ζ else 0 with hD
  have hfield : ∀ m J, field r F N Λ m K J ζ = A m J + D m J := fun m J => rfl
  have hAA : (∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), A m J * A (g - m) Jᶜ) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, X ζ a b *
        ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
          F m (a ::ₘ labels K J) * F (g - m) (b ::ₘ labels K Jᶜ) := by
    simp only [hA, hX, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm,
      Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun J _ => by ring
  have hDA : (∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), D m J * A (g - m) Jᶜ) =
      ∑ b ∈ Finset.range N, ∑ i, (-1) ^ K i * X ζ (-1 - K i) b *
        F g (b ::ₘ labels K (Finset.univ.erase i)) := by
    rw [Finset.sum_eq_single 0 (fun m _ hm => Finset.sum_eq_zero fun J _ => by
      rw [show D m J = 0 from if_neg fun h => hm h.1, zero_mul]) (by simp), Nat.sub_zero]
    simp only [hD, true_and, ite_mul, zero_mul]
    rw [sum_card_eq_one, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, hX, Finset.sum_singleton, Finset.compl_singleton, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hAD : (∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), A m J * D (g - m) Jᶜ) =
      ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), D m J * A (g - m) Jᶜ := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    refine Fintype.sum_equiv (Equiv.ofBijective compl compl_bijective) _ _ fun J => ?_
    simp only [Equiv.ofBijective_apply, compl_compl, show g + 1 - 1 - m = g - m by omega,
      show g - (g - m) = m by omega]
    ring
  have hDD : (∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), D m J * D (g - m) Jᶜ) =
      if g = 0 ∧ n = 2 then ∑ i, ∑ i' ∈ Finset.univ.erase i,
        (-1) ^ K i * (-1) ^ K i' * X ζ (-1 - K i) (-1 - K i') else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, hD, true_and, ite_mul, zero_mul]
      rw [sum_card_eq_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_singleton, if_pos (by simp [Finset.card_compl]), Finset.compl_singleton,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by simp only [hX]; ring
    · refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun J _ => ?_
      have hsum : J.card + Jᶜ.card = n := by simp
      by_cases h1 : m = 0 ∧ J.card = 1
      · rw [show D (g - m) Jᶜ = 0 from if_neg fun h2 => h ⟨by omega, by omega⟩, mul_zero]
      · rw [show D m J = 0 from if_neg h1, zero_mul]
  have hgen : (if g = 0 then 0 else ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        F (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ) *
          (modePoly r Λ a ζ * modePoly r Λ b ζ)) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, X ζ a b *
        if g = 0 then 0 else F (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ) := by
    split_ifs
    · simp
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hdil : modePoly r Λ (-2) ζ * (∑ b ∈ Finset.range N,
        F g (b ::ₘ labels K Finset.univ) * modePoly r Λ b ζ) =
      ∑ b ∈ Finset.range N, X ζ (-2) b * F g (b ::ₘ labels K Finset.univ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [hX]; ring
  simp only [hfield, add_mul, mul_add, Finset.sum_add_distrib, modePairSum, pairTerm]
  rw [hAA, hAD, hDA, hDD, hgen, mul_assoc, hdil]
  ring

end TopologicalRecursion.Local
