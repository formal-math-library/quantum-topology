import Canon.Garside.Cycling
import Canon.Lemmas.SharedLemmas.Switch.BraidConjugacy.Heads
import Canon.Lemmas.Garside.LeftCanonicalForm
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Cycling and decycling lead into the super summit set

Let `S`, `Δ` and `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`. All proofs here work on
the left-canonical form, through which `Garside.IsCycling` and `Garside.IsDecycling` are defined.

* `existsUnique_isCycling`, `existsUnique_isDecycling`: both relations are graphs of functions.
* `bounds_of_isCycling`, `bounds_of_isDecycling`: neither operation lowers the infimum or raises
  the supremum; hence the iterates repeat (`exists_lt_iterate_eq`).
* `isCycling_inv_of_isDecycling`: a decycling is, up to conjugation by `Δ`, the inverse of the
  cycling of the inverse.
* `inf_le_of_iterate_eq`: the infimum of an element that repeats under cycling is the greatest
  infimum of its conjugacy class (ElRifai and Morton); by the duality,
  `sup_le_of_iterate_eq`: the supremum of an element that repeats under decycling is the least.
* `iterate_mem_superSummitSet`: cycling up to a repeat, followed by decycling up to a repeat,
  leads into the super summit set.
-/

namespace SharedLemmas.BraidConjugacy

open Garside Garside.Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-! ### Cycling and decycling are functions -/

/-- Every element has exactly one cycling. -/
theorem existsUnique_isCycling (h : Hyp S Δ ℓ) (W : G) : ∃! W', IsCycling S Δ W W' := by
  obtain ⟨⟨u, l⟩, hW, huniq⟩ := h.existsUnique_isLeftCanonicalForm W
  cases l with
  | nil =>
    refine ⟨W, Or.inl ⟨u, hW, rfl⟩, ?_⟩
    rintro W' (⟨u', -, rfl⟩ | ⟨u', A, l, hW', rfl⟩)
    · rfl
    · exact absurd (huniq (u', A :: l) hW') (by simp)
  | cons A l =>
    refine ⟨_, Or.inr ⟨u, A, l, hW, rfl⟩, ?_⟩
    rintro W' (⟨u', hW', rfl⟩ | ⟨u', A', l', hW', rfl⟩)
    · exact absurd (huniq (u', []) hW') (by simp)
    · obtain ⟨rfl, rfl, -⟩ : u' = u ∧ A' = A ∧ l' = l := by
        simpa using huniq (u', A' :: l') hW'
      rfl

/-- Every element has exactly one decycling. -/
theorem existsUnique_isDecycling (h : Hyp S Δ ℓ) (W : G) : ∃! W', IsDecycling S Δ W W' := by
  obtain ⟨⟨u, l⟩, hW, huniq⟩ := h.existsUnique_isLeftCanonicalForm W
  rcases List.eq_nil_or_concat' l with rfl | ⟨l, A, rfl⟩
  · refine ⟨W, Or.inl ⟨u, hW, rfl⟩, ?_⟩
    rintro W' (⟨u', -, rfl⟩ | ⟨u', l, A, hW', rfl⟩)
    · rfl
    · exact absurd (huniq (u', l ++ [A]) hW') (by simp)
  · refine ⟨_, Or.inr ⟨u, l, A, hW, rfl⟩, ?_⟩
    rintro W' (⟨u', hW', rfl⟩ | ⟨u', l', A', hW', rfl⟩)
    · exact absurd (huniq (u', []) hW') (by simp)
    · obtain ⟨-, -, rfl⟩ : u' = u ∧ l' = l ∧ A' = A := by
        simpa using huniq (u', l' ++ [A']) hW'
      rfl

/-! ### Infimum and supremum -/

/-- The supremum is the opposite of the infimum of the inverse. -/
theorem sup_eq_neg_inf_inv (h : Hyp S Δ ℓ) (W : G) : sup S Δ W = -inf S Δ W⁻¹ := by
  have key : ∀ s : ℤ, sup S Δ W ≤ s ↔ -inf S Δ W⁻¹ ≤ s := fun s => by
    rw [neg_le, h.le_inf_iff, h.sup_le_iff]
    have e : (Δ ^ (-s))⁻¹ * W⁻¹ = Δ ^ s * (W⁻¹ * Δ ^ s) * (Δ ^ s)⁻¹ := by group
    have e' : W⁻¹ * Δ ^ s = Δ ^ (-s) * ((Δ ^ (-s))⁻¹ * W⁻¹) * (Δ ^ (-s))⁻¹ := by group
    exact ⟨fun hs => e ▸ h.zpow_conj_mem s hs, fun hs => e' ▸ h.zpow_conj_mem (-s) hs⟩
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- If `Δ ^ r` is a prefix of an element, then it is a prefix of every conjugate of the element
by a power of `Δ`. -/
theorem zpow_le_conj_zpow (h : Hyp S Δ ℓ) {r : ℤ} {V : G} (hV : Le S (Δ ^ r) V) (k : ℤ) :
    Le S (Δ ^ r) (Δ ^ k * V * (Δ ^ k)⁻¹) := by
  have := h.zpow_conj_mem k hV
  have e : (Δ ^ r)⁻¹ * (Δ ^ k * V * (Δ ^ k)⁻¹) = Δ ^ k * ((Δ ^ r)⁻¹ * V) * (Δ ^ k)⁻¹ := by group
  rw [Le, e]
  exact this

/-- Conjugation by a power of `Δ` does not change the infimum. -/
theorem inf_conj_zpow (h : Hyp S Δ ℓ) (V : G) (k : ℤ) :
    inf S Δ (Δ ^ k * V * (Δ ^ k)⁻¹) = inf S Δ V := by
  refine le_antisymm (h.le_inf_iff.2 ?_) (h.le_inf_iff.2 (zpow_le_conj_zpow h (h.inf_mem V) k))
  have := zpow_le_conj_zpow h (h.inf_mem (Δ ^ k * V * (Δ ^ k)⁻¹)) (-k)
  have e : Δ ^ (-k) * (Δ ^ k * V * (Δ ^ k)⁻¹) * (Δ ^ (-k))⁻¹ = V := by group
  rwa [e] at this

/-- The product of `Δ ^ u` and `k` simple elements has infimum at least `u` and supremum at most
`u + k`. -/
theorem bounds_of_simples (h : Hyp S Δ ℓ) (u : ℤ) {l : List G} (hl : ∀ A ∈ l, A ∈ simples S Δ) :
    u ≤ inf S Δ (Δ ^ u * l.prod) ∧ sup S Δ (Δ ^ u * l.prod) ≤ u + l.length := by
  rw [h.le_inf_iff, h.sup_le_iff, inv_mul_cancel_left, zpow_add, zpow_natCast]
  refine ⟨list_prod_mem_of_isSimple hl, ?_⟩
  have e : (Δ ^ u * l.prod)⁻¹ * (Δ ^ u * Δ ^ l.length) = l.prod⁻¹ * Δ ^ l.length := by group
  rw [e]
  exact h.isGarside.prod_simples_prefix_pow hl

/-- A cycling does not lower the infimum, and it does not raise the supremum. -/
theorem bounds_of_isCycling (h : Hyp S Δ ℓ) {W W' : G} (hW : IsCycling S Δ W W') :
    inf S Δ W ≤ inf S Δ W' ∧ sup S Δ W' ≤ sup S Δ W := by
  obtain ⟨u, -, rfl⟩ | ⟨u, A, l, hW, rfl⟩ := hW
  · exact ⟨le_rfl, le_rfl⟩
  have hA : Δ ^ u * A * (Δ ^ u)⁻¹ ∈ simples S Δ := by
    have := h.isGarside.isSimple_conj_zpow (-u) (hW.1 A (by simp)).1
    rwa [zpow_neg, inv_inv] at this
  have key := bounds_of_simples h u (l := l ++ [Δ ^ u * A * (Δ ^ u)⁻¹]) fun C hC => by
    rcases List.mem_append.1 hC with hC | hC
    · exact (hW.1 C (List.mem_cons_of_mem _ hC)).1
    · exact List.mem_singleton.1 hC ▸ hA
  have e : Δ ^ u * (l ++ [Δ ^ u * A * (Δ ^ u)⁻¹]).prod =
      (Δ ^ u * A * (Δ ^ u)⁻¹)⁻¹ * W * (Δ ^ u * A * (Δ ^ u)⁻¹) := by
    rw [hW.2.2, List.prod_append, List.prod_singleton, List.prod_cons]
    group
  rw [e, List.length_append, List.length_singleton] at key
  rwa [h.inf_eq_of_isLeftCanonicalForm hW, h.sup_eq_of_isLeftCanonicalForm hW, List.length_cons]

/-- A decycling does not lower the infimum, and it does not raise the supremum. -/
theorem bounds_of_isDecycling (h : Hyp S Δ ℓ) {W W' : G} (hW : IsDecycling S Δ W W') :
    inf S Δ W ≤ inf S Δ W' ∧ sup S Δ W' ≤ sup S Δ W := by
  obtain ⟨u, -, rfl⟩ | ⟨u, l, A, hW, rfl⟩ := hW
  · exact ⟨le_rfl, le_rfl⟩
  have hA : (Δ ^ u)⁻¹ * A * Δ ^ u ∈ simples S Δ :=
    h.isGarside.isSimple_conj_zpow u (hW.1 A (by simp)).1
  have key := bounds_of_simples h u (l := (Δ ^ u)⁻¹ * A * Δ ^ u :: l) fun C hC => by
    rcases List.mem_cons.1 hC with rfl | hC
    · exact hA
    · exact (hW.1 C (List.mem_append_left _ hC)).1
  have e : Δ ^ u * ((Δ ^ u)⁻¹ * A * Δ ^ u :: l).prod = A * W * A⁻¹ := by
    rw [hW.2.2, List.prod_append, List.prod_singleton, List.prod_cons]
    group
  rw [e, List.length_cons] at key
  rwa [h.inf_eq_of_isLeftCanonicalForm hW, h.sup_eq_of_isLeftCanonicalForm hW, List.length_append,
    List.length_singleton]

/-! ### Iterates repeat -/

/-- Let `f` never lower the infimum and never raise the supremum. Then the `M`-th iterate of `f`
on `W` occurs again later, as soon as `M` is at least the number of elements between the powers
of `Δ` given by the infimum and the supremum of `W`. -/
theorem exists_lt_iterate_eq (h : Hyp S Δ ℓ) {f : G → G}
    (hf : ∀ W, inf S Δ W ≤ inf S Δ (f W) ∧ sup S Δ (f W) ≤ sup S Δ W) {W : G} {M : ℕ}
    (hM : {V : G | (Δ ^ inf S Δ W)⁻¹ * V ∈ Submonoid.closure S ∧
      V⁻¹ * Δ ^ sup S Δ W ∈ Submonoid.closure S}.ncard ≤ M) : ∃ j, M < j ∧ f^[M] W = f^[j] W := by
  have hmem : ∀ k, f^[k] W ∈ {V : G | (Δ ^ inf S Δ W)⁻¹ * V ∈ Submonoid.closure S ∧
      V⁻¹ * Δ ^ sup S Δ W ∈ Submonoid.closure S} := fun k => by
    simp only [Set.mem_ofPred_eq, ← h.le_inf_iff, ← h.sup_le_iff]
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (hf _).1, (hf _).2.trans ih.2⟩
  obtain ⟨i, hi, j, hj, hij, heq⟩ : ∃ i ∈ Finset.range (M + 1), ∃ j ∈ Finset.range (M + 1),
      i ≠ j ∧ f^[i] W = f^[j] W := by
    refine Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := (h.finite_between _ _).toFinset) ?_
      fun k _ => (h.finite_between _ _).mem_toFinset.2 (hmem k)
    rw [← Set.ncard_eq_toFinset_card _ (h.finite_between _ _), Finset.card_range]
    omega
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (by omega)
  rw [Finset.mem_range] at hi
  refine ⟨M - i + j, by omega, ?_⟩
  conv_lhs => rw [show M = M - i + i by omega, Function.iterate_add_apply, heq]
  rw [Function.iterate_add_apply]

/-! ### The greatest infimum and the least supremum -/

/-- **The step of ElRifai and Morton.** Suppose that a positive `a` conjugates `W` to an element
of greater infimum. Then a shorter positive element conjugates the cycling of `W` to an element
of infimum greater than that of `W`. -/
theorem exists_shorter_of_isCycling (h : Hyp S Δ ℓ) {W W' a : G} (hW : IsCycling S Δ W W')
    (ha : a ∈ Submonoid.closure S) (haW : Le S (Δ ^ (inf S Δ W + 1)) (a * W * a⁻¹)) :
    ∃ b ∈ Submonoid.closure S, ℓ b < ℓ a ∧ Le S (Δ ^ (inf S Δ W + 1)) (b * W' * b⁻¹) := by
  obtain ⟨u, hW, rfl⟩ | ⟨u, A, l, hW, rfl⟩ := hW
  · -- a power of `Δ` has no conjugate of greater infimum, because of the length
    exfalso
    have hlen := h.len_le_of_le haW
    rw [h.inf_eq_of_isLeftCanonicalForm hW, h.len_mul, h.len_mul, h.len_inv, hW.2.2, List.prod_nil,
      mul_one, h.len_zpow, h.len_zpow] at hlen
    linarith [h.len_delta_pos]
  rw [h.inf_eq_of_isLeftCanonicalForm hW] at haW ⊢
  obtain ⟨hgreedy, hΔ, hWeq⟩ := h.isLeftCanonicalForm_iff.1 hW
  have hA := hgreedy.isSimple A (by simp)
  -- `Δ` is a prefix of `(Δ ^ u)⁻¹ * a * Δ ^ u * A`
  have h₁ : Le S Δ ((Δ ^ u)⁻¹ * a * Δ ^ u * (A :: l).prod) := by
    have := Le.trans haW (prefix_mul_right _ ha)
    rw [zpow_add_one, inv_mul_cancel_right, hWeq] at this
    have e : Δ⁻¹ * ((Δ ^ u)⁻¹ * a * Δ ^ u * (A :: l).prod) =
        (Δ ^ u * Δ)⁻¹ * (a * (Δ ^ u * (A :: l).prod)) := by group
    rw [Le, e]
    exact this
  have h₂ := h.isGarside.prefix_mul_head (h.isGarside.conj_zpow_mem u ha)
    (list_prod_mem_of_isSimple hgreedy.isSimple) (h.isGarside.isHead_prod_of_isGreedy hgreedy)
    h.isGarside.isSimple_delta h₁
  refine ⟨Δ⁻¹ * a * (Δ ^ u * A * (Δ ^ u)⁻¹), ?_, ?_, ?_⟩
  · have := h.zpow_conj_mem u h₂
    have e : Δ⁻¹ * a * (Δ ^ u * A * (Δ ^ u)⁻¹) =
        Δ ^ u * (Δ⁻¹ * ((Δ ^ u)⁻¹ * a * Δ ^ u * A)) * (Δ ^ u)⁻¹ := by group
    rw [e]
    exact this
  · have hlen : ℓ A < ℓ Δ := lt_of_not_ge fun hge =>
      hΔ A (by simp) (h.eq_of_le_of_len_le hA.2 hge)
    simp only [h.len_mul, h.len_inv]
    linarith
  · have := zpow_le_conj_zpow h haW (-1)
    have e : Δ⁻¹ * a * (Δ ^ u * A * (Δ ^ u)⁻¹) *
        ((Δ ^ u * A * (Δ ^ u)⁻¹)⁻¹ * W * (Δ ^ u * A * (Δ ^ u)⁻¹)) *
        (Δ⁻¹ * a * (Δ ^ u * A * (Δ ^ u)⁻¹))⁻¹ =
        Δ ^ (-1 : ℤ) * (a * W * a⁻¹) * (Δ ^ (-1 : ℤ))⁻¹ := by group
    rwa [e]

/-- Let `f` be a cycling function up to conjugation by powers of `Δ`. If a positive element
conjugates `W` to an element of infimum at least `r`, where `r` exceeds the infimum of `W` by at
most `1`, then some iterate of `f` on `W` has infimum at least `r`. -/
theorem exists_le_inf_iterate (h : Hyp S Δ ℓ) {f : G → G}
    (hf : ∀ W, ∃ m : ℤ, IsCycling S Δ W (Δ ^ m * f W * (Δ ^ m)⁻¹)) (n : ℕ) {W a : G} {r : ℤ}
    (ha : a ∈ Submonoid.closure S) (hn : ℓ a < n) (hr : r ≤ inf S Δ W + 1)
    (haW : Le S (Δ ^ r) (a * W * a⁻¹)) : ∃ k, r ≤ inf S Δ (f^[k] W) := by
  induction n generalizing W a with
  | zero => exact absurd (h.len_nonneg ha).1 (not_le.2 (by simpa using hn))
  | succ n ih =>
    by_cases hrW : r ≤ inf S Δ W
    · exact ⟨0, hrW⟩
    obtain rfl : r = inf S Δ W + 1 := by omega
    obtain ⟨m, hm⟩ := hf W
    obtain ⟨b, hb, hba, hbW⟩ := exists_shorter_of_isCycling h hm ha haW
    have hbound := (bounds_of_isCycling h hm).1
    rw [inf_conj_zpow h] at hbound
    obtain ⟨k, hk⟩ := ih (W := f W) (h.isGarside.conj_zpow_mem m hb)
      (by simp only [h.len_mul, h.len_inv]; push_cast at hn; linarith) (by omega) (by
        have := zpow_le_conj_zpow h hbW (-m)
        have e : (Δ ^ m)⁻¹ * b * Δ ^ m * f W * ((Δ ^ m)⁻¹ * b * Δ ^ m)⁻¹ =
            Δ ^ (-m) * (b * (Δ ^ m * f W * (Δ ^ m)⁻¹) * b⁻¹) * (Δ ^ (-m))⁻¹ := by group
        rwa [e])
    exact ⟨k + 1, hk⟩

/-- **Cycling up to a repeat reaches the greatest infimum** (ElRifai and Morton). Let `f` be a
cycling function up to conjugation by powers of `Δ`. If an iterate of `f` on `W` occurs again
later, then its infimum is the greatest one in the conjugacy class of `W`. -/
theorem inf_le_of_iterate_eq (h : Hyp S Δ ℓ) {f : G → G}
    (hf : ∀ W, ∃ m : ℤ, IsCycling S Δ W (Δ ^ m * f W * (Δ ^ m)⁻¹)) {W V : G} {i j : ℕ}
    (hij : i < j) (hrep : f^[i] W = f^[j] W) (hV : IsConj (f^[i] W) V) :
    inf S Δ V ≤ inf S Δ (f^[i] W) := by
  generalize hX : f^[i] W = X at hV hrep ⊢
  have hper : Function.IsPeriodicPt f (j - i) X := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hX, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hij.le, ← hrep, hX]
  have hmono : Monotone fun k => inf S Δ (f^[k] X) := monotone_nat_of_le_succ fun k => by
    obtain ⟨m, hm⟩ := hf (f^[k] X)
    have := (bounds_of_isCycling h hm).1
    rwa [inf_conj_zpow h, ← Function.iterate_succ_apply' f] at this
  by_contra hlt
  obtain ⟨g, rfl⟩ := isConj_iff.1 hV
  obtain ⟨t, ht, -⟩ := h.exists_pow_mul_mem_both g
  have h₁ : Le S (Δ ^ (inf S Δ X + 1)) (Δ ^ t * g * X * (Δ ^ t * g)⁻¹) := by
    have := zpow_le_conj_zpow h (h.le_inf_iff.1 (not_le.1 hlt)) t
    have e : Δ ^ t * g * X * (Δ ^ t * g)⁻¹ = Δ ^ (t : ℤ) * (g * X * g⁻¹) * (Δ ^ (t : ℤ))⁻¹ := by
      group
    rwa [e]
  obtain ⟨k, hk⟩ := exists_le_inf_iterate h hf ((ℓ (Δ ^ t * g)).toNat + 1) ht
    (by push_cast; linarith [Int.self_le_toNat (ℓ (Δ ^ t * g))]) le_rfl h₁
  have h₂ := hmono (Nat.le_mul_of_pos_left k (Nat.sub_pos_of_lt hij))
  simp only [(hper.mul_const k).eq] at h₂
  omega

/-- The cycling of `W`, an element of infimum `p`, is its conjugate by `Δ ^ p * x * (Δ ^ p)⁻¹`,
where `x` is the head of `(Δ ^ p)⁻¹ * W`. -/
theorem isCycling_of_isHead (h : Hyp S Δ ℓ) {W x : G} {p : ℤ} (hp : inf S Δ W = p)
    (hx : IsHead (Submonoid.closure S) Δ ((Δ ^ p)⁻¹ * W) x) :
    IsCycling S Δ W ((Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹)) := by
  obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm W
  obtain rfl : u = p := (h.inf_eq_of_isLeftCanonicalForm hW).symm.trans hp
  obtain ⟨hgreedy, -, hWeq⟩ := h.isLeftCanonicalForm_iff.1 hW
  rw [hWeq, inv_mul_cancel_left] at hx
  cases l with
  | nil =>
    obtain rfl : x = 1 := h.isGarside.prefix_antisymm hx.2.1 (prefix_one_iff.2 hx.1.1)
    exact Or.inl ⟨u, hW, by group⟩
  | cons A l =>
    obtain rfl := h.isGarside.isHead_unique hx (h.isGarside.isHead_prod_of_isGreedy hgreedy)
    exact Or.inr ⟨u, x, l, hW, rfl⟩

/-- **Duality of cycling and decycling.** If `W'` is the decycling of `W`, then the conjugate of
`W'⁻¹` by `Δ` is the cycling of `W⁻¹`. -/
theorem isCycling_inv_of_isDecycling (h : Hyp S Δ ℓ) {W W' : G} (hW : IsDecycling S Δ W W') :
    IsCycling S Δ W⁻¹ (Δ⁻¹ * W'⁻¹ * Δ) := by
  obtain ⟨u, hW, rfl⟩ | ⟨u, l, B, hW, rfl⟩ := hW
  · have hWeq : W' = Δ ^ u := by simpa using hW.2.2
    refine Or.inl ⟨-u, ⟨by simp, List.IsChain.nil, ?_⟩, ?_⟩
    · rw [hWeq, List.prod_nil, mul_one, zpow_neg]
    · rw [hWeq]
      group
  · obtain ⟨hgreedy, -, hWeq⟩ := h.isLeftCanonicalForm_iff.1 hW
    have hinf : inf S Δ W⁻¹ = -(u + (l.length + 1 : ℕ)) := by
      have := sup_eq_neg_inf_inv h W
      rw [h.sup_eq_of_isLeftCanonicalForm hW, List.length_append, List.length_singleton] at this
      omega
    have hB := isHead_conj_zpow h.isGarside (-(u + (l.length + 1 : ℕ)))
      (isHead_inv_prod_mul_pow h.isGarside hgreedy)
    have e₁ : (Δ ^ (-(u + (l.length + 1 : ℕ))))⁻¹ * ((l ++ [B]).prod⁻¹ * Δ ^ (l.length + 1)) *
        Δ ^ (-(u + (l.length + 1 : ℕ))) = (Δ ^ (-(u + (l.length + 1 : ℕ))))⁻¹ * W⁻¹ := by
      rw [hWeq, ← zpow_natCast Δ (l.length + 1)]
      group
    rw [e₁] at hB
    have key := isCycling_of_isHead h hinf hB
    have e₂ : Δ ^ (-(u + (l.length + 1 : ℕ))) * ((Δ ^ (-(u + (l.length + 1 : ℕ))))⁻¹ * (B⁻¹ * Δ) *
        Δ ^ (-(u + (l.length + 1 : ℕ)))) * (Δ ^ (-(u + (l.length + 1 : ℕ))))⁻¹ = B⁻¹ * Δ := by
      generalize Δ ^ (-(u + (l.length + 1 : ℕ))) = D
      group
    have e₃ : (B⁻¹ * Δ)⁻¹ * W⁻¹ * (B⁻¹ * Δ) = Δ⁻¹ * (B * W * B⁻¹)⁻¹ * Δ := by group
    rwa [e₂, e₃] at key

/-- **Decycling up to a repeat reaches the least supremum** (ElRifai and Morton). -/
theorem sup_le_of_iterate_eq (h : Hyp S Δ ℓ) {d : G → G} (hd : ∀ W, IsDecycling S Δ W (d W))
    {W V : G} {i j : ℕ} (hij : i < j) (hrep : d^[i] W = d^[j] W) (hV : IsConj (d^[i] W) V) :
    sup S Δ (d^[i] W) ≤ sup S Δ V := by
  have hinv : ∀ k, (d^[k] W)⁻¹ = (fun X => (d X⁻¹)⁻¹)^[k] W⁻¹ := fun k =>
    (show Function.Semiconj (·⁻¹) d fun X => (d X⁻¹)⁻¹ from fun X => by
      simp only [inv_inv]).iterate_right k W
  obtain ⟨g, hg⟩ := isConj_iff.1 hV
  have key := inf_le_of_iterate_eq h (f := fun X => (d X⁻¹)⁻¹) (V := V⁻¹)
    (fun X => ⟨-1, by simpa using isCycling_inv_of_isDecycling h (hd X⁻¹)⟩) hij
    (by rw [← hinv, ← hinv, hrep]) (by
      rw [← hinv]
      exact isConj_iff.2 ⟨g, by rw [← hg]; group⟩)
  rw [sup_eq_neg_inf_inv h, sup_eq_neg_inf_inv h V, hinv]
  exact neg_le_neg key

/-- The iterates of a function that sends every element to a conjugate are conjugates. -/
theorem isConj_iterate {f : G → G} (hf : ∀ W, IsConj W (f W)) (k : ℕ) (W : G) :
    IsConj W (f^[k] W) := by
  induction k with
  | zero => exact IsConj.refl W
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

/-- An element is conjugate to its cycling. -/
theorem isConj_of_isCycling {W W' : G} (hW : IsCycling S Δ W W') : IsConj W W' := by
  obtain ⟨u, -, rfl⟩ | ⟨u, A, l, -, rfl⟩ := hW
  · exact IsConj.refl _
  · exact isConj_iff.2 ⟨_, by rw [inv_inv]⟩

/-- An element is conjugate to its decycling. -/
theorem isConj_of_isDecycling {W W' : G} (hW : IsDecycling S Δ W W') : IsConj W W' := by
  obtain ⟨u, -, rfl⟩ | ⟨u, l, A, -, rfl⟩ := hW
  · exact IsConj.refl _
  · exact isConj_iff.2 ⟨A, rfl⟩

/-- **Cycling up to a repeat and then decycling up to a repeat leads into the super summit
set**, for a cycling function `c` and a decycling function `d`. -/
theorem iterate_mem_superSummitSet (h : Hyp S Δ ℓ) {c d : G → G}
    (hc : ∀ W, IsCycling S Δ W (c W)) (hd : ∀ W, IsDecycling S Δ W (d W)) {W : G}
    {i j k l : ℕ} (hij : i < j) (hrep : c^[i] W = c^[j] W) (hkl : k < l)
    (hrep' : d^[k] (c^[i] W) = d^[l] (c^[i] W)) : d^[k] (c^[i] W) ∈ superSummitSet S Δ W := by
  have hcW := isConj_iterate (fun W => isConj_of_isCycling (hc W)) i W
  have hdW := isConj_iterate (fun W => isConj_of_isDecycling (hd W)) k (c^[i] W)
  refine ⟨hcW.trans hdW, fun V hV => ?_, fun V hV => ?_⟩
  · refine (inf_le_of_iterate_eq h (fun W => ⟨0, by simpa using hc W⟩) hij hrep
      (hcW.symm.trans hV)).trans ?_
    have hmono : Monotone fun m => inf S Δ (d^[m] (c^[i] W)) := monotone_nat_of_le_succ fun m => by
      rw [Function.iterate_succ_apply']
      exact (bounds_of_isDecycling h (hd _)).1
    exact hmono (Nat.zero_le k)
  · exact sup_le_of_iterate_eq h hd hkl hrep' ((hcW.trans hdW).symm.trans hV)

end SharedLemmas.BraidConjugacy
