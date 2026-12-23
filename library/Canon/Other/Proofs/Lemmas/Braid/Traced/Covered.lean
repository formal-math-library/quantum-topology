import Canon.Other.Proofs.Lemmas.Braid.Traced.FullTwist
import Canon.Other.Proofs.Lemmas.Braid.Traced.Interchange
import Canon.Other.Proofs.Lemmas.Braid.Traced.Labels

/-!
# Traced braids whose closed strands reach the open ends

When every closed strand of a traced braid reaches an open end, a consistent labelling is
determined by the labels at the open ends. Minima and crossings keep this property, and so does a
maximum that does not close the two ends of one strand. Every traced braid is equivalent to one
where the strands at the bottom of the open positions go straight to the tops of closed ones.

## Main definitions

* `Canon.TracedBraid.IsCovered`: every closed strand reaches an open end.
* `Canon.TracedBraid.IsLinked`: the first open tops are reached from other open ends alone.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p i j M : ℕ} {x : Σ n, BraidGroup n}

/-- Every closed strand reaches an open top. -/
def IsCovered (p : ℕ) (x : Σ n, BraidGroup n) : Prop :=
  ∀ q < x.1, ∃ k : ℕ, (⇑(strandPerm x.1 x.2))^[k] q < p

/-- The tops of the first `p` of `M` open strands are reached from the other open bottoms. -/
def IsLinked (p M : ℕ) (x : Σ n, BraidGroup n) : Prop :=
  ∀ q < x.1, strandPerm x.1 x.2 q < p → p ≤ q ∧ q < M

theorem isCovered_self (x : Σ n, BraidGroup n) : IsCovered x.1 x :=
  fun _ hq => ⟨0, hq⟩

/-- Consistent labellings of a covered braid with the same open tops are equal. -/
theorem IsCovered.eq_of_tops {κ : Type*} (h : IsCovered p x) {f g : ℕ → κ}
    (hf : IsConsistent p (x, f)) (hg : IsConsistent p (x, g)) (e : ∀ q < p, f q = g q) {q : ℕ}
    (hq : q < x.1) : f q = g q := by
  obtain ⟨k, hk⟩ := h q hq
  clear h
  induction k generalizing q with
  | zero => exact e q hk
  | succ k ih =>
    rcases Nat.lt_or_ge q p with hp | hp
    · exact e q hp
    · refine ((hf q hp hq).symm.trans ?_).trans (hg q hp hq)
      exact ih (strandPerm_lt _ hq) (by simpa [Function.iterate_succ_apply] using hk)

/-- A change that takes first returns to open ends to open ends keeps covering. -/
theorem IsCovered.of_next (h : IsCovered p x) {y : Σ n, BraidGroup n} {p' : ℕ}
    (hnext : ∀ q < x.1, p ≤ q → strandPerm x.1 x.2 q < p → strandPerm y.1 y.2 q < p')
    (hclosed : ∀ q < x.1, p ≤ q → p ≤ strandPerm x.1 x.2 q →
      strandPerm y.1 y.2 q = strandPerm x.1 x.2 q)
    {q : ℕ} (hq : q < x.1) (hpq : p ≤ q) : ∃ k : ℕ, (⇑(strandPerm y.1 y.2))^[k] q < p' := by
  obtain ⟨k, hk⟩ := h q hq
  induction k generalizing q with
  | zero => exact absurd hk (not_lt.2 hpq)
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    rcases Nat.lt_or_ge (strandPerm x.1 x.2 q) p with h1 | h1
    · exact ⟨1, by simpa using hnext q hq hpq h1⟩
    · obtain ⟨k', hk'⟩ := ih (strandPerm_lt _ hq) h1 hk
      exact ⟨k' + 1, by rwa [Function.iterate_succ_apply, hclosed q hq hpq h1]⟩

theorem strandPerm_letter_mem (hi : i + 1 < p) (hn : p ≤ n) (o : Bool) (q : ℕ) :
    (q < p → strandPerm n (letter n i o) q < p) ∧ (p ≤ q → strandPerm n (letter n i o) q = q) := by
  rw [strandPerm_letter (by omega), Equiv.swap_apply_def]
  constructor <;> intro h <;> split_ifs <;> omega

theorem IsCovered.above (h : IsCovered p x) (hi : i + 1 < p) (hp : p ≤ x.1) (o : Bool) :
    IsCovered p (above i o x) := by
  intro q hq
  rcases Nat.lt_or_ge q p with hqp | hqp
  · exact ⟨0, hqp⟩
  · refine h.of_next (y := TracedBraid.above i o x) (fun r _ _ hr => ?_) (fun r _ _ hr => ?_) hq hqp
    · show strandPerm x.1 (letter x.1 i o * x.2) r < p
      rw [map_mul, Equiv.Perm.mul_apply]
      exact (strandPerm_letter_mem hi hp o _).1 hr
    · show strandPerm x.1 (letter x.1 i o * x.2) r = _
      rw [map_mul, Equiv.Perm.mul_apply]
      exact (strandPerm_letter_mem hi hp o _).2 hr

theorem IsCovered.below (h : IsCovered p x) (hj : j + 1 < p) (hp : p ≤ x.1) (o : Bool) :
    IsCovered p (below j o x) := by
  intro q hq
  rcases Nat.lt_or_ge q p with hqp | hqp
  · exact ⟨0, hqp⟩
  · have e : ∀ r, p ≤ r → strandPerm x.1 (TracedBraid.below j o x).2 r = strandPerm x.1 x.2 r :=
        fun r hr => by
      simp [TracedBraid.below, (strandPerm_letter_mem hj hp o r).2 hr]
    exact h.of_next (y := TracedBraid.below j o x) (fun r _ hr h1 => (e r hr).trans_lt h1)
      (fun r _ hr _ => e r hr) hq hqp

theorem strandPerm_path_inv {a b : ℕ} (hab : a ≤ b) (hb : b < n) (y : ℕ) :
    (strandPerm n (path n a b))⁻¹ y = if y = b then a else if a ≤ y ∧ y < b then y + 1 else y := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, strandPerm_path hab hb]
  split_ifs <;> first | contradiction | omega

theorem IsCovered.cup (h : IsCovered p x) (hi : i ≤ p) (hj : j ≤ p) (hp : p ≤ x.1) :
    IsCovered (p + 1) (cup i j x) := by
  obtain ⟨n, β⟩ := x
  replace hp : p ≤ n := hp
  intro q hq
  rcases Nat.lt_or_ge q (p + 1) with hqp | hqp
  · exact ⟨0, hqp⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [TracedBraid.cup] at hq hp
  obtain ⟨k, hk⟩ := h r (show r < n by omega)
  have e : ∀ r < n, p ≤ r → strandPerm (n + 1) (TracedBraid.cup i j ⟨n, β⟩).2 (r + 1) =
      strandPerm (n + 1) (path (n + 1) 0 i) (strandPerm n β r + 1) := fun r hr hpr => by
    simp only [TracedBraid.cup, map_mul, map_inv, Equiv.Perm.mul_apply]
    rw [strandPerm_path_inv (Nat.zero_le _) (by omega), if_neg (by omega), if_neg (by omega),
      strandPerm_shift_succ]
  have e' : ∀ y, p ≤ y → y < n → strandPerm (n + 1) (path (n + 1) 0 i) (y + 1) = y + 1 := by
    intro y hy hyn
    rw [strandPerm_path (Nat.zero_le _) (by omega), if_neg (by omega), if_neg (by omega)]
  induction k generalizing r with
  | zero => exact absurd hk (show ¬r < p by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    rcases Nat.lt_or_ge (strandPerm n β r) p with h1 | h1
    · refine ⟨1, ?_⟩
      show strandPerm (n + 1) (TracedBraid.cup i j ⟨n, β⟩).2 (r + 1) < p + 1
      rw [e r (by omega) (by omega), strandPerm_path (Nat.zero_le _) (by omega)]
      split_ifs <;> omega
    · have hlt := strandPerm_lt β (show r < n by omega)
      obtain ⟨k', hk'⟩ := ih (strandPerm n β r) (Nat.succ_lt_succ hlt) (Nat.succ_le_succ h1) hk
      refine ⟨k' + 1, ?_⟩
      show (⇑(strandPerm (n + 1) (TracedBraid.cup i j ⟨n, β⟩).2))^[k' + 1] (r + 1) < p + 1
      rw [Function.iterate_succ_apply, e r (by omega) (by omega), e' _ h1 hlt]
      exact hk'

/-- A maximum keeps covering if the top that it closes comes from another open bottom. -/
theorem IsCovered.cap (h : IsCovered p x) (hi : i < p) (hj : j < p) (hp : p ≤ x.1)
    (hdirect : ∀ q < x.1, strandPerm x.1 x.2 q = i → q < p ∧ q ≠ j) :
    IsCovered (p - 1) (cap p i j x) := by
  obtain ⟨n, β⟩ := x
  replace hp : p ≤ n := hp
  intro q hq
  rcases Nat.lt_or_ge q (p - 1) with hqp | hqp
  · exact ⟨0, hqp⟩
  set y := TracedBraid.cap p i j ⟨n, β⟩ with hy
  have hπ : ∀ r, strandPerm y.1 y.2 r = strandPerm n (path n i (p - 1))
      (strandPerm n β ((strandPerm n (path n j (p - 1)))⁻¹ r)) := fun r => by
    show strandPerm n (path n i (p - 1) * β * (path n j (p - 1))⁻¹) r = _
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hopen : ∀ t, t < p → t ≠ i → strandPerm n (path n i (p - 1)) t < p - 1 := fun t ht ht' => by
    rw [strandPerm_path (show i ≤ p - 1 by omega) (show p - 1 < n by omega), if_neg ht']
    split_ifs <;> omega
  have hfix : ∀ t, p ≤ t → strandPerm n (path n i (p - 1)) t = t := fun t ht => by
    rw [strandPerm_path (show i ≤ p - 1 by omega) (show p - 1 < n by omega), if_neg (by omega),
      if_neg (by omega)]
  have hback : ∀ t, p ≤ t → (strandPerm n (path n j (p - 1)))⁻¹ t = t := fun t ht => by
    rw [strandPerm_path_inv (show j ≤ p - 1 by omega) (show p - 1 < n by omega), if_neg (by omega),
      if_neg (by omega)]
  have main : ∀ r < n, p ≤ r → ∃ k : ℕ, (⇑(strandPerm y.1 y.2))^[k] r < p - 1 := fun r hr hpr =>
    h.of_next (y := y)
      (fun s hs hps h1 => by
        rw [hπ, hback s hps]
        exact hopen _ h1 fun e => absurd (hdirect s hs e).1 (not_lt.2 hps))
      (fun s hs hps h1 => by rw [hπ, hback s hps, hfix _ h1]) hr hpr
  rcases Nat.eq_or_lt_of_le hqp with rfl | hqp'
  · have e : strandPerm y.1 y.2 (p - 1) =
        strandPerm n (path n i (p - 1)) (strandPerm n β j) := by
      rw [hπ, strandPerm_path_inv (show j ≤ p - 1 by omega) (show p - 1 < n by omega), if_pos rfl]
    rcases Nat.lt_or_ge (strandPerm n β j) p with h1 | h1
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one, e]
      exact hopen _ h1 fun e' => (hdirect j (show j < n by omega) e').2 rfl
    · obtain ⟨k, hk⟩ := main _ (strandPerm_lt β (show j < n by omega)) h1
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply, e, hfix _ h1]⟩
  · exact main q hq (by omega)

/-- A crossing keeps covering. -/
theorem IsCovered.crossing (h : IsCovered p x) {a b : Bool} (o : Bool)
    (hi : i + (downCount a + downCount b) ≤ p) (hj : j + (upCount a + upCount b) ≤ p)
    (hp : p ≤ x.1) : IsCovered p (crossing p i j a b o x) := by
  cases a <;> cases b <;> cases o <;>
    simp only [downCount, upCount, cond_true, cond_false] at hi hj
  · exact h.above (by omega) hp _
  · exact h.above (by omega) hp _
  · exact h
  · have h₂ := (h.cup (i := i) (j := j) (by omega) (by omega) hp).above (i := i) (by omega)
      (show p + 1 ≤ x.1 + 1 by omega) false
    refine h₂.cap (i := i + 1) (j := j + 1) (by omega) (by omega) (show p + 1 ≤ x.1 + 1 by omega)
      fun q hq e => ?_
    have hn : i + 1 < x.1 + 1 := by omega
    change strandPerm (x.1 + 1) (letter (x.1 + 1) i false * (path (x.1 + 1) 0 i *
      shift 1 (le_of_eq (add_comm 1 x.1)) x.2 * (path (x.1 + 1) 0 j)⁻¹)) q = _ at e
    rw [map_mul, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, strandPerm_letter hn] at e
    obtain rfl : q = j := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right,
        ← Equiv.eq_symm_apply (e := strandPerm (x.1 + 1) (path (x.1 + 1) 0 i)),
            ← Equiv.Perm.inv_def,
        strandPerm_path_inv (b := i) (Nat.zero_le _) (by omega), if_pos rfl] at e
      rw [Equiv.Perm.inv_eq_iff_eq.1 ((strandPerm _ _).injective
          (e.trans (strandPerm_shift_zero (le_of_eq (add_comm 1 x.1)) x.2).symm)),
        strandPerm_path (Nat.zero_le _) (by omega), if_pos rfl]
    exact ⟨by omega, by omega⟩
  · have h₂ := (h.cup (i := i + 1) (j := j + 1) (by omega) (by omega) hp).above (i := i) (by omega)
      (show p + 1 ≤ x.1 + 1 by omega) true
    refine h₂.cap (i := i) (j := j) (by omega) (by omega) (show p + 1 ≤ x.1 + 1 by omega)
      fun q hq e => ?_
    have hn : i + 1 < x.1 + 1 := by omega
    change strandPerm (x.1 + 1) (letter (x.1 + 1) i true * (path (x.1 + 1) 0 (i + 1) *
      shift 1 (le_of_eq (add_comm 1 x.1)) x.2 * (path (x.1 + 1) 0 (j + 1))⁻¹)) q = _ at e
    rw [map_mul, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, strandPerm_letter hn] at e
    obtain rfl : q = j + 1 := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
        ← Equiv.eq_symm_apply (e := strandPerm (x.1 + 1) (path (x.1 + 1) 0 (i + 1))),
        ← Equiv.Perm.inv_def, strandPerm_path_inv (b := i + 1) (Nat.zero_le _) (by omega),
            if_pos rfl] at e
      rw [Equiv.Perm.inv_eq_iff_eq.1 ((strandPerm _ _).injective
          (e.trans (strandPerm_shift_zero (le_of_eq (add_comm 1 x.1)) x.2).symm)),
        strandPerm_path (Nat.zero_le _) (by omega), if_pos rfl]
    exact ⟨by omega, by omega⟩
  · exact h
  · exact h.below (by omega) hp _
  · exact h.below (by omega) hp _

/-- The condition of a maximum on a linked braid. -/
theorem IsLinked.direct (h : IsLinked p M x) (hi : i < p) (hj : j < p) :
    ∀ q < x.1, strandPerm x.1 x.2 q = i → q < M ∧ q ≠ j := fun q hq e => by
  have := h q hq (e ▸ hi)
  exact ⟨this.2, by omega⟩

/-- A maximum among the first strands keeps the others linked to them. -/
theorem IsLinked.cap (h : IsLinked p M x) (hi : i < p) (hj : j < p) (hp : p ≤ M) (hM : M ≤ x.1) :
    IsLinked (p - 1) (M - 1) (cap M i j x) := by
  obtain ⟨n, β⟩ := x
  intro q hq e
  change q < n at hq
  change strandPerm n (path n i (M - 1) * β * (path n j (M - 1))⁻¹) q < p - 1 at e
  rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at e
  replace hM : M ≤ n := hM
  rw [strandPerm_path (show i ≤ M - 1 by omega) (show M - 1 < n by omega)] at e
  set r := (strandPerm n (path n j (M - 1)))⁻¹ q with hr
  have hr' := hr
  rw [strandPerm_path_inv (show j ≤ M - 1 by omega) (show M - 1 < n by omega)] at hr'
  have hrn : r < n := by
    rw [hr, ← map_inv]
    exact strandPerm_lt _ hq
  by_cases hπ : strandPerm n β r < p
  · have := h r hrn hπ
    split_ifs at hr' <;> first | contradiction | omega
  · exfalso
    split_ifs at e <;> first | contradiction | omega

theorem strandPerm_inclusion {m : ℕ} (h : m ≤ n) (β : BraidGroup m) :
    strandPerm n (inclusion h β) = strandPerm m β := by
  induction β using induction_gen with
  | one => simp
  | gen_mul i β hi ih =>
    simp [ih, inclusion_gen h hi, strandPerm_gen, hi, show i + 1 < n by omega]
  | inv_gen_mul i β hi ih =>
    simp [ih, inclusion_gen h hi, strandPerm_gen, hi, show i + 1 < n by omega]

/-- Bottom positions of the crossed strands move past the block. -/
theorem strandPerm_cross {a q m y : ℕ} (h : a + q + m ≤ n) :
    (y < a → strandPerm n (cross n a q m) y = y) ∧
      (a ≤ y → y < a + m → strandPerm n (cross n a q m) y = y + q) := by
  induction m generalizing a with
  | zero => exact ⟨fun _ => by simp [cross], fun _ _ => by omega⟩
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih (a := a + 1) (by omega)
    simp only [cross, map_mul, Equiv.Perm.mul_apply]
    refine ⟨fun hy => ?_, fun hay hy => ?_⟩
    · rw [h₁ (by omega), strandPerm_path (by omega) (by omega), if_neg (by omega),
        if_neg (by omega)]
    · rcases Nat.eq_or_lt_of_le hay with rfl | hay
      · rw [h₁ (by omega), strandPerm_path (by omega) (by omega), if_pos rfl]
      · rw [h₂ (by omega) (by omega), strandPerm_path (by omega) (by omega), if_neg (by omega),
          if_neg (by omega)]

/-- Every traced braid is equivalent to a linked one. -/
theorem exists_linked (β : BraidGroup n) (hp : p ≤ n) :
    ∃ y : Σ n, BraidGroup n, Equiv p ⟨n, β⟩ y ∧ p ≤ y.1 ∧ IsLinked p y.1 y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, .refl _, hp, fun q hq => absurd hq q.not_lt_zero⟩
  have h : n ≤ n + n := Nat.le_add_right n n
  refine ⟨⟨n + n, inclusion h β * cross (n + n) 0 n n * inclusion h (path n 0 (n - 1) ^ n)⁻¹⟩,
    ((equiv_cross n (M := n + n) (N := n) (a := 0) (q := n) (zero_add n) hp hn h rfl β
      (path n 0 (n - 1) ^ n)⁻¹).trans (.mk_congr (mul_inv_cancel_right _ _))).symm, by simp; omega,
    fun q hq e => ⟨?_, hq⟩⟩
  by_contra hqp
  simp only [map_mul, Equiv.Perm.mul_apply, strandPerm_inclusion] at e
  have hlt := strandPerm_lt (path n 0 (n - 1) ^ n)⁻¹ (show q < n by omega)
  rw [(strandPerm_cross (by omega)).2 (Nat.zero_le _) (by omega),
    strandPerm_apply_of_le β (by omega)] at e
  omega

end Canon.TracedBraid
