import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Net
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The ring of cells at a corner, and parity along the rim of a cell

The cells at a corner form a cycle in which neighbours share a side, and every set of corners of a
cell is left by an even number of its sides.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace SiteNet

variable {N : SiteNet V} {a b c : Fin N.n} {p q : V}

variable (N) in
/-- A cyclic list of the cells at a corner, read as a periodic sequence. -/
structure IsRing (p : V) (k : ℕ) (s : ℕ → Fin N.n) : Prop where
  three_le : 3 ≤ k
  periodic : ∀ i, s (i + k) = s i
  injOn : InjOn s (Iio k)
  mem_cell : ∀ i, p ∈ N.cell (s i)
  adj : ∀ i, N.Adj (s i) (s (i + 1))
  exists_index : ∀ a, p ∈ N.cell a → ∃ i < k, s i = a
  exists_step : ∀ a b, p ∈ N.cell a → p ∈ N.cell b → N.Adj a b →
    ∃ i < k, (s i = a ∧ s (i + 1) = b) ∨ (s i = b ∧ s (i + 1) = a)

variable {k : ℕ} {s : ℕ → Fin N.n}

lemma IsRing.mod_eq (h : N.IsRing p k s) (i : ℕ) : s (i % k) = s i := by
  have : ∀ m j, s (j + m * k) = s j := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro j; rw [Nat.succ_mul, ← add_assoc, h.periodic, ih]
  conv_rhs => rw [← Nat.mod_add_div i k, mul_comm, this]

lemma IsRing.eq_iff (h : N.IsRing p k s) (i j : ℕ) : s i = s j ↔ i % k = j % k := by
  have hk : 0 < k := by have := h.three_le; omega
  refine ⟨fun e => h.injOn (Nat.mod_lt i hk) (Nat.mod_lt j hk) ?_, fun e => ?_⟩
  · rw [h.mod_eq, h.mod_eq, e]
  · rw [← h.mod_eq i, e, h.mod_eq]

/-- A side passes through a ring in at most one step. -/
lemma IsRing.step_unique (h : N.IsRing p k s) {i j : ℕ} (hi : i < k) (hj : j < k)
    (he : (s i = s j ∧ s (i + 1) = s (j + 1)) ∨ (s i = s (j + 1) ∧ s (i + 1) = s j)) : i = j := by
  rcases he with ⟨e, -⟩ | ⟨e, e'⟩
  · exact h.injOn hi hj e
  · rw [h.eq_iff] at e e'
    have := h.three_le
    rw [Nat.mod_eq_of_lt hi] at e
    rw [Nat.mod_eq_of_lt hj] at e'
    rcases Nat.lt_or_ge (j + 1) k with hj1 | hj1
    · rcases Nat.lt_or_ge (i + 1) k with hi1 | hi1
      · rw [Nat.mod_eq_of_lt hj1] at e; rw [Nat.mod_eq_of_lt hi1] at e'; omega
      · rw [show i + 1 = k by omega, Nat.mod_self] at e'
        rw [Nat.mod_eq_of_lt hj1] at e; omega
    · rw [show j + 1 = k by omega, Nat.mod_self] at e
      rcases Nat.lt_or_ge (i + 1) k with hi1 | hi1
      · rw [Nat.mod_eq_of_lt hi1] at e'; omega
      · omega

/-- The other side of a cell at a corner. -/
lemma exists_unique_other (hn : N.Near 6 p) (hp : N.IsCorner p) (hb : p ∈ N.cell b)
    (hab : N.Adj b a) (ha : p ∈ N.cell a) :
    ∃ c, c ≠ a ∧ N.Adj b c ∧ p ∈ N.cell c ∧
      ∀ d, N.Adj b d → p ∈ N.cell d → d = a ∨ d = c := by
  obtain ⟨x, y, hxy, h⟩ := (deep_of_mem_cell hn (by norm_num) hb).exists_two_adj hb hp
  have key : ∀ d, N.Adj b d ∧ p ∈ N.cell d ↔ d = x ∨ d = y := fun d => Set.ext_iff.1 h d
  rcases (key a).1 ⟨hab, ha⟩ with rfl | rfl
  · exact ⟨y, hxy.symm, ((key y).2 (Or.inr rfl)).1, ((key y).2 (Or.inr rfl)).2,
      fun d h1 h2 => (key d).1 ⟨h1, h2⟩⟩
  · exact ⟨x, hxy, ((key x).2 (Or.inl rfl)).1, ((key x).2 (Or.inl rfl)).2,
      fun d h1 h2 => ((key d).1 ⟨h1, h2⟩).symm⟩

/-- The cells at a corner form a ring through any given side there. -/
theorem exists_ring (hn : N.Near 6 p) (hp : N.IsCorner p) (ha : p ∈ N.cell a) (hb : p ∈ N.cell b)
    (hab : N.Adj a b) : ∃ k s, N.IsRing p k s ∧ s 0 = a ∧ s 1 = b := by
  classical
  let D := {e : Fin N.n × Fin N.n // p ∈ N.cell e.1 ∧ p ∈ N.cell e.2 ∧ N.Adj e.1 e.2}
  choose oth hne hadj hmem honly using fun e : D =>
    exists_unique_other hn hp e.2.2.1 e.2.2.2.symm e.2.1
  let ρ : D → D := fun e => ⟨(e.1.2, oth e), e.2.2.1, hmem e, hadj e⟩
  let d₀ : D := ⟨(a, b), ha, hb, hab⟩
  let d : ℕ → D := fun i => ρ^[i] d₀
  let s : ℕ → Fin N.n := fun i => (d i).1.1
  have hsucc : ∀ i, d (i + 1) = ρ (d i) := fun i => Function.iterate_succ_apply' ρ i d₀
  have hnext : ∀ i, (d i).1.2 = s (i + 1) := fun i => by
    change _ = (d (i + 1)).1.1
    rw [hsucc]
  have hs_mem : ∀ i, p ∈ N.cell (s i) := fun i => (d i).2.1
  have hs_adj : ∀ i, N.Adj (s i) (s (i + 1)) := fun i => hnext i ▸ (d i).2.2.2
  have hs_two : ∀ i, s (i + 2) ≠ s i := fun i => by
    have : s (i + 2) = oth (d i) := by
      rw [← hnext (i + 1), hsucc]
    rw [this]
    exact hne (d i)
  have hs_nb : ∀ i x, N.Adj (s (i + 1)) x → p ∈ N.cell x → x = s i ∨ x = s (i + 2) := by
    intro i x hx hpx
    have : s (i + 2) = oth (d i) := by
      rw [← hnext (i + 1), hsucc]
    rw [this]
    exact honly (d i) x (hnext i ▸ hx) hpx
  have hrep : ∃ k, ∃ i < k, s i = s k := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite s
    rcases hij.lt_or_gt with h | h
    exacts [⟨j, i, h, e⟩, ⟨i, j, h, e.symm⟩]
  obtain ⟨k, ⟨i, hik, hi⟩, hinj⟩ : ∃ k, (∃ i < k, s i = s k) ∧ InjOn s (Iio k) :=
    ⟨Nat.find hrep, Nat.find_spec hrep, fun x hx y hy e => by
      by_contra hxy
      rcases Ne.lt_or_gt hxy with h | h
      · exact Nat.find_min hrep hy ⟨x, h, e⟩
      · exact Nat.find_min hrep hx ⟨y, h, e.symm⟩⟩
  obtain rfl : i = 0 := by
    by_contra hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := hs_nb j (s m) (by
      have := (hs_adj m).symm
      rwa [← hm, ← hi] at this) (hs_mem m)
    rcases h with h | h
    · have := hinj (show m < k by omega) (show j < k by omega) h; omega
    · rcases Nat.lt_or_ge (j + 2) k with hlt | hge
      · have hjm := hinj (show m < k by omega) (show j + 2 < k from hlt) h
        exact hs_two (j + 1) (by rw [show j + 1 + 2 = k by omega]; exact hi.symm)
      · have : j + 2 = m + 1 := by simp only [Nat.succ_eq_add_one] at hik; omega
        rw [this] at h
        exact (hs_adj m).1 h
  have hk3 : 3 ≤ k := by
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h | h | h
    · exact absurd hi (by rw [h]; exact (hs_adj 0).1)
    · exact absurd hi.symm (by rw [h]; exact hs_two 0)
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hk1 : s (k + 1) = s 1 := by
    have h := hs_nb (m + 1) (s 1) (by
      rw [show m + 1 + 1 = k by omega, ← hi]; exact hs_adj 0) (hs_mem 1)
    rcases h with h | h
    · have := hinj (show 1 < k by omega) (show m + 1 < k by omega) h; omega
    · rw [show k + 1 = m + 1 + 2 by omega]; exact h.symm
  have hdk : d k = d 0 := Subtype.ext (Prod.ext hi.symm (by rw [hnext, hnext]; exact hk1))
  have hper : ∀ i, s (i + k) = s i := fun i => by
    change (ρ^[i + k] d₀).1.1 = _
    rw [Function.iterate_add_apply, show ρ^[k] d₀ = d₀ from hdk]
  have key : ∀ i, s i ∈ s '' Iio k := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases Nat.lt_or_ge i k with h | h
      · exact ⟨i, h, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [hper]; exact ih j (by omega)
  have hindex : ∀ x, p ∈ N.cell x → ∃ l < k, s l = x := by
    intro x hx
    by_contra hno
    obtain ⟨u, v, ⟨l, hl, rfl⟩, hv, -, hvp, huv⟩ :=
      exists_adj_across hp hn (A := s '' Iio k) (i := a) ⟨0, by simp; omega, rfl⟩ ha
        (fun ⟨i, hi, e⟩ => hno ⟨i, hi, e⟩) hx
    rw [show s l = s (l + (k - 1) + 1) by rw [show l + (k - 1) + 1 = l + k by omega, hper]] at huv
    rcases hs_nb _ v huv hvp with rfl | rfl <;> exact hv (key _)
  refine ⟨k, s, ⟨hk3, hper, hinj, hs_mem, hs_adj, hindex, ?_⟩, rfl, (hnext 0).symm⟩
  intro x y hx hy hxy
  obtain ⟨l, hl, rfl⟩ := hindex x hx
  rw [show s l = s (l + (k - 1) + 1) by rw [show l + (k - 1) + 1 = l + k by omega, hper]] at hxy
  rcases hs_nb _ y hxy hy with rfl | rfl
  · rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact ⟨k - 1, by omega, Or.inr ⟨by rw [zero_add], by
        rw [show k - 1 + 1 = 0 + k by omega, hper]⟩⟩
    · exact ⟨l - 1, by omega, Or.inr ⟨by rw [show l + (k - 1) = l - 1 + k by omega, hper],
        by rw [show l - 1 + 1 = l by omega]⟩⟩
  · exact ⟨l, hl, Or.inl ⟨rfl, by rw [show l + (k - 1) + 2 = l + 1 + k by omega, hper]⟩⟩

open scoped Classical in
/-- An even number of the sides of a cell has exactly one of its corners in a given set. -/
theorem even_card_once (hd : N.Deep c) (P : Finset V)
    (hP : ∀ p ∈ P, p ∈ N.cell c ∧ N.IsCorner p) :
    Even (Finset.univ.filter fun b => N.Adj c b ∧
      (P.filter fun p => p ∈ N.cell b).card = 1).card := by
  let cnt : Fin N.n → ℕ := fun b => if N.Adj c b then (P.filter fun p => p ∈ N.cell b).card else 0
  have h2 : ∀ b, cnt b ≤ 2 := fun b => by
    simp only [cnt]
    split_ifs with h
    · obtain ⟨u, v, -, huv⟩ := hd.exists_two_corners h
      refine (Finset.card_le_card (t := {u, v}) fun x hx => ?_).trans Finset.card_le_two
      rw [Finset.mem_filter] at hx
      have := huv.le ⟨⟨(hP x hx.1).1, hx.2⟩, (hP x hx.1).2⟩
      simpa using this
    · exact Nat.zero_le _
  have hsum : ∑ b, cnt b = 2 * P.card := by
    have hrow : ∀ p ∈ P, (Finset.univ.filter fun b => N.Adj c b ∧ p ∈ N.cell b).card = 2 :=
      fun p hp => by
        obtain ⟨u, v, huv, h⟩ := hd.exists_two_adj (hP p hp).1 (hP p hp).2
        rw [show (Finset.univ.filter fun b => N.Adj c b ∧ p ∈ N.cell b) = {u, v} by
          ext b; simpa using Set.ext_iff.1 h b]
        exact Finset.card_pair huv
    calc ∑ b, cnt b = ∑ b, ∑ p ∈ P, if N.Adj c b ∧ p ∈ N.cell b then 1 else 0 :=
          Finset.sum_congr rfl fun b _ => by
            by_cases h : N.Adj c b <;> simp [cnt, h, Finset.sum_boole]
      _ = ∑ p ∈ P, 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p hp => by rw [Finset.sum_boole]; exact_mod_cast hrow p hp
      _ = 2 * P.card := by simp [mul_comm]
  have hmod : ((Finset.univ.filter fun b => N.Adj c b ∧
      (P.filter fun p => p ∈ N.cell b).card = 1).card : ZMod 2) = ∑ b, (cnt b : ZMod 2) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := h2 b
    by_cases h : N.Adj c b
    · simp only [cnt, h, true_and, if_true] at this ⊢
      interval_cases (P.filter fun p => p ∈ N.cell b).card <;> decide
    · simp [cnt, h]
  refine ZMod.natCast_eq_zero_iff_even.1 ?_
  rw [hmod, ← Nat.cast_sum, hsum, Nat.cast_mul]
  exact mul_eq_zero_of_left (by decide) _

end SiteNet

end Canon.SurfaceCells
