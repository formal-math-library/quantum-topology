import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

/-!
# Paths in Dynkin diagrams

Let `A` be a Cartan matrix, `x` a rational vector without integral coordinates such that `A x` is
integral, and `n` a vector of natural numbers with `A n ≥ 0`.  The component of a vertex `j` with
`n j = 1` and `(A n) j > 0` is a path with simple bonds that begins at `j`, and the coordinates of
`x` along it are the multiples of the first one modulo integers.
-/

open Finset Function Matrix

namespace MainEquivalence

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} {n : I → ℕ} {x : I → ℚ}

/-- The vertices `u 0, …, u s` form a path with simple bonds; all but the last one have no further
neighbours. -/
structure IsPartialPath (A : Matrix I I ℤ) (n : I → ℕ) (x : I → ℚ) (u : ℕ → I) (s : ℕ) :
    Prop where
  one : ∀ t ≤ s, n (u t) = 1
  next : ∀ t < s, A (u t) (u (t + 1)) = -1
  prev : ∀ t < s, A (u (t + 1)) (u t) = -1
  closed : ∀ t < s, ∀ l, l ≠ u t → A (u t) l ≠ 0 → l = u (t + 1) ∨ ∃ r, r + 1 = t ∧ l = u r
  inj : ∀ t ≤ s, ∀ r ≤ s, u t = u r → t = r
  coord : ∀ t ≤ s, ∃ z : ℤ, x (u t) = (t + 1) * x (u 0) + z

section

variable (h2 : ∀ i, A i i = 2) (hneg : ∀ i l, i ≠ l → A i l ≤ 0) (hz : ∀ i l, A i l = 0 → A l i = 0)
  (hn : ∀ i, 0 ≤ ∑ l, A i l * n l) (hx : ∀ i, ∃ z : ℤ, ∑ l, (A i l : ℚ) * x l = z)
  (hx' : ∀ i (z : ℤ), x i ≠ z)

include h2 hneg in
theorem sum_mul_le_of_notMem {i : I} {F : Finset I} (hi : i ∉ F) :
    ∑ l, A i l * n l ≤ 2 * n i + ∑ l ∈ F, A i l * n l := by
  rw [← h2 i, ← Finset.sum_insert (f := fun l => A i l * (n l : ℤ)) hi,
    ← Finset.sum_sdiff (Finset.subset_univ (insert i F))]
  refine add_le_of_nonpos_left (Finset.sum_nonpos fun l hl => ?_)
  refine mul_nonpos_of_nonpos_of_nonneg (hneg i l ?_) (Int.natCast_nonneg _)
  rintro rfl
  simp at hl

include h2 hneg hz hn in
theorem one_le_of_ne_zero {i l : I} (hil : i ≠ l) (h : A i l ≠ 0) (hi : 1 ≤ n i) : 1 ≤ n l := by
  by_contra hl
  have hl0 : n l = 0 := by omega
  have h1 := (hn l).trans
    (sum_mul_le_of_notMem h2 hneg (i := l) (F := {i}) (by simpa using hil.symm))
  have h3 : A l i ≤ -1 := by
    have := hneg l i hil.symm
    have : A l i ≠ 0 := fun h' => h (hz _ _ h')
    omega
  simp only [hl0, Nat.cast_zero, mul_zero, Finset.sum_singleton, zero_add] at h1
  have : (1 : ℤ) ≤ n i := by exact_mod_cast hi
  nlinarith

include h2 in
theorem sum_mul_eq_add_of_forall {i : I} {F : Finset I} (hi : i ∉ F)
    (h : ∀ l, l ≠ i → A i l ≠ 0 → l ∈ F) :
    ∑ l, (A i l : ℚ) * x l = 2 * x i + ∑ l ∈ F, (A i l : ℚ) * x l := by
  have : (2 : ℚ) = A i i := by rw [h2]; norm_num
  rw [this, ← Finset.sum_insert (f := fun l => (A i l : ℚ) * x l) hi]
  refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
  by_contra h'
  have hA : A i l ≠ 0 := fun h0 => h' (by simp [h0])
  rw [Finset.mem_insert, not_or] at hl
  exact hl.2 (h l hl.1 hA)

include h2 hneg hz hn hx hx' in
/-- A partial path can be prolonged as long as its last vertex has a further neighbour. -/
theorem IsPartialPath.exists_succ {u : ℕ → I} {s : ℕ} (hu : IsPartialPath A n x u s)
    (h0 : 0 < ∑ l, A (u 0) l * n l) {l : I} (hl : l ≠ u s) (hAl : A (u s) l ≠ 0)
    (hl' : ∀ r, r + 1 = s → l ≠ u r) :
    IsPartialPath A n x (fun t => if t ≤ s then u t else l) (s + 1) := by
  have hn1 := hu.one s le_rfl
  have hnl : 1 ≤ n l := one_le_of_ne_zero h2 hneg hz hn hl.symm hAl hn1.ge
  have hnl' : (1 : ℤ) ≤ n l := by exact_mod_cast hnl
  have hAneg : A (u s) l ≤ -1 := by
    have := hneg _ _ hl.symm
    omega
  -- the bond from the last vertex, its neighbours, and the new coordinate
  obtain ⟨hA, hnl1, hcl, hco⟩ : A (u s) l = -1 ∧ n l = 1 ∧
      (∀ r, r ≠ u s → A (u s) r ≠ 0 → r = l ∨ ∃ q, q + 1 = s ∧ r = u q) ∧
      ∃ z : ℤ, x l = (s + 2) * x (u 0) + z := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h1 := h0.trans_le (sum_mul_le_of_notMem h2 hneg (i := u 0) (F := {l})
        (by simpa using hl.symm))
      rw [hn1, Finset.sum_singleton] at h1
      push_cast at h1
      have hA : A (u 0) l = -1 := by nlinarith
      have hn' : n l = 1 := by rw [hA] at h1; omega
      have hcl : ∀ r, r ≠ u 0 → A (u 0) r ≠ 0 → r = l := by
        intro r hr hAr
        by_contra hrl
        have h3 := h0.trans_le (sum_mul_le_of_notMem h2 hneg (i := u 0) (F := {l, r})
          (by simpa using ⟨hl.symm, hr.symm⟩))
        rw [Finset.sum_pair (Ne.symm hrl), hA, hn', hn1] at h3
        have hnr : (1 : ℤ) ≤ n r := by
          exact_mod_cast one_le_of_ne_zero h2 hneg hz hn hr.symm hAr hn1.ge
        have := hneg _ _ hr.symm
        have : A (u 0) r ≤ -1 := by omega
        push_cast at h3
        nlinarith
      refine ⟨hA, hn', fun r hr hAr => .inl (hcl r hr hAr), ?_⟩
      obtain ⟨z, hz'⟩ := hx (u 0)
      rw [sum_mul_eq_add_of_forall h2 (F := {l}) (by simpa using hl.symm)
        (fun r hr hAr => by simpa using hcl r hr hAr), Finset.sum_singleton, hA] at hz'
      refine ⟨-z, ?_⟩
      push_cast at hz' ⊢
      linarith
    · obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
      have hpl : l ≠ u p := hl' p rfl
      have hps : u p ≠ u (p + 1) := fun h => by
        have := hu.inj p (by omega) (p + 1) le_rfl h
        omega
      have hAp := hu.prev p (by omega)
      have hnp := hu.one p (by omega)
      have h1 := (hn (u (p + 1))).trans (sum_mul_le_of_notMem h2 hneg (F := {u p, l})
        (by simpa using ⟨hps.symm, hl.symm⟩))
      rw [hn1, Finset.sum_pair hpl.symm, hAp, hnp] at h1
      push_cast at h1
      have hA : A (u (p + 1)) l = -1 := by nlinarith
      have hn' : n l = 1 := by rw [hA] at h1; omega
      have hcl : ∀ r, r ≠ u (p + 1) → A (u (p + 1)) r ≠ 0 → r = l ∨ r = u p := by
        intro r hr hAr
        by_contra hrl
        rw [not_or] at hrl
        have h3 := (hn (u (p + 1))).trans (sum_mul_le_of_notMem h2 hneg (F := {u p, l, r})
          (by simpa using ⟨hps.symm, hl.symm, hr.symm⟩))
        rw [Finset.sum_insert (by simpa using ⟨hpl.symm, Ne.symm hrl.2⟩),
          Finset.sum_pair (Ne.symm hrl.1), hA, hn', hn1, hAp, hnp] at h3
        have hnr : (1 : ℤ) ≤ n r := by
          exact_mod_cast one_le_of_ne_zero h2 hneg hz hn hr.symm hAr hn1.ge
        have := hneg _ _ hr.symm
        have : A (u (p + 1)) r ≤ -1 := by omega
        push_cast at h3
        nlinarith
      refine ⟨hA, hn', fun r hr hAr => (hcl r hr hAr).imp_right fun h => ⟨p, rfl, h⟩, ?_⟩
      obtain ⟨z, hz'⟩ := hx (u (p + 1))
      rw [sum_mul_eq_add_of_forall h2 (F := {u p, l}) (by simpa using ⟨hps.symm, hl.symm⟩)
        (fun r hr hAr => by simpa [or_comm] using hcl r hr hAr), Finset.sum_pair hpl.symm, hA,
        hAp] at hz'
      obtain ⟨a, ha⟩ := hu.coord p (by omega)
      obtain ⟨c, hc⟩ := hu.coord (p + 1) le_rfl
      refine ⟨2 * c - a - z, ?_⟩
      rw [ha, hc] at hz'
      push_cast at hz' ⊢
      linarith
  -- the bond in the other direction is simple, too
  have hA' : A l (u s) = -1 := by
    have hle : A l (u s) ≤ -1 := by
      have := hneg _ _ hl
      have : A l (u s) ≠ 0 := fun h => hAl (hz _ _ h)
      omega
    by_contra hne
    have hle' : A l (u s) ≤ -2 := by omega
    have h1 := (hn l).trans (sum_mul_le_of_notMem h2 hneg (F := {u s}) (by simpa using hl))
    rw [Finset.sum_singleton, hn1, hnl1] at h1
    have h3 : A l (u s) = -2 := by push_cast at h1; omega
    have hcl' : ∀ r, r ≠ l → A l r ≠ 0 → r = u s := by
      intro r hr hAr
      by_contra hrl
      have h4 := (hn l).trans (sum_mul_le_of_notMem h2 hneg (F := {u s, r})
        (by simpa using ⟨hl, hr.symm⟩))
      rw [Finset.sum_pair (Ne.symm hrl), h3, hnl1, hn1] at h4
      have hnr : (1 : ℤ) ≤ n r := by
        exact_mod_cast one_le_of_ne_zero h2 hneg hz hn hr.symm hAr hnl
      have := hneg _ _ hr.symm
      have : A l r ≤ -1 := by omega
      push_cast at h4
      nlinarith
    obtain ⟨z, hz'⟩ := hx l
    rw [sum_mul_eq_add_of_forall h2 (F := {u s}) (by simpa using hl)
      (fun r hr hAr => by simpa using hcl' r hr hAr), Finset.sum_singleton, h3] at hz'
    obtain ⟨c, hc⟩ := hu.coord s le_rfl
    obtain ⟨d, hd⟩ := hco
    rw [hc, hd] at hz'
    -- so twice the first coordinate is an integer, and the second vertex contradicts `hx'`
    have h5 : 2 * x (u 0) = ((z - 2 * d + 2 * c : ℤ) : ℚ) := by
      push_cast at hz' ⊢
      linarith
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact hx' l (z - 2 * d + 2 * c + d) (by rw [hd]; push_cast at h5 ⊢; linarith)
    · obtain ⟨e, he⟩ := hu.coord 1 hs
      exact hx' (u 1) (z - 2 * d + 2 * c + e) (by rw [he]; push_cast at h5 ⊢; linarith)
  have hnew : ∀ t ≤ s, l ≠ u t := by
    intro t ht h
    rcases ht.lt_or_eq with ht | rfl
    · have h6 : A (u t) (u s) ≠ 0 := fun h0 => hAl (by rw [h]; exact hz _ _ h0)
      rcases hu.closed t ht (u s) (fun h' => hl (h.trans h'.symm)) h6 with h7 | ⟨r, hr, h7⟩
      · exact hl' t (hu.inj _ le_rfl _ ht h7).symm h
      · have := hu.inj _ le_rfl r (by omega) h7
        omega
    · exact hl h
  constructor
  · intro t ht
    by_cases h : t ≤ s
    · simpa [h] using hu.one t h
    · simpa [h] using hnl1
  · intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hu.next t h
    · simpa using hA
  · intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hu.prev t h
    · simpa using hA'
  · intro t ht r hr hAr
    have hts : t ≤ s := Nat.lt_succ_iff.mp ht
    simp only [hts, if_true] at hr hAr
    rcases hts.lt_or_eq with h | rfl
    · rcases hu.closed t h r hr hAr with h' | ⟨q, hq, h'⟩
      · exact .inl (by simpa [Nat.succ_le_of_lt h] using h')
      · exact .inr ⟨q, hq, by simpa [show q ≤ s by omega] using h'⟩
    · rcases hcl r hr hAr with h' | ⟨q, hq, h'⟩
      · exact .inl (by simpa using h')
      · exact .inr ⟨q, hq, by simpa [show q ≤ t by omega] using h'⟩
  · intro t ht r hr h
    by_cases h1 : t ≤ s <;> by_cases h3 : r ≤ s
    · exact hu.inj t h1 r h3 (by simpa [h1, h3] using h)
    · exact (hnew t h1 (by simpa [h1, h3] using h.symm)).elim
    · exact (hnew r h3 (by simpa [h1, h3] using h)).elim
    · omega
  · intro t ht
    by_cases h : t ≤ s
    · simpa [h] using hu.coord t h
    · obtain rfl : t = s + 1 := by omega
      obtain ⟨z, hz'⟩ := hco
      refine ⟨z, ?_⟩
      simp only [h, if_false, Nat.zero_le, if_true]
      rw [hz']
      push_cast
      ring

include h2 hneg hz hn hx hx' in
/-- The component of a vertex `j` with `n j = 1` and `(A n) j > 0` is of type `A`, and `x` is
determined modulo integers by `x j`, which has order `N + 2` there. -/
theorem exists_path {j : I} (hj : n j = 1) (h0 : 0 < ∑ l, A j l * n l) :
    ∃ (N : ℕ) (e : Fin (N + 1) → I), e 0 = j ∧ Injective e ∧
      A.submatrix e e = CartanMatrix.A (N + 1) ∧ (∀ s, ∀ l ∉ Set.range e, A (e s) l = 0) ∧
      (∀ s, ∃ z : ℤ, x (e s) = (s + 1) * x j + z) ∧ ∃ z : ℤ, (N + 2) * x j = z := by
  obtain ⟨s, ⟨u, rfl, hu⟩, hs⟩ : ∃ s, (∃ u : ℕ → I, u 0 = j ∧ IsPartialPath A n x u s) ∧
      ¬ ∃ u : ℕ → I, u 0 = j ∧ IsPartialPath A n x u (s + 1) := by
    by_contra! h
    have hall : ∀ s, ∃ u : ℕ → I, u 0 = j ∧ IsPartialPath A n x u s := by
      intro s
      induction s with
      | zero =>
        exact ⟨fun _ => j, rfl, fun _ _ => hj, fun _ h => by omega, fun _ h => by omega,
          fun _ h => by omega, fun _ _ _ _ _ => by omega,
          fun t ht => ⟨0, by simp [Nat.le_zero.mp ht]⟩⟩
      | succ s ih => exact h s ih
    obtain ⟨u, -, hu⟩ := hall (Fintype.card I)
    have := Fintype.card_le_of_injective (fun t : Fin (Fintype.card I + 1) => u t)
      fun t r h => Fin.ext (hu.inj t (Nat.lt_succ_iff.mp t.2) r (Nat.lt_succ_iff.mp r.2) h)
    simp at this
  have hend : ∀ l, l ≠ u s → A (u s) l ≠ 0 → ∃ r, r + 1 = s ∧ l = u r := by
    intro l hl hAl
    by_contra! h
    exact hs ⟨_, by simp, hu.exists_succ h2 hneg hz hn hx hx' h0 hl hAl h⟩
  have hcl : ∀ t ≤ s, ∀ l, l ≠ u t → A (u t) l ≠ 0 →
      (t < s ∧ l = u (t + 1)) ∨ ∃ r, r + 1 = t ∧ l = u r := by
    intro t ht l hl hAl
    rcases ht.lt_or_eq with h | rfl
    · exact (hu.closed t h l hl hAl).imp_left fun h' => ⟨h, h'⟩
    · exact .inr (hend l hl hAl)
  refine ⟨s, fun t => u t, by simp, fun t r h => Fin.ext (hu.inj t (Nat.lt_succ_iff.mp t.2) r
    (Nat.lt_succ_iff.mp r.2) h), ?_, ?_, fun t => hu.coord t (Nat.lt_succ_iff.mp t.2), ?_⟩
  · ext t r
    have ht := Nat.lt_succ_iff.mp t.2
    have hr := Nat.lt_succ_iff.mp r.2
    simp only [submatrix_apply, CartanMatrix.A, of_apply]
    split_ifs with h h'
    · rw [h, h2]
    · rcases h' with h' | h'
      · rw [← h']
        exact hu.next t (by omega)
      · rw [← h']
        exact hu.prev r (by omega)
    · by_contra hA
      have hne : u r ≠ u t := fun h3 => h (Fin.ext (hu.inj r hr t ht h3)).symm
      rcases hcl t ht (u r) hne hA with ⟨h4, h3⟩ | ⟨q, hq, h3⟩
      · exact h' (.inl (hu.inj r hr _ h4 h3).symm)
      · have := hu.inj r hr q (by omega) h3
        omega
  · intro t l hl
    by_contra hA
    have ht := Nat.lt_succ_iff.mp t.2
    have hne : l ≠ u t := fun h => hl ⟨t, h.symm⟩
    rcases hcl t ht l hne hA with ⟨h4, h3⟩ | ⟨q, hq, h3⟩
    · exact hl ⟨⟨t + 1, by omega⟩, h3.symm⟩
    · exact hl ⟨⟨q, by omega⟩, h3.symm⟩
  · obtain ⟨z, hz'⟩ := hx (u s)
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · rw [sum_mul_eq_add_of_forall h2 (F := ∅) (by simp)
        (fun r hr hAr => by obtain ⟨q, hq, -⟩ := hend r hr hAr; omega)] at hz'
      exact ⟨z, by simpa using hz'⟩
    · obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
      have hps : u p ≠ u (p + 1) := fun h => by
        have := hu.inj p (by omega) (p + 1) le_rfl h
        omega
      rw [sum_mul_eq_add_of_forall h2 (F := {u p}) (by simpa using hps.symm)
        (fun r hr hAr => by
          obtain ⟨q, hq, h⟩ := hend r hr hAr
          obtain rfl : q = p := by omega
          simpa using h), Finset.sum_singleton, hu.prev p (by omega)] at hz'
      obtain ⟨a, ha⟩ := hu.coord p (by omega)
      obtain ⟨c, hc⟩ := hu.coord (p + 1) le_rfl
      refine ⟨z - 2 * c + a, ?_⟩
      rw [ha, hc] at hz'
      push_cast at hz' ⊢
      linarith

end

end MainEquivalence
