import Canon.Lemmas.ToricCode.Trail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The Peierls bound for minimum-weight decoding

Edges fail independently with probability `p`.  If failure of the decoder forces a cycle of at
least `L` edges of which at least half have failed, then failure has probability at most
`|V| * r ^ L / (1 - r)` with `r = 2 * D * √p`, where `D` bounds the degrees.
-/

open Finset

namespace EdgeTrail

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] [Fintype ι] {s t : ι → V}

/-- The probability that exactly the edges of `E` fail. -/
def chainWeight (p : ℝ) (E : Finset ι) : ℝ := p ^ E.card * (1 - p) ^ Eᶜ.card

omit [DecidableEq V] in
/-- Weights are non-negative for a probability. -/
theorem chainWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset ι) :
    0 ≤ chainWeight p E :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

omit [DecidableEq V] in
/-- All edges of `A` fail with probability `p ^ A.card`. -/
theorem sum_chainWeight_superset (p : ℝ) (A : Finset ι) :
    ∑ E : Finset ι with A ⊆ E, chainWeight p E = p ^ A.card := by
  have h : ∑ E : Finset ι with A ⊆ E, chainWeight p E =
      ∑ S ∈ Aᶜ.powerset, p ^ A.card * (p ^ S.card * (1 - p) ^ (Aᶜ.card - S.card)) := by
    refine sum_nbij' (i := fun E => E \ A) (j := fun S => A ∪ S) ?_ ?_ ?_ ?_ ?_
    · intro E _
      simp only [mem_powerset]
      exact fun e he => mem_compl.mpr (mem_sdiff.mp he).2
    · intro S _
      simp
    · intro E hE
      exact union_sdiff_of_subset (by simpa using hE)
    · intro S hS
      have : Disjoint A S := (disjoint_compl_right.mono_right (by simpa using hS))
      exact union_sdiff_cancel_left this
    · intro E hE
      have hA : A ⊆ E := by simpa using hE
      have h1 := card_sdiff_add_card_eq_card hA
      have h2 : Eᶜ.card = Aᶜ.card - #(E \ A) := by
        have := card_le_univ E
        rw [card_compl, card_compl]
        omega
      rw [chainWeight, h2, ← h1, add_comm, pow_add, mul_assoc]
  rw [h, ← mul_sum, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

omit [DecidableEq V] in
/-- The weights of all edge sets add up to one. -/
theorem sum_chainWeight (p : ℝ) : ∑ E : Finset ι, chainWeight p E = 1 := by
  simpa using sum_chainWeight_superset p (∅ : Finset ι)

omit [DecidableEq ι] [Fintype ι] [DecidableEq V] in
/-- A sum of non-negative terms over a union is at most the sum of the sums. -/
theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (T : Finset α) (U : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ T.biUnion U, f b ≤ ∑ a ∈ T, ∑ b ∈ U a, f b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [biUnion_insert, sum_insert ha]
    refine le_trans ?_ (add_le_add_right ih (∑ b ∈ U a, f b))
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun b _ => hf b)

variable [Fintype V]

/-- **Peierls bound.** If every edge set in `P` meets at least half of some closed trail of at
least `L` edges, then the probability of `P` is at most `|V| * r ^ L / (1 - r)` for
`r = 2 * D * √p`, where every vertex lies on at most `D` edges. -/
theorem sum_chainWeight_le_of_trail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {D L : ℕ}
    (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D) (hr : 2 * D * Real.sqrt p < 1)
    (P : Finset (Finset ι))
    (hP : ∀ E ∈ P, ∃ v, ∃ l : List ι, IsWalk s t v l v ∧ l.Nodup ∧ L ≤ l.length ∧
      l.toFinset.card ≤ 2 * #(l.toFinset ∩ E)) :
    ∑ E ∈ P, chainWeight p E ≤
      Fintype.card V * ((2 * D * Real.sqrt p) ^ L / (1 - 2 * D * Real.sqrt p)) := by
  set N := Fintype.card ι
  set r := 2 * (D : ℝ) * Real.sqrt p with hrdef
  have hw := chainWeight_nonneg (ι := ι) h0 h1
  let T := (univ : Finset V) ×ˢ Ico L (N + 1)
  let U (x : V × ℕ) : Finset (Finset ι) := (walks s t x.2 x.1).biUnion fun l =>
    (l.toFinset.powerset.filter fun A => x.2 ≤ 2 * A.card).biUnion fun A =>
      univ.filter fun E => A ⊆ E
  have hsub : P ⊆ T.biUnion U := by
    intro E hE
    obtain ⟨v, l, hwalk, hl, hL, hhalf⟩ := hP E hE
    have hlen : l.length ≤ N := hl.length_le_card
    rw [List.toFinset_card_of_nodup hl] at hhalf
    simp only [T, U, mem_biUnion, mem_product, mem_filter, mem_powerset, mem_Ico, mem_univ,
      true_and]
    exact ⟨(v, l.length), ⟨hL, by omega⟩, l, hwalk.mem_walks, l.toFinset ∩ E,
      ⟨inter_subset_left, hhalf⟩, inter_subset_right⟩
  have hU : ∀ x ∈ T, ∑ E ∈ U x, chainWeight p E ≤ r ^ x.2 := by
    intro x _
    refine (sum_biUnion_le_sum _ _ _ hw).trans ?_
    calc _ ≤ ∑ _l ∈ walks s t x.2 x.1, (2 : ℝ) ^ x.2 * Real.sqrt p ^ x.2 := ?_
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, hrdef, mul_pow, mul_pow]
        have hb : (#(walks s t x.2 x.1) : ℝ) ≤ (D : ℝ) ^ x.2 := by
          exact_mod_cast card_walks_le hD x.2 x.1
        have := mul_le_mul_of_nonneg_right hb
          (show (0 : ℝ) ≤ 2 ^ x.2 * Real.sqrt p ^ x.2 by positivity)
        calc _ ≤ (D : ℝ) ^ x.2 * (2 ^ x.2 * Real.sqrt p ^ x.2) := this
          _ = _ := by ring
    refine sum_le_sum fun l hl => ?_
    refine (sum_biUnion_le_sum _ _ _ hw).trans ?_
    calc _ ≤ ∑ _A ∈ l.toFinset.powerset.filter (fun A => x.2 ≤ 2 * A.card),
          Real.sqrt p ^ x.2 := ?_
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg p) _)
        have h1 := (card_filter_le l.toFinset.powerset fun A => x.2 ≤ 2 * A.card).trans_eq
          (card_powerset _)
        have h2 : l.length = x.2 := length_of_mem_walks hl
        have h3 : l.toFinset.card ≤ x.2 := h2 ▸ l.toFinset_card_le
        exact_mod_cast h1.trans (Nat.pow_le_pow_right two_pos h3)
    refine sum_le_sum fun A hA => ?_
    rw [sum_chainWeight_superset]
    calc p ^ A.card = Real.sqrt p ^ (2 * A.card) := by rw [pow_mul, Real.sq_sqrt h0]
      _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg p)
          (Real.sqrt_le_one.mpr h1) (mem_filter.mp hA).2
  calc ∑ E ∈ P, chainWeight p E ≤ ∑ E ∈ T.biUnion U, chainWeight p E :=
        sum_le_sum_of_subset_of_nonneg hsub fun E _ _ => hw E
    _ ≤ ∑ x ∈ T, ∑ E ∈ U x, chainWeight p E :=
        sum_biUnion_le_sum _ _ _ hw
    _ ≤ ∑ x ∈ T, r ^ x.2 := sum_le_sum hU
    _ ≤ _ := by
        rw [sum_product]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact geom_sum_Ico_le_of_lt_one (by positivity) hr

end EdgeTrail
