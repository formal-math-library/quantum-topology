import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.ClosedUp

/-!
# The leading term of a switching sum

Let `r` be a map from braids to series of horizontal chords that is multiplicative up to
renumbering the strands, has constant term `1`, and has linear terms whose difference at a
generator and its inverse is one chord. The alternating sum of the values of `r` over all
switchings of a singular braid word with `d` double points starts in degree `d`, and there it is
the word of chords of the double points, numbered by the top ends of their strands.

## Main statements

* `Canon.SingularWord.component_switchingSum`: the leading term.
-/

noncomputable section

namespace Canon.SingularWord

open BraidGroup FiniteType HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Renumberings compose. -/
theorem strandMap_perm_perm (π ρ : Equiv.Perm (Fin m)) (a : HorizontalChordAlgebra R m) :
    strandMap (fun x => some (π.symm x)) (strandMap (fun x => some (ρ.symm x)) a) =
      strandMap (fun x => some ((π * ρ).symm x)) a :=
  strandMap_strandMap _ _ a

/-- The sum of the values of `r` on the switchings of a word, each with the product of the signs
of its switched letters, taken letter by letter from the top. -/
def switchingSum {S : Type*} [AddCommGroup S] (r : BraidGroup m → S) :
    SingularWord m → BraidGroup m → S
  | [], b => r b
  | (i, none) :: u, b => switchingSum r u (b * σ i) - switchingSum r u (b * (σ i)⁻¹)
  | (i, some s) :: u, b => switchingSum r u (b * cond s (σ i) (σ i)⁻¹)

/-- Switching the lower double points of a word after the sign of the first one is chosen. -/
theorem switched_cons_succ {d : ℕ} (u : SingularWord m) (c : Bool) (s : Fin d → Bool) :
    switched u (fun k => if h : k + 1 < d + 1 then Fin.cons (α := fun _ => Bool) c s ⟨k + 1, h⟩
      else true) = switched u fun k => if h : k < d then s ⟨k, h⟩ else true := by
  refine congrArg _ (funext fun k => ?_)
  by_cases hk : k < d
  · simp only [Nat.add_lt_add_iff_right, hk, dite_true]
    exact Fin.cons_succ (α := fun _ : Fin (d + 1) => Bool) c s ⟨k, hk⟩
  · simp only [Nat.add_lt_add_iff_right, hk, dite_false]

/-- The switching sum as a sum over all choices of signs. -/
theorem switchingSum_eq_sum {S : Type*} [AddCommGroup S] (r : BraidGroup m → S) :
    ∀ (u : SingularWord m) (n : ℕ), (doublePoints u) = n → ∀ b : BraidGroup m,
      switchingSum r u b = ∑ s : Fin n → Bool, (∏ j, (if s j then 1 else -1 : ℤ)) •
        r (b * ofWord (switched u fun k => if h : k < n then s ⟨k, h⟩ else true))
  | [], n, hn, b => by
    obtain rfl : n = 0 := hn.symm
    simp [switchingSum, switched]
  | (i, some c) :: u, n, hn, b => by
    rw [switchingSum, switchingSum_eq_sum r u n (by simpa [doublePoints] using hn)]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases c <;> simp [switched, ofWord_cons, mul_assoc]
  | (i, none) :: u, n, hn, b => by
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨(doublePoints u), by simp [← hn, doublePoints]⟩
    have hd : (doublePoints u) = d := by simpa [doublePoints] using hn
    rw [switchingSum, switchingSum_eq_sum r u d hd, switchingSum_eq_sum r u d hd,
      ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, switched]
      rw [ofWord_cons, ← mul_assoc b]
      simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, neg_smul]
      rw [switched_cons_succ]
      rfl

/-- Components of a difference. -/
theorem component_sub (k : ℕ) (x y : gradedCompletion (degree R m)) :
    component k (x - y) = component k x - component k y :=
  map_sub (component k) x y

/-- Products distribute over differences of series. -/
theorem series_sub_mul (x y z : gradedCompletion (degree R m)) :
    (x - y) * z = x * z - y * z :=
  sub_mul x y z

variable (r : BraidGroup m → gradedCompletion (degree R m))

/-- The switching sum of a word starts in degree the number of double points, where it is the
horizontal chord diagram of the word with strands numbered by their top ends. -/
theorem component_switchingSum
    (hr : ∀ a b, r (a * b) = r a * strandMapSeries (fun x => some ((toPerm a).symm x)) (r b))
    (h₀ : ∀ b, component 0 (r b) = 1)
    (h₁ : ∀ i, component 1 (r (σ i)) - component 1 (r (σ i)⁻¹) = chord (left i) (right i)) :
    ∀ (u : SingularWord m) (b : BraidGroup m),
      (∀ k < (doublePoints u), component k (switchingSum r u b) = 0) ∧
        component (doublePoints u) (switchingSum r u b) =
          strandMap (fun x => some ((toPerm b * (permutation u)).symm x)) (chordDiagram R u) := by
  have hmul : ∀ (u : SingularWord m) (a b : BraidGroup m), switchingSum r u (a * b) =
      r a * strandMapSeries (fun x => some ((toPerm a).symm x)) (switchingSum r u b) := by
    intro u
    induction u with
    | nil => exact hr
    | cons l u ih =>
      obtain ⟨i, _ | c⟩ := l <;> intro a b
      · simp only [switchingSum, mul_assoc, ih]
        exact ((congrArg (r a * ·) (map_sub _ _ _)).trans (mul_sub (r a) _ _)).symm
      · simp only [switchingSum, mul_assoc, ih]
  suffices h : ∀ u : SingularWord m,
      (∀ k < (doublePoints u), component k (switchingSum r u 1) = 0) ∧
        component (doublePoints u) (switchingSum r u 1) =
          strandMap (fun x => some ((permutation u).symm x)) (chordDiagram R u) by
    intro u b
    obtain ⟨hlt, heq⟩ := h u
    rw [← mul_one b, hmul u b 1]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [component_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [strandMapSeries, component_map, hlt p.2 (by omega), map_zero, mul_zero]
    · rw [component_mul, Finset.sum_eq_single (0, (doublePoints u)), h₀, one_mul, strandMapSeries,
        component_map, heq, strandMap_perm_perm, mul_one]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        rw [strandMapSeries, component_map, hlt p.2 ?_, map_zero, mul_zero]
        by_contra hlt'
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      · simp
  intro u
  induction u with
  | nil => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by
      simp [switchingSum, h₀, chordDiagram, doublePoints]⟩
  | cons l u ih =>
    obtain ⟨hlt, heq⟩ := ih
    obtain ⟨i, _ | c⟩ := l
    · have hperm : toPerm (σ i)⁻¹ = Equiv.swap (left i) (right i) := by
        rw [map_inv, toPerm_σ, Equiv.swap_inv]
      have e : switchingSum r ((i, none) :: u) 1 = (r (σ i) - r (σ i)⁻¹) *
          strandMapSeries (fun x => some ((Equiv.swap (left i) (right i)).symm x))
            (switchingSum r u 1) := by
        rw [switchingSum, one_mul, one_mul, series_sub_mul]
        congr 1
        · conv_lhs => rw [← mul_one (σ i), hmul, toPerm_σ]
        · conv_lhs => rw [← mul_one (σ i)⁻¹, hmul, hperm]
      have hd : doublePoints ((i, none) :: u) = (doublePoints u) + 1 := by simp [doublePoints]
      rw [e, hd]
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [component_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h, component_sub, h₀, h₀, sub_self, zero_mul]
        · rw [strandMapSeries, component_map, hlt p.2 (by omega), map_zero, mul_zero]
      · rw [component_mul, Finset.sum_eq_single (1, (doublePoints u)), component_sub, h₁,
            strandMapSeries,
          component_map, heq, strandMap_perm_perm, chordDiagram, map_mul, strandMap_symm_chord,
          permutation]
        · simp [chord_comm]
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          rcases Nat.eq_zero_or_pos p.1 with h | h
          · rw [h, component_sub, h₀, h₀, sub_self, zero_mul]
          · rw [strandMapSeries, component_map, hlt p.2 ?_, map_zero, mul_zero]
            by_contra hlt'
            exact hne (Prod.ext (by simp; omega) (by simp; omega))
        · simp [Nat.add_comm]
    · have hperm : toPerm (cond c (σ i) (σ i)⁻¹) = Equiv.swap (left i) (right i) := by
        cases c <;> simp [map_inv]
      have e : switchingSum r ((i, some c) :: u) 1 = r (cond c (σ i) (σ i)⁻¹) *
          strandMapSeries (fun x => some ((Equiv.swap (left i) (right i)).symm x))
            (switchingSum r u 1) := by
        rw [switchingSum, one_mul]
        conv_lhs => rw [← mul_one (cond c (σ i) (σ i)⁻¹), hmul, hperm]
      have hd : doublePoints ((i, some c) :: u) = (doublePoints u) := by simp [doublePoints]
      rw [e, hd]
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [component_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [strandMapSeries, component_map, hlt p.2 (by omega), map_zero, mul_zero]
      · rw [component_mul, Finset.sum_eq_single (0, (doublePoints u)), h₀, one_mul, strandMapSeries,
          component_map, heq, strandMap_perm_perm, chordDiagram, permutation]
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          rw [strandMapSeries, component_map, hlt p.2 ?_, map_zero, mul_zero]
          by_contra hlt'
          exact hne (Prod.ext (by simp; omega) (by simp; omega))
        · simp

/-- The chord diagram numbered by the top ends is the product of the moved chords of the list. -/
theorem strandMap_chordDiagram_eq_prod (π : Equiv.Perm (Fin m)) (u : SingularWord m) :
    strandMap (fun x => some (π.symm x)) (chordDiagram R u) =
      (u.chordList.map fun p => chord (π p.1) (π p.2)).prod := by
  rw [chordDiagram_eq_prod, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => strandMap_symm_chord π p.1 p.2)

end Canon.SingularWord

end
