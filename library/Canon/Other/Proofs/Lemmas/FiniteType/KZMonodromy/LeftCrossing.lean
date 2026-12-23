import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PhiProduct
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.CollapseProperties
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.LeftConjugator
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.TripleCollapse

/-!
# Half-turns and the left-bracketed solution

The left-bracketed solution differs from a solution collapsing at the pair `i` by the associator of
the block of points before the pair and the chord of the pair. So an exchanged half-turn acts on
it by right multiplication with the left-bracketed crossing.

## Main definitions

* `Canon.NilpotentODE.leftBlock`: the sum of the chords from the earlier points to the pair's left.
* `Canon.NilpotentODE.leftCrossing`: the crossing between left-bracketed words.

## Main results

* `Canon.NilpotentODE.transport_leftConjugator`: the conjugator carries crossings to monodromy.
-/

noncomputable section

open Set Filter Topology NormedSpace
open Complex (I)

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_mem merge_of_ne merge_merge
  merge_isInfinitesimalBraidFamily)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The sum of the chords between the points before a pair and its left point. -/
def leftBlock (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) : 𝔸 :=
  ∑ a with a < i.castSucc, T a i.castSucc

/-- Collapsing the first pair lowers every later position by one. -/
theorem predAbove_zero_val {m : ℕ} (a : Fin (m + 2)) :
    ((0 : Fin (m + 1)).predAbove a : ℕ) = (a : ℕ) - 1 := by
  rw [predAbove_val, Fin.val_zero]
  split_ifs <;> omega

omit [NormedAlgebra ℂ 𝔸] in
/-- Merging the first pair keeps the block before a later pair. -/
theorem leftBlock_merge {T : Fin (n + 2) → Fin (n + 2) → 𝔸} {k : Fin n} (hk : (k : ℕ) ≠ 0) :
    leftBlock (merge (0 : Fin (n + 1)).predAbove T) k = leftBlock T k.succ := by
  have hfib : ∀ a, (0 : Fin (n + 1)).predAbove a = k.castSucc ↔ a = k.succ.castSucc := fun a => by
    simp only [Fin.ext_iff, predAbove_zero_val, Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [leftBlock]
  rw [Finset.sum_congr rfl fun j (hj : j ∈ _) =>
      merge_of_ne _ T (Finset.mem_filter.1 hj).2.ne]
  simp only [hfib, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, predAbove_zero_val,
    Fin.val_castSucc, Fin.val_succ]
  omega

omit [NormedAlgebra ℂ 𝔸] in
/-- Merging the first pair keeps the chord of a later pair. -/
theorem pairChord_merge {T : Fin (n + 2) → Fin (n + 2) → 𝔸} {k : Fin n} (hk : (k : ℕ) ≠ 0) :
    pairChord k (merge (0 : Fin (n + 1)).predAbove T) = pairChord k.succ T := by
  have h₁ : ∀ a, (0 : Fin (n + 1)).predAbove a = k.castSucc ↔ a = k.succ.castSucc := fun a => by
    simp only [Fin.ext_iff, predAbove_zero_val, Fin.val_castSucc, Fin.val_succ]
    omega
  have h₂ : ∀ a, (0 : Fin (n + 1)).predAbove a = k.succ ↔ a = k.succ.succ := fun a => by
    simp only [Fin.ext_iff, predAbove_zero_val, Fin.val_succ]
    omega
  rw [pairChord, merge_of_ne _ _ (Fin.castSucc_lt_succ (i := k)).ne]
  simp only [h₁, h₂, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]

/-- The crossing of a pair between left-bracketed words: the exchange and half exponential of the
pair, regrouped by associators with the block before it. -/
def leftCrossing (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (e : 𝔸) (i : Fin n) : 𝔸 :=
  phi (pairChord i T) (leftBlock T i) * (e * exp ((Real.pi * I : ℂ) • pairChord i T)) *
    phi (leftBlock T i) (pairChord i T)

variable {J : Submodule ℂ 𝔸} {N : ℕ}

/-- The block lies in any space containing the family. -/
theorem leftBlock_mem {T : Fin (n + 1) → Fin (n + 1) → 𝔸} (hJ : ∀ a b, T a b ∈ J) (i : Fin n) :
    leftBlock T i ∈ J :=
  J.sum_mem fun _ _ => hJ _ _

variable [CompleteSpace 𝔸]

/-- With an empty block the associator is trivial. -/
theorem phi_zero_left (hN : IsNilpotentSpace J N) {B : 𝔸} (hB : B ∈ J) : phi 0 B = 1 := by
  have e : phi (0 : 𝔸) B = phi (0 + 0) (0 + B) := by rw [add_zero, zero_add]
  rw [e, phi_add_central hN J.zero_mem J.zero_mem J.zero_mem hB (Commute.zero_left _)
    (Commute.zero_left _) (Commute.zero_right _) (Commute.zero_right _) (Commute.zero_left _),
    phi, Ring.inverse_mul_cancel _ (isUnit_kzBase hN J.zero_mem J.zero_mem
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))]

/-- An element commuting with the family commutes with the left-bracketed solution. -/
theorem commute_leftConjugator (hN : IsNilpotentSpace J N) :
    ∀ {n : ℕ} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}, IsInfinitesimalBraidFamily T →
      (∀ a b, T a b ∈ J) → ∀ {x : 𝔸}, (∀ a b, Commute x (T a b)) →
      ∀ {p : Fin (n + 1) → ℝ}, p ∈ orderedConfigs (n + 1) → Commute x (leftConjugator n T p)
  | 0, _, _, _, _, _, _, _ => Commute.one_right _
  | _ + 1, _, hT, hJ, _, hx, _, hp =>
    (isCollapse_leftConjugator hN hJ).commute hN hT hJ (isJointSolutionOn_leftConjugator hN hT hJ)
      hx (fun _ hq => commute_leftConjugator hN (merge_isInfinitesimalBraidFamily hT _)
        (merge_mem hJ _) (commute_merge _ hx) hq) hp

omit [CompleteSpace 𝔸] in
/-- The base configurations are ordered. -/
theorem natVal_mem_orderedConfigs (m : ℕ) :
    (fun a : Fin m => ((a : ℕ) : ℝ)) ∈ orderedConfigs m :=
  Nat.strictMono_cast.comp Fin.val_strictMono

/-- What is asked of a pair: the left-bracketed solution is a solution collapsing there, to a
limit commuting with whatever commutes with the merged family, times the associator. -/
def IsRegrouped (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) : Prop :=
  ∃ K K', IsJointSolutionOn (configForm T) K (orderedConfigs (n + 1)) ∧
    IsJointSolutionOn (configForm (merge i.predAbove T)) K' (orderedConfigs n) ∧
    IsCollapse i T K K' ∧
    (∀ x, (∀ a b, Commute x (merge i.predAbove T a b)) →
      ∀ p ∈ orderedConfigs n, Commute x (K' p)) ∧
    ∀ p ∈ orderedConfigs (n + 1),
      leftConjugator n T p = K p * phi (leftBlock T i) (pairChord i T)

/-- The first pair needs no regrouping. -/
theorem isRegrouped_first (hN : IsNilpotentSpace J N) {T : Fin (n + 2) → Fin (n + 2) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J) :
    IsRegrouped T (0 : Fin (n + 1)) := by
  refine ⟨_, _, isJointSolutionOn_leftConjugator hN hT hJ, isJointSolutionOn_leftConjugator hN
    (merge_isInfinitesimalBraidFamily hT _) (merge_mem hJ _), isCollapse_leftConjugator hN hJ,
    fun x hx p hp => commute_leftConjugator hN (merge_isInfinitesimalBraidFamily hT _)
      (merge_mem hJ _) hx hp, fun p _ => ?_⟩
  have h0 : leftBlock T (0 : Fin (n + 1)) = 0 := by simp [leftBlock]
  rw [h0, phi_zero_left hN (hJ _ _), mul_one]

/-- The second pair is regrouped by the associator of the first three points. -/
theorem isRegrouped_second (hN : IsNilpotentSpace J N) {T : Fin (n + 3) → Fin (n + 3) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J) :
    IsRegrouped T (Fin.succ (0 : Fin (n + 1))) := by
  set j : Fin (n + 2) := Fin.succ (0 : Fin (n + 1))
  have hc := isCollapse_leftConjugator (T := T) hN hJ
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := Fin.castSucc_zero.symm
  rw [h0] at hc
  set T' := merge (0 : Fin (n + 1)).castSucc.predAbove T with hT'def
  have hT' : IsInfinitesimalBraidFamily T' := merge_isInfinitesimalBraidFamily hT _
  have hJ' : ∀ a b, T' a b ∈ J := merge_mem hJ _
  set T'' := merge (0 : Fin (n + 1)).predAbove T' with hT''def
  have hT'' : IsInfinitesimalBraidFamily T'' := merge_isInfinitesimalBraidFamily hT' _
  have hJ'' : ∀ a b, T'' a b ∈ J := merge_mem hJ' _
  have hff : merge (0 : Fin (n + 1)).predAbove (merge j.predAbove T) = T'' := by
    rw [hT''def, hT'def, merge_merge, merge_merge, ← predAbove_triple]
  have hR : IsInfinitesimalBraidFamily (merge j.predAbove T) :=
    merge_isInfinitesimalBraidFamily hT _
  have hJR : ∀ a b, merge j.predAbove T a b ∈ J := merge_mem hJ _
  have hL'' := isJointSolutionOn_leftConjugator hN hT'' hJ''
  obtain ⟨K', hK', cK'⟩ := exists_isCollapse (0 : Fin (n + 1)) hN hR hJR
    (G' := leftConjugator n T'') (by rw [hff]; exact hL'') (natVal_mem_orderedConfigs (n + 1))
  obtain ⟨K, hK, cK⟩ := exists_isCollapse j hN hT hJ hK' (natVal_mem_orderedConfigs (n + 2))
  set A := pairChord (0 : Fin (n + 1)).castSucc T
  set B := pairChord j T
  have hΦ : ∀ a b, Commute (phi A B) (T'' a b) := fun a b => by
    refine (commute_phi hN (hJ _ _) (hJ _ _) ?_ ?_).symm
    · exact (commute_merge _ (commute_pairChord_merge _ hT) a b).symm
    · rw [← hff]
      exact (commute_merge _ (commute_pairChord_merge j hT) a b).symm
  have hblock : leftBlock T j = A := by
    have hs : Finset.univ.filter (fun a : Fin (n + 3) => a < j.castSucc) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def,
        Fin.ext_iff, j, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
      omega
    rw [leftBlock, hs, Finset.sum_singleton]
    rfl
  refine ⟨K, K', hK, hK', cK, fun x hx p hp => ?_, fun p hp => ?_⟩
  · refine cK'.commute hN hR hJR hK' hx (fun q hq => commute_leftConjugator hN hT'' hJ'' ?_ hq) hp
    rw [← hff]
    exact commute_merge _ hx
  rw [hblock]
  refine eqOn_triple_collapse (i := (0 : Fin (n + 1))) (p := fun k => ((k : ℕ) : ℝ))
    (G' := leftConjugator (n + 1) T') (Y' := fun x => K' x * phi A B)
    (G'' := leftConjugator n T'') (Y'' := fun x => leftConjugator n T'' x * phi A B) hN hT hJ
    (isJointSolutionOn_leftConjugator hN hT hJ) (isJointSolutionOn_mul_const hK _)
    (isJointSolutionOn_leftConjugator hN hT' hJ') (isJointSolutionOn_mul_const hK' _) hL'' ?_
    hc (isCollapse_leftConjugator hN hJ') (cK.mul_const _ _)
    (cK'.mul_const _ _) (natVal_mem_orderedConfigs _) ?_ hp
  · have hY'' : IsJointSolutionOn (configForm (merge (0 : Fin (n + 1)).predAbove
        (merge j.predAbove T))) (leftConjugator n T'') (orderedConfigs (n + 1)) := by
      rw [hff]; exact hL''
    exact isJointSolutionOn_mul_const hY'' _
  · exact (commute_leftConjugator hN hT'' hJ'' hΦ (natVal_mem_orderedConfigs (n + 1))).eq.symm

/-- A later pair is regrouped as it is after collapsing the first pair. -/
theorem isRegrouped_far (hN : IsNilpotentSpace J N) {T : Fin (n + 3) → Fin (n + 3) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J) {k : Fin (n + 1)}
    (hk : (k : ℕ) ≠ 0) (h : IsRegrouped (merge (0 : Fin (n + 2)).predAbove T) k) :
    IsRegrouped T k.succ := by
  set T' := merge (0 : Fin (n + 2)).predAbove T with hT'def
  obtain ⟨H, H', hH, hH', cH, hcomm, hEq⟩ := h
  obtain ⟨K₁, hK₁, cK₁⟩ :=
    exists_isCollapse (0 : Fin (n + 2)) hN hT hJ hH (natVal_mem_orderedConfigs (n + 2))
  have hR : IsInfinitesimalBraidFamily (merge k.succ.predAbove T) :=
    merge_isInfinitesimalBraidFamily hT _
  have hJR : ∀ a b, merge k.succ.predAbove T a b ∈ J := merge_mem hJ _
  have hij : ((0 : Fin (n + 2)) : ℕ) + 2 ≤ (k.succ : ℕ) := by simp; omega
  have hj : (k : ℕ) + 1 = (k.succ : ℕ) := by simp
  have hi : ((0 : Fin (n + 1)) : ℕ) = ((0 : Fin (n + 2)) : ℕ) := by simp
  have hf := predAbove_comm_of_separated hij hj hi
  have hff : merge k.predAbove T' =
      merge (0 : Fin (n + 1)).predAbove (merge k.succ.predAbove T) := by
    rw [hT'def, merge_merge, merge_merge, hf]
  obtain ⟨K', hK', cK'⟩ := exists_isCollapse (0 : Fin (n + 1)) hN hR hJR
    (G' := H') (by rw [← hff]; exact hH') (natVal_mem_orderedConfigs (n + 1))
  obtain ⟨K, hK, cK⟩ := exists_isCollapse k.succ hN hT hJ hK' (natVal_mem_orderedConfigs (n + 2))
  have hKK : EqOn K₁ K (orderedConfigs (n + 3)) :=
    eqOn_collapse_collapse hN hT hJ (splitDir_eq_of_separated hij hj)
      (splitDir_eq_of_separated' hij hi) hf (doubleDir_comm_of_separated hij hj hi)
      hK₁ hK cK₁ cH cK cK' (natVal_mem_orderedConfigs (n + 1))
  refine ⟨K, K', hK, hK', cK, fun x hx p hp => ?_, fun p hp => ?_⟩
  · exact cK'.commute hN hR hJR hK' hx
      (fun q hq => hcomm x (fun a b => hff ▸ commute_merge _ hx a b) q hq) hp
  rw [← hKK hp, ← leftBlock_merge hk, ← pairChord_merge hk]
  have c' : IsCollapse 0 T (fun x => K₁ x * phi (leftBlock T' k) (pairChord k T'))
      (leftConjugator (n + 1) T') := fun q hq => by
    rw [hEq q hq]
    exact cK₁.mul_const 0 _ q hq
  exact (isCollapse_leftConjugator hN hJ).eqOn 0 hN hT hJ
    (isJointSolutionOn_leftConjugator hN hT hJ) (isJointSolutionOn_mul_const hK₁ _) c'
    (natVal_mem_orderedConfigs (n + 2)) hp

/-- Every pair is regrouped by the associator with the block before it. -/
theorem isRegrouped (hN : IsNilpotentSpace J N) :
    ∀ {n : ℕ} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}, IsInfinitesimalBraidFamily T →
      (∀ a b, T a b ∈ J) → ∀ i : Fin n, IsRegrouped T i
  | 0, _, _, _, i => i.elim0
  | n + 1, T, hT, hJ, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact isRegrouped_first hN hT hJ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.isLt; omega⟩
    rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · obtain rfl : k = 0 := Fin.ext hk
      exact isRegrouped_second hN hT hJ
    exact isRegrouped_far hN hT hJ hk
      (isRegrouped hN (merge_isInfinitesimalBraidFamily hT _) (merge_mem hJ _) k)

/-- Transport along a half-turn, exchanged, carries the left conjugator to itself times the
left-bracketed crossing. -/
theorem transport_leftConjugator {T : Fin (n + 1) → Fin (n + 1) → 𝔸} (hN : IsNilpotentSpace J N)
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J) (i : Fin n) {e : 𝔸}
    (he1 : e * e = 1) (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b)) {P : ℝ → 𝔸}
    (hP0 : P 0 = 1)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (halfTurnRate T i s * P s) (Icc 0 1) s) :
    e * P 1 * leftConjugator n T (fun k => ((k : ℕ) : ℝ)) =
      leftConjugator n T (fun k => ((k : ℕ) : ℝ)) * leftCrossing T e i := by
  obtain ⟨K, K', hK, -, cK, hcomm, hEq⟩ := isRegrouped hN hT hJ i
  have hc := crossing hN hT hJ he1 he hK cK
    (hcomm e (commute_exchange_merge i he1 he) _ (halfTurnCentre_mem i))
    (hcomm _ (commute_pairChord_merge i hT) _ (halfTurnCentre_mem i)) hP0 hP
  rw [hEq (fun k => ((k : ℕ) : ℝ)) (Nat.strictMono_cast.comp Fin.val_strictMono), ← mul_assoc,
    hc, leftCrossing]
  simp only [mul_assoc]
  rw [← mul_assoc (phi (leftBlock T i) (pairChord i T)) (phi (pairChord i T) _),
    phi_swap_mul_phi hN (hJ _ _) (leftBlock_mem hJ i), one_mul]

end Canon.NilpotentODE
