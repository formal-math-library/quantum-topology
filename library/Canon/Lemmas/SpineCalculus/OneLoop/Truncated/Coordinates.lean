/-
Points of a truncated tetrahedron with decreasing coordinates.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# The prism over a chamber of a truncated tetrahedron

The points of a truncated tetrahedron whose coordinates decrease are those with the steps
`x d - x (d + 1)` given by weights `q` of the dimensions `1, 2, 3` and a height `t`: at height `0`
they lie on the truncation triangle and at height `1` the two largest coordinates agree.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_drop_eq`: every such point has weights and a height.
* `SpineCalculus.OneLoop.Truncated.eq_of_drop_eq`: they are unique.
* `SpineCalculus.OneLoop.Truncated.level_iff_of_antitone`: orders that sort a point agree at its
  steps.
-/

noncomputable section

open Finset Equiv Set TuraevViro

namespace SpineCalculus.OneLoop.Truncated

/-- The size of a step at the dimension `d` in the height `t`, for unit weight there. -/
def layer (d : Fin 4) (t : ℝ) : ℝ :=
  t / ((d : ℕ) + 1) + (1 - t) / (3 * (d : ℕ))

/-- The steps at a point of the prism. -/
def drop (q : Fin 4 → ℝ) (t : ℝ) (d : Fin 4) : ℝ :=
  if d = 0 then (1 - t) * (2 / 3 - ∑ e, q e / (3 * (e : ℕ))) else q d * layer d t

/-- The point with decreasing coordinates that has given steps. -/
def ofDrops (a : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ d, if i ≤ d then a d else 0

/-- The weights of a point of the prism. -/
structure IsPrismWeight (q : Fin 4 → ℝ) (t : ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ q d
  zero : q 0 = 0
  sum : ∑ d, q d = 1
  height_nonneg : 0 ≤ t
  height_le : t ≤ 1

/-- Coordinates with steps: the four formulas. -/
theorem ofDrops_eq (a : Fin 4 → ℝ) :
    ofDrops a = ![a 0 + a 1 + a 2 + a 3, a 1 + a 2 + a 3, a 2 + a 3, a 3] := by
  funext i
  fin_cases i <;> simp [ofDrops, Fin.sum_univ_four]

/-- The steps of a point of the prism, one by one. -/
theorem drop_apply (q : Fin 4 → ℝ) (t : ℝ) :
    drop q t 0 = (1 - t) * (2 / 3 - (q 1 / 3 + q 2 / 6 + q 3 / 9)) ∧
      drop q t 1 = q 1 * (t / 2 + (1 - t) / 3) ∧
      drop q t 2 = q 2 * (t / 3 + (1 - t) / 6) ∧
      drop q t 3 = q 3 * (t / 4 + (1 - t) / 9) := by
  simp [drop, layer, Fin.sum_univ_four]
  norm_num

variable {q : Fin 4 → ℝ} {t : ℝ}

/-- The steps are nonnegative, and the first is positive below the top. -/
theorem IsPrismWeight.drop_nonneg (h : IsPrismWeight q t) (d : Fin 4) : 0 ≤ drop q t d := by
  obtain ⟨h0, h1, h2, h3⟩ := drop_apply q t
  have hs := h.sum
  rw [Fin.sum_univ_four, h.zero] at hs
  have := h.nonneg 1; have := h.nonneg 2; have := h.nonneg 3
  have := h.height_nonneg; have := h.height_le
  fin_cases d <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1,
      h2, h3] <;>
    apply mul_nonneg <;> linarith

/-- A step is zero exactly without weight, the first exactly at the top. -/
theorem IsPrismWeight.drop_ne_zero_iff (h : IsPrismWeight q t) (d : Fin 4) :
    drop q t d ≠ 0 ↔ if d = 0 then t < 1 else q d ≠ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := drop_apply q t
  have hs := h.sum
  rw [Fin.sum_univ_four, h.zero] at hs
  have := h.nonneg 1; have := h.nonneg 2; have := h.nonneg 3
  have := h.height_nonneg; have := h.height_le
  fin_cases d <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3,
    if_true, Fin.reduceEq, if_false, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
  · exact ⟨fun hh => lt_of_le_of_ne h.height_le (Ne.symm hh.1),
      fun hh => ⟨hh.ne', fun e => by linarith⟩⟩
  all_goals exact ⟨And.left, fun hh => ⟨hh, fun e => by linarith⟩⟩

/-- The point of the prism lies in the truncated tetrahedron, for any permutation. -/
theorem IsPrismWeight.mem_truncatedTetrahedron (h : IsPrismWeight q t) (π : Perm (Fin 4))
    (I : Fin 4 → Prop) : ofDrops (drop q t) ∘ π.symm ∈ truncatedTetrahedron I := by
  have ha := h.drop_nonneg
  obtain ⟨h0, h1, h2, h3⟩ := drop_apply q t
  have hs := h.sum
  rw [Fin.sum_univ_four, h.zero] at hs
  have := h.height_nonneg; have := h.height_le
  refine ⟨⟨fun i => ?_, ?_⟩, fun a _ => ?_⟩
  · show 0 ≤ ∑ d, if π.symm i ≤ d then drop q t d else 0
    exact sum_nonneg fun d _ => by split_ifs <;> simp [ha d]
  · show ∑ i, ofDrops (drop q t) (π.symm i) = 1
    rw [Equiv.sum_comp π.symm (ofDrops (drop q t)), ofDrops_eq, Fin.sum_univ_four]
    simp [h0, h1, h2, h3]
    linear_combination (t + (1 - t) / 3) * hs
  · have := ha 0; have := ha 1; have := ha 2; have := ha 3
    have key : ∀ i, ofDrops (drop q t) i ≤ drop q t 0 + drop q t 1 + drop q t 2 + drop q t 3 := by
      intro i
      rw [ofDrops_eq]
      fin_cases i <;> simp <;> linarith
    refine (key _).trans ?_
    rw [h0, h1, h2, h3]
    have := h.nonneg 1; have := h.nonneg 2; have := h.nonneg 3
    nlinarith

/-- Permutations that keep the steps keep the point. -/
theorem ofDrops_comp_eq {a : Fin 4 → ℝ} {σ : Perm (Fin 4)}
    (h : ∀ d, a d ≠ 0 → ∀ i, σ i ≤ d ↔ i ≤ d) : ofDrops a ∘ σ = ofDrops a := by
  funext i
  show (∑ d, if σ i ≤ d then a d else 0) = ∑ d, if i ≤ d then a d else 0
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : a d = 0
  · simp [hd]
  · simp [h d hd i]

/-- The coordinates decrease. -/
theorem antitone_ofDrops {a : Fin 4 → ℝ} (ha : ∀ d, 0 ≤ a d) : Antitone (ofDrops a) :=
  fun i j hij => by
    show (∑ d, if j ≤ d then a d else 0) ≤ ∑ d, if i ≤ d then a d else 0
    refine sum_le_sum fun d _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | exact ha d | exact absurd (hij.trans h1) h2

/-- Two arrangements in decreasing order are one. -/
theorem comp_eq_comp_of_antitone {y : Fin 4 → ℝ} {π π' : Perm (Fin 4)} (h : Antitone (y ∘ π))
    (h' : Antitone (y ∘ π')) : y ∘ π = y ∘ π' := by
  have := Tuple.unique_monotone (f := fun i => -y i) (σ := π) (τ := π')
    (fun i j hij => neg_le_neg (h hij)) fun i j hij => neg_le_neg (h' hij)
  exact funext fun i => neg_injective (congrFun this i)

/-- **Orders that sort a point agree at its steps.** -/
theorem level_iff_of_antitone {a y : Fin 4 → ℝ} {π π' : Perm (Fin 4)} (ha : ∀ d, 0 ≤ a d)
    (hy : y ∘ π = ofDrops a) (h' : Antitone (y ∘ π')) {d : Fin 4} (hd : a d ≠ 0) (i : Fin 4) :
    π.symm (π' i) ≤ d ↔ i ≤ d := by
  have heq : y ∘ π' = ofDrops a :=
    (comp_eq_comp_of_antitone (hy ▸ antitone_ofDrops ha) h').symm.trans hy
  have hkey : ∀ j k, j ≤ d → ¬k ≤ d → ofDrops a k < ofDrops a j := fun j k hj hk =>
    sum_lt_sum (fun e _ => by
      by_cases hke : k ≤ e
      · rw [if_pos hke, if_pos (hj.trans ((not_le.1 hk).le.trans hke))]
      · rw [if_neg hke]
        split_ifs <;> first | exact ha e | exact le_rfl)
      ⟨d, Finset.mem_univ d, by rw [if_pos hj, if_neg hk]; exact lt_of_le_of_ne (ha d) (Ne.symm hd)⟩
  have hsame : ofDrops a (π.symm (π' i)) = ofDrops a i := by
    have h1 := congrFun hy (π.symm (π' i))
    have h2 := congrFun heq i
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    rw [← h1, h2]
  by_cases h1 : π.symm (π' i) ≤ d <;> by_cases h2 : i ≤ d <;> simp only [h1, h2]
  · exact absurd hsame (hkey _ _ h1 h2).ne'
  · exact absurd hsame (hkey _ _ h2 h1).ne

/-- The height is determined by the steps. -/
theorem eq_of_drop_eq {q' : Fin 4 → ℝ} {t' : ℝ} (h : IsPrismWeight q t)
    (h' : IsPrismWeight q' t') (he : drop q t = drop q' t') : q = q' ∧ t = t' := by
  obtain ⟨-, h1, h2, h3⟩ := drop_apply q t
  obtain ⟨-, g1, g2, g3⟩ := drop_apply q' t'
  rw [he, g1] at h1; rw [he, g2] at h2; rw [he, g3] at h3
  have hs := h.sum; have hs' := h'.sum
  rw [Fin.sum_univ_four, h.zero] at hs
  rw [Fin.sum_univ_four, h'.zero] at hs'
  have := h.nonneg 1; have := h.nonneg 2; have := h.nonneg 3
  have := h'.nonneg 1; have := h'.nonneg 2; have := h'.nonneg 3
  have := h.height_nonneg; have := h.height_le
  have := h'.height_nonneg; have := h'.height_le
  have ht : t = t' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have e1 : q' 1 ≤ q 1 := by nlinarith
      have e2 : q' 2 ≤ q 2 := by nlinarith
      have e3 : q' 3 ≤ q 3 := by nlinarith
      have f1 : q 1 = q' 1 := by linarith
      have f2 : q 2 = q' 2 := by linarith
      have f3 : q 3 = q' 3 := by linarith
      nlinarith
    · have e1 : q 1 ≤ q' 1 := by nlinarith
      have e2 : q 2 ≤ q' 2 := by nlinarith
      have e3 : q 3 ≤ q' 3 := by nlinarith
      have f1 : q 1 = q' 1 := by linarith
      have f2 : q 2 = q' 2 := by linarith
      have f3 : q 3 = q' 3 := by linarith
      nlinarith
  subst ht
  refine ⟨funext fun d => ?_, rfl⟩
  fin_cases d
  · exact h.zero.trans h'.zero.symm
  all_goals
    refine mul_right_cancel₀ (ne_of_gt ?_) (by first | exact h1.symm | exact h2.symm | exact
        h3.symm)
    linarith

/-- **Every point with decreasing coordinates has weights and a height.** -/
theorem exists_drop_eq {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (hanti : Antitone x)
    (h23 : x 0 ≤ 2 / 3) : ∃ q t, IsPrismWeight q t ∧ ofDrops (drop q t) = x := by
  have hsum := hx.2
  rw [Fin.sum_univ_four] at hsum
  have h01 := hanti (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hanti (show (1 : Fin 4) ≤ 2 by decide)
  have h23' := hanti (show (2 : Fin 4) ≤ 3 by decide)
  have h3 := hx.1 3
  let H : ℝ → ℝ := fun t => (x 1 - x 2) / (t / 2 + (1 - t) / 3) +
    (x 2 - x 3) / (t / 3 + (1 - t) / 6) + x 3 / (t / 4 + (1 - t) / 9)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < t / 2 + (1 - t) / 3 ∧ 0 < t / 3 + (1 - t) / 6 ∧
      0 < t / 4 + (1 - t) / 9 := fun t ht =>
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hcont : ContinuousOn H (Icc 0 1) := by
    refine ((continuousOn_const.div ?_ ?_).add (continuousOn_const.div ?_ ?_)).add
      (continuousOn_const.div ?_ ?_)
    all_goals first
      | fun_prop
      | exact fun t ht => by have := hpos t ht; exact ne_of_gt (by tauto)
  obtain ⟨t, ht, hHt⟩ : (1 : ℝ) ∈ H '' Icc 0 1 := by
    refine intermediate_value_Icc' zero_le_one hcont ⟨?_, ?_⟩
    · show H 1 ≤ 1
      simp only [H]
      norm_num
      linarith
    · show 1 ≤ H 0
      simp only [H]
      norm_num
      linarith
  obtain ⟨p1, p2, p3⟩ := hpos t ht
  refine ⟨![0, (x 1 - x 2) / (t / 2 + (1 - t) / 3), (x 2 - x 3) / (t / 3 + (1 - t) / 6),
    x 3 / (t / 4 + (1 - t) / 9)], t, ⟨fun d => ?_, rfl, ?_, ht.1, ht.2⟩, ?_⟩
  · fin_cases d <;> simp <;> apply div_nonneg <;> linarith
  · rw [Fin.sum_univ_four]
    simp only [H] at hHt
    simpa [add_assoc] using hHt
  obtain ⟨g0, g1, g2, g3⟩ := drop_apply ![0, (x 1 - x 2) / (t / 2 + (1 - t) / 3),
    (x 2 - x 3) / (t / 3 + (1 - t) / 6), x 3 / (t / 4 + (1 - t) / 9)] t
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    div_mul_cancel₀ _ p1.ne', div_mul_cancel₀ _ p2.ne', div_mul_cancel₀ _ p3.ne'] at g0 g1 g2 g3
  rw [ofDrops_eq, g1, g2, g3, g0]
  simp only [H] at hHt
  generalize hA : (x 1 - x 2) / (t / 2 + (1 - t) / 3) = A at *
  generalize hB : (x 2 - x 3) / (t / 3 + (1 - t) / 6) = B at *
  generalize hC : x 3 / (t / 4 + (1 - t) / 9) = C at *
  rw [div_eq_iff p1.ne'] at hA
  rw [div_eq_iff p2.ne'] at hB
  rw [div_eq_iff p3.ne'] at hC
  funext i
  fin_cases i <;> simp
  linear_combination -hsum + 2 * hA + 3 * hB + 4 * hC + (t + (1 - t) / 3) * hHt

end SpineCalculus.OneLoop.Truncated

end
