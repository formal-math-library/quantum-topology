/-
Passages through the blocks of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze

/-!
# A passage through a block

Straight lines lead from the triangle at the corner `0` of a block to the triangle at another
corner, from each point to the one with these two coordinates exchanged.

## Main definitions

* `FundamentalShadowLink.cross`: the passage.
* `FundamentalShadowLink.progress`, `FundamentalShadowLink.lane`: its inverse.
-/

noncomputable section

open Set

open scoped unitInterval

namespace FundamentalShadowLink

variable {a l : Fin 3} {r : I} {y : stdSimplex ℝ (Fin 3)} {x : Block}

/-- What the coordinate of the corner `0` has lost and that of `a.succ` has gained. -/
def shift (a : Fin 3) (r : I) (y : stdSimplex ℝ (Fin 3)) : ℝ :=
  r * (2 / 3 - y.1 a / 3)

/-- The exchange keeps both coordinates in their range. -/
theorem shift_mem : 0 ≤ shift a r y ∧ y.1 a / 3 + shift a r y ≤ 2 / 3 := by
  have h₁ := y.2.1 a
  have h₂ : y.1 a ≤ 1 := stdSimplex.le_one y a
  refine ⟨mul_nonneg r.2.1 (by linarith), ?_⟩
  have h₃ : shift a r y ≤ 1 * (2 / 3 - y.1 a / 3) :=
    mul_le_mul_of_nonneg_right r.2.2 (by linarith)
  linarith

/-- The point at the time `r` of the passage from the corner `0` to the corner `a.succ`, on the line
with the place `y` in the triangle. -/
def cross (a : Fin 3) (r : I) (y : stdSimplex ℝ (Fin 3)) : Block :=
  ⟨Fin.cons (2 / 3 - shift a r y) fun l => y.1 l / 3 + if l = a then shift a r y else 0, by
    have h := shift_mem (a := a) (r := r) (y := y)
    refine ⟨fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Fin.cons_zero]
        constructor <;> linarith [y.2.1 a]
      · simp only [Fin.cons_succ]
        have h₁ := y.2.1 l
        have h₂ : y.1 l ≤ 1 := stdSimplex.le_one y l
        split_ifs with hl
        · subst hl
          constructor <;> linarith
        · constructor <;> linarith
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ← Finset.sum_div, y.2.2,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring⟩

/-- The coordinate of the first corner. -/
theorem cross_zero : (cross a r y).1 0 = 2 / 3 - shift a r y := rfl

/-- The other coordinates. -/
theorem cross_succ : (cross a r y).1 l.succ = y.1 l / 3 + if l = a then shift a r y else 0 := rfl

/-- The coordinate of the second corner. -/
theorem cross_same : (cross a r y).1 a.succ = y.1 a / 3 + shift a r y := by
  rw [cross_succ, if_pos rfl]

/-- The coordinates that do not change. -/
theorem cross_of_ne (h : l ≠ a) : (cross a r y).1 l.succ = y.1 l / 3 := by
  rw [cross_succ, if_neg h, add_zero]

/-- The passage is continuous. -/
theorem continuous_cross (a : Fin 3) :
    Continuous fun x : I × stdSimplex ℝ (Fin 3) => cross a x.1 x.2 := by
  have hy : ∀ l, Continuous fun x : I × stdSimplex ℝ (Fin 3) => x.2.1 l := fun l =>
    (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous fun x : I × stdSimplex ℝ (Fin 3) => shift a x.1 x.2 :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub ((hy a).div_const 3))
  refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun l => ?_)) _
  · simp only [Fin.cons_zero]
    exact continuous_const.sub hs
  · simp only [Fin.cons_succ]
    refine ((hy l).div_const 3).add ?_
    split_ifs
    exacts [hs, continuous_const]

/-- The passage begins in the triangle at the corner `0`. -/
theorem cross_start : cross a 0 y = slab 1 y := by
  refine Subtype.ext (funext (Fin.cases ?_ fun l => ?_))
  · rw [cross_zero, slab_zero]
    simp [shift]
    norm_num
  · rw [cross_succ, slab_succ]
    simp [shift]
    ring

/-- It ends in the triangle at the corner `a.succ`. -/
theorem cross_stop : cross a 1 y = permBlock (Equiv.swap 0 a.succ) (slab 1 y) := by
  refine Subtype.ext (funext (Fin.cases ?_ fun l => ?_))
  · simp only [permBlock, Equiv.symm_swap, Equiv.swap_apply_left, slab_succ, cross_zero, shift]
    simp
    ring
  · by_cases h : l = a
    · subst h
      simp only [permBlock, Equiv.symm_swap, Equiv.swap_apply_right, slab_zero, cross_same, shift]
      simp
      norm_num
    · simp only [permBlock, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l)
        ((Fin.succ_injective 3).ne h), slab_succ, cross_of_ne h]
      simp
      ring

/-- Only the ends lie on triangles. -/
theorem cross_eq_two_thirds {k : Fin 4} (h : (cross a r y).1 k = 2 / 3) :
    k = 0 ∧ r = 0 ∨ k = a.succ ∧ r = 1 := by
  have ha : y.1 a ≤ 1 := stdSimplex.le_one y a
  revert h
  refine Fin.cases (fun h => Or.inl ⟨rfl, ?_⟩) (fun l h => ?_) k
  · rw [cross_zero, sub_eq_self, shift, mul_eq_zero, or_iff_left (by linarith)] at h
    exact Subtype.ext h
  · have hl : y.1 l ≤ 1 := stdSimplex.le_one y l
    by_cases hla : l = a
    · subst hla
      rw [cross_same, shift] at h
      have h₁ : ((r : ℝ) - 1) * (2 / 3 - y.1 l / 3) = 0 := by linarith
      rw [mul_eq_zero, or_iff_left (by linarith), sub_eq_zero] at h₁
      exact Or.inr ⟨rfl, Subtype.ext h₁⟩
    · rw [cross_of_ne hla] at h
      linarith

/-- The time at which a point is passed. -/
def progress (a : Fin 3) (x : Block) : I :=
  ⟨(2 / 3 - x.1 0) / (4 / 3 - x.1 0 - x.1 a.succ), by
    have h₀ := (x.2.1 0).2
    have h₁ := (x.2.1 a.succ).2
    have h₂ := apply_le_of_ne x (Fin.succ_ne_zero a)
    have h₃ : 0 < 4 / 3 - x.1 0 - x.1 a.succ := by linarith
    exact ⟨div_nonneg (by linarith) h₃.le, (div_le_one h₃).2 (by linarith)⟩⟩

/-- The line on which a point is passed. -/
def lane (a : Fin 3) (x : Block) (l : Fin 3) : ℝ :=
  3 * x.1 l.succ + if l = a then 3 * x.1 0 - 2 else 0

/-- The time is read off the point. -/
theorem progress_cross : progress a (cross a r y) = r := by
  have ha : y.1 a ≤ 1 := stdSimplex.le_one y a
  refine Subtype.ext ?_
  show (2 / 3 - (cross a r y).1 0) / (4 / 3 - (cross a r y).1 0 - (cross a r y).1 a.succ) = r
  rw [cross_zero, cross_same, div_eq_iff (by linarith), shift]
  ring

/-- The line is read off the point. -/
theorem lane_cross : lane a (cross a r y) = y.1 := by
  funext l
  rw [lane, cross_zero, cross_succ]
  split_ifs with h <;> ring

/-- The places that are passed. -/
theorem exists_cross_eq (h : ∀ l, 0 ≤ lane a x l) : ∃ r y, cross a r y = x := by
  have hs : ∑ l, lane a x l = 1 := by
    have h₁ := x.2.2
    rw [Fin.sum_univ_succ] at h₁
    simp only [lane, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linarith
  have h₂ := apply_le_of_ne x (Fin.succ_ne_zero a)
  have h₃ : (4 : ℝ) / 3 - x.1 0 - x.1 a.succ ≠ 0 := by linarith
  have h₄ : shift a (progress a x) ⟨lane a x, h, hs⟩ = 2 / 3 - x.1 0 := by
    simp only [shift, progress, lane, if_true]
    rw [div_mul_eq_mul_div, div_eq_iff h₃]
    ring
  refine ⟨progress a x, ⟨lane a x, h, hs⟩, Subtype.ext (funext (Fin.cases ?_ fun l => ?_))⟩
  · rw [cross_zero, h₄]
    ring
  · rw [cross_succ, h₄]
    simp only [lane]
    split_ifs <;> ring

/-- The time depends continuously on the point. -/
theorem continuous_progress (a : Fin 3) : Continuous (progress a) := by
  have hx : ∀ k, Continuous fun x : Block => x.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  refine Continuous.subtype_mk ((continuous_const.sub (hx 0)).div
    ((continuous_const.sub (hx 0)).sub (hx a.succ)) fun x => ?_) _
  have h₂ := apply_le_of_ne x (Fin.succ_ne_zero a)
  show (4 : ℝ) / 3 - x.1 0 - x.1 a.succ ≠ 0
  linarith

/-- The line depends continuously on the point. -/
theorem continuous_lane (a l : Fin 3) : Continuous fun x => lane a x l := by
  have hx : ∀ k, Continuous fun x : Block => x.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  refine (continuous_const.mul (hx _)).add ?_
  split_ifs
  exacts [(continuous_const.mul (hx 0)).sub continuous_const, continuous_const]

end FundamentalShadowLink
