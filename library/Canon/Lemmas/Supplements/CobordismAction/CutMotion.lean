import Canon.Lemmas.Supplements.CobordismAction.CutCore
import Canon.Lemmas.Supplements.CobordismAction.RegionMotion

/-!
# The collapse as a motion of the strand region

## Main definitions

* `Supplements.collapseMotion len`: the collapse of the strand region of a standard cell, with the
  positions round the strands and beads.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- A motion towards the centre of a gap does not lead over the ends of the intervals. -/
theorem mem_Ioo_of_sub_mul_gapOffset {n : ℕ} {x θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (h : 1 ≤ gapOffset x ^ 2 → θ = 0) (h₂ : x - θ * gapOffset x ∈ Set.Ioo (-3) (4 * (n : ℝ) - 1)) :
    x ∈ Set.Ioo (-3) (4 * (n : ℝ) - 1) := by
  rcases le_or_gt 1 (gapOffset x ^ 2) with h₃ | h₃
  · rwa [h h₃, zero_mul, sub_zero] at h₂
  · obtain ⟨h₄, h₅⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h₃)
    obtain ⟨h₆, h₇⟩ := h₂
    have hx : x = 4 * round (x / 4) + gapOffset x := by rw [gapOffset]; ring
    have h₈ : -1 ≤ (1 - θ) * gapOffset x := by nlinarith
    have h₉ : (1 - θ) * gapOffset x ≤ 1 := by nlinarith
    have h₁₀ : (-1 : ℤ) < round (x / 4) := by
      have : (-1 : ℝ) < round (x / 4) := by linarith
      exact_mod_cast this
    have h₁₁ : round (x / 4) < (n : ℤ) := by
      have : (round (x / 4) : ℝ) < n := by linarith
      exact_mod_cast this
    have h₁₂ : (0 : ℝ) ≤ round (x / 4) := by exact_mod_cast (by omega : 0 ≤ round (x / 4))
    have h₁₃ : (round (x / 4) : ℝ) + 1 ≤ n := by exact_mod_cast h₁₁
    constructor <;> linarith

/-- No point moves into the box of a standard cell. -/
theorem mem_boxFamily_of_regionCollapse {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) {q : Fin 3 → ℝ}
    {u : ExtSimplex (Cell.standard len).dim}
    (h : (regionCollapse s q, u) ∈ boxFamily (Cell.standard len).I) :
    (q, u) ∈ boxFamily (Cell.standard len).I := by
  have hbox : ∀ y : Fin 3 → ℝ, (y, u) ∈ boxFamily (Cell.standard len).I ↔
      ∀ i, y i ∈ Set.Ioo (-3) (4 * (len i : ℝ) - 1) := fun y => forall_congr' fun i => by
    have ha : ((Cell.standard len).I i).a 0 u = -3 := by
      change 4 * (((0 : Fin (len i + 1)) : ℕ) : ℝ) - 3 = -3
      simp
    rw [ha]
    rfl
  rw [hbox] at h ⊢
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (gapOffset (q 2) ^ 2)
  intro i
  have hi := h i
  fin_cases i
  · refine mem_Ioo_of_sub_mul_gapOffset (mul_nonneg h₀ w₀) (mul_le_one₀ h₁ w₀ w₁) (fun h => ?_)
      (by rw [mul_assoc]; exact hi)
    rw [coreWeight_of_le, mul_zero]
    change 1 ≤ gapOffset (q 0) ^ 2 at h
    linarith [sq_nonneg (gapOffset (q 1))]
  · refine mem_Ioo_of_sub_mul_gapOffset (mul_nonneg h₀ w₀) (mul_le_one₀ h₁ w₀ w₁) (fun h => ?_)
      (by rw [mul_assoc]; exact hi)
    rw [coreWeight_of_le, mul_zero]
    change 1 ≤ gapOffset (q 1) ^ 2 at h
    linarith [sq_nonneg (gapOffset (q 0))]
  · refine mem_Ioo_of_sub_mul_gapOffset (mul_nonneg (mul_nonneg h₀ w₀) v₀)
      (mul_le_one₀ (mul_le_one₀ h₁ w₀ w₁) v₀ v₁) (fun h => ?_)
      (by rw [mul_assoc, mul_assoc]; exact hi)
    rw [coreWeight_of_le (r := gapOffset (q 2) ^ 2), mul_zero]
    change 1 ≤ gapOffset (q 2) ^ 2 at h
    linarith

/-- The collapse of the strand region of a standard cell, with the positions of the points round its
strands and beads. -/
def collapseMotion (len : Fin 3 → ℕ) : RegionMotion (Cell.standard len) 7 where
  core := cutCore
  beads := {q | gapOffset (q 2) ^ 2 ≤ 9 / 16}
  pos _ := cutPosition
  map := regionCollapse
  inv _ := cutReturn
  contDiff_pos := contDiff_cutPosition.comp contDiff_snd
  contDiff_map := contDiff_regionCollapse
  contDiff_inv := contDiff_cutReturn.comp contDiff_snd
  inv_apply _ ht := cutReturn_cutPosition ht.1 ht.2
  isClosed_core := isClosed_cutCore
  isClosed_beads := isClosed_le (continuous_gapOffset_sq.comp (continuous_apply 2)) continuous_const
  notMem_core _ := notMem_cutCore_of_inSlab
  notMem_beads y h h' := by
    have h' : gapOffset (y.1 2) ^ 2 ≤ 9 / 16 := h'
    linarith [one_le_gapOffset_sq h]
  isBounded_pos := by
    obtain ⟨R, hR⟩ := exists_abs_cutPosition_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin 7 → ℝ)) (r := R)).subset ?_
    rintro _ ⟨t, -, q, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hR q 0))]
    exact hR q
  map_of_notMem t _ q hq := regionCollapse_of_le (by
    have : 3 / 4 < gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := not_le.1 hq
    linarith) t
  map_mem t ht q := (regionCollapse_mem_cutCore_iff ht.1 ht.2).2
  pos_of_notMem _ _ q hq q' hq' := (cutPosition_of_notMem hq).trans (cutPosition_of_notMem hq').symm
  fderiv_pos t ht q h := fderiv_cutPosition_height
    ((not_le.1 h).trans_le (gapOffset_regionCollapse_le ht.1 ht.2 q))
  fderiv_map t ht q h := fderiv_regionCollapse_height
    ((not_le.1 h).trans_le (gapOffset_regionCollapse_le ht.1 ht.2 q)) t
  height t ht q s h := by
    have h₁ : 1 ≤ gapOffset (q 2) ^ 2 :=
      (one_le_gapOffset_sq h).trans (gapOffset_regionCollapse_le ht.1 ht.2 q)
    filter_upwards [(continuous_gapOffset_sq.comp (continuous_apply 2)).continuousAt.eventually
      (lt_mem_nhds (show 1 / 2 < gapOffset (q 2) ^ 2 by linarith))] with q' hq'
    show q' 2 - t * (_ * (coreWeight (gapOffset (q' 2) ^ 2) * _)) = q' 2
    rw [coreWeight_of_le (show 1 / 2 < gapOffset (q' 2) ^ 2 from hq').le]
    simp
  box t ht _ _ := mem_boxFamily_of_regionCollapse ht.1 ht.2

end Supplements
