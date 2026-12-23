/-
The edges of the boxes of a diagram.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Strand
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Page

/-!
# The edges of drawn boxes

Near its lower and its upper edge a drawn box stands straight over its slots.

## Main definitions and results

* `Supplements.GraphHQFT.edgeAngle`: the angles of the lower and the upper edge of the page.
* `Supplements.GraphHQFT.drawnBox_slot`: the points of a box over its slots.
* `Supplements.GraphHQFT.exists_slot_of_boxEdge`: an edge meets no other slots.
-/

open Set
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (portPlace spacePoint)

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

/-- The angle of the lower (`false`) or the upper edge of the page. -/
def edgeAngle (top : Bool) : ℝ :=
  Real.pi / 4 * (1 - 2 * level top)

/-- The angle of the lower edge. -/
theorem edgeAngle_false : edgeAngle false = Real.pi / 4 := by
  simp [edgeAngle, level]

/-- The angle of the upper edge. -/
theorem edgeAngle_true : edgeAngle true = -(Real.pi / 4) := by
  simp [edgeAngle, level]
  ring

/-- The edges of the page are an eighth turn from its middle. -/
theorem abs_edgeAngle (top : Bool) : |edgeAngle top| = Real.pi / 4 := by
  have hpi := Real.pi_pos
  cases top
  · rw [edgeAngle_false, abs_of_pos (by linarith)]
  · rw [edgeAngle_true, abs_neg, abs_of_pos (by linarith)]

/-- The edges of the page are where the strands stand in their slots. -/
theorem abs_edgeAngle_le (top : Bool) : |edgeAngle top| ≤ Real.pi / 2 := by
  linarith [abs_edgeAngle top, Real.pi_pos]

variable {κ : Type*} [DecidableEq κ] {w : κ → ℕ} {page : List (Option κ)} {c : κ}

/-- The slots of a box are over its edge. -/
theorem boxEdge_slot {j : ℕ} (hj : j < w c) :
    boxEdge w page c (portPlace (w c) j (1 / 2)) = (slotsBefore w page c + j : ℕ) := by
  rw [boxEdge, portPlace]
  rcases h : w c with _ | r
  · omega
  · have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h4 : (4 * ((r + 1 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith
    simp only
    push_cast at h4 ⊢
    field_simp
    ring

/-- The slots of a box lie on its edge. -/
theorem portPlace_slot_mem {m j : ℕ} (hj : j < m) : portPlace m j (1 / 2) ∈ Icc (0 : ℝ) 1 :=
  RibbonGraph.portPlace_mem (⟨j, hj⟩ : Fin m) (by norm_num)

/-- To the left of a box stands less than the whole page. -/
theorem length_leftBoxes_lt (hc : some c ∈ page) : (leftBoxes page c).length < page.length := by
  rw [leftBoxes]
  refine lt_of_le_of_ne (List.takeWhile_prefix _).length_le fun h => ?_
  have h' := (List.takeWhile_prefix (fun a => decide (a ≠ some c)) (l := page)).eq_of_length h
  rw [List.takeWhile_eq_self_iff] at h'
  simpa using h' _ hc

/-- How far an edge of a box reaches. -/
theorem boxEdge_mem (hc : some c ∈ page) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    boxEdge w page c s - slotsBefore w page c ∈
      if w c = 0 then Ico (-5 / 8 : ℝ) (-3 / 8) else Icc (-3 / 8 : ℝ) (w c - 5 / 8) := by
  obtain ⟨h₀, h₁⟩ := hs
  rw [boxEdge, add_sub_cancel_left]
  rcases h : w c with _ | r
  · have hl : ((leftBoxes page c).length : ℝ) + 1 ≤ page.length := by
      exact_mod_cast length_leftBoxes_lt hc
    have hl₀ : (0 : ℝ) ≤ (leftBoxes page c).length := Nat.cast_nonneg _
    rw [if_pos rfl]
    have h4 : (0 : ℝ) < 4 * page.length := by linarith
    have ha : 0 ≤ ((leftBoxes page c).length + s / 2) / (4 * page.length) := by positivity
    have hb : ((leftBoxes page c).length + s / 2) / (4 * page.length) < 1 / 4 := by
      rw [div_lt_iff₀ h4]
      linarith
    constructor <;> simp only <;> linarith
  · rw [if_neg (Nat.succ_ne_zero r)]
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    push_cast
    constructor <;> nlinarith

/-- **The edge of a box meets no slots but its own.** -/
theorem exists_slot_of_boxEdge (hc : some c ∈ page) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i : ℕ}
    (h : boxEdge w page c s = i) : ∃ j < w c, i = slotsBefore w page c + j := by
  have hm := boxEdge_mem (w := w) hc hs
  rw [h] at hm
  split_ifs at hm with h₀
  · obtain ⟨h₁, h₂⟩ := hm
    have h₁ : (slotsBefore w page c : ℝ) < (i + 1 : ℕ) := by push_cast; linarith
    have h₂ : (i : ℝ) < slotsBefore w page c := by linarith
    norm_cast at h₁ h₂
    omega
  · obtain ⟨h₁, h₂⟩ := hm
    have h₁ : (slotsBefore w page c : ℝ) < (i + 1 : ℕ) := by push_cast; linarith
    have h₂ : (i : ℝ) < (slotsBefore w page c + w c : ℕ) := by push_cast; linarith
    norm_cast at h₁ h₂
    exact ⟨i - slotsBefore w page c, by omega, by omega⟩

variable {n : ℕ} {w : Bool → κ → ℕ}

/-- A drawn box stands straight near its edges. -/
theorem drawnBox_near (top : Bool) (s z : ℝ) {u : ℝ} (hu : |u - level top| ≤ 1 / 3) :
    drawnBox page c n w (s, u, z) =
      spacePoint n (boxEdge (w top) page c s - (z / 8 : ℝ) * Complex.I)
        (Real.pi / 4 * (1 - 2 * u)) := by
  have h := abs_le.1 hu
  rw [drawnBox]
  cases top
  · rw [level] at h
    rw [Real.smoothTransition.zero_of_nonpos (by simp at h ⊢; linarith),
      AffineMap.lineMap_apply_zero]
  · rw [level] at h
    rw [Real.smoothTransition.one_of_one_le (by simp at h ⊢; linarith),
      AffineMap.lineMap_apply_one]

/-- **The points of a drawn box over its slots**, near an edge. -/
theorem drawnBox_slot {top : Bool} {j : ℕ} (hj : j < w top c) {u : ℝ}
    (hu : |u - level top| ≤ 1 / 3) : drawnBox page c n w (portPlace (w top c) j (1 / 2), u, 0) =
      spacePoint n (slotsBefore (w top) page c + j : ℕ) (Real.pi / 4 * (1 - 2 * u)) := by
  rw [drawnBox_near top _ _ hu, boxEdge_slot hj]
  simp

end Supplements.GraphHQFT

end
