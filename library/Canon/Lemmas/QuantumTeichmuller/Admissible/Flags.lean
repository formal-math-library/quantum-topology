import Canon.Lemmas.QuantumTeichmuller.Admissible.TopCoordinates
import Canon.TuraevViro.GluedTetrahedra

/-!
# Points with given smallest coordinates

A side of a tetrahedron and one of its vertices, the `k`-th one, give a triangle of the barycentric
subdivision up to the order of the two other vertices: that of the edge opposite to the vertex in
the side, of the side and of the tetrahedron.

## Main definitions

* `QuantumTeichmuller.flagPoint c k`: a point in the stars of all three.
* `QuantumTeichmuller.flagEdge c k`: the edge.
-/

noncomputable section

open Finset TuraevViro

namespace QuantumTeichmuller

variable (c : Fin 4) (k : Fin 3)

/-- The edge opposite to the `k`-th vertex of the side opposite to `c`. -/
def flagEdge : TetEdge :=
  ⟨(univ.erase k).map c.succAboveEmb, by simp⟩

/-- A point near the side opposite to `c`, and nearer to the edge opposite to its `k`-th vertex than
to the two others. -/
def flagPoint (j : Fin 4) : ℝ :=
  if j = c then 1 / 10 else if j = c.succAbove k then 1 / 5 else 7 / 20

theorem flagPoint_mem_stdSimplex : flagPoint c k ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold flagPoint
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_succAbove _ c, Fin.sum_univ_succAbove _ k]
    simp only [flagPoint, Fin.succAbove_ne, Fin.succAbove_right_inj, if_true, if_false, sum_const,
      card_univ, Fintype.card_fin]
    norm_num

theorem isOnTop_flagPoint_one : IsOnTop (flagPoint c k) (flagEdge c k).1 := by
  intro a ha
  simp only [flagEdge, mem_map, mem_erase, mem_univ, and_true, Fin.succAboveEmb_apply] at ha
  obtain ⟨l, hl, rfl⟩ := ha
  have h : flagPoint c k (c.succAbove l) = 7 / 20 := by simp [flagPoint, hl]
  rw [h]
  refine ⟨by norm_num, fun b hb => ?_⟩
  unfold flagPoint
  split_ifs with h₁ h₂
  · norm_num
  · norm_num
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h₁
    refine absurd ?_ hb
    simp only [flagEdge, mem_map, mem_erase, mem_univ, and_true, Fin.succAboveEmb_apply]
    exact ⟨m, fun e => h₂ (e ▸ rfl), rfl⟩

theorem isOnTop_flagPoint_two : IsOnTop (flagPoint c k) (univ.map c.succAboveEmb) := by
  intro a ha
  simp only [mem_map, mem_univ, true_and, Fin.succAboveEmb_apply] at ha
  obtain ⟨l, rfl⟩ := ha
  have h : 1 / 5 ≤ flagPoint c k (c.succAbove l) := by
    rw [flagPoint, if_neg (Fin.succAbove_ne c l)]
    split_ifs <;> norm_num
  refine ⟨by linarith, fun b hb => ?_⟩
  obtain rfl : b = c := by
    by_contra hne
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne
    simp at hb
  refine lt_of_lt_of_le ?_ h
  norm_num [flagPoint]

theorem isOnTop_flagPoint_three : IsOnTop (flagPoint c k) univ := fun a _ =>
  ⟨by unfold flagPoint; split_ifs <;> norm_num, fun b hb => absurd (mem_univ b) hb⟩

theorem topSet_one_flagPoint : topSet 1 (flagPoint c k) = (univ.erase k).map c.succAboveEmb :=
  (isOnTop_flagPoint_one c k).topSet_eq (flagEdge c k).2

theorem topSet_two_flagPoint : topSet 2 (flagPoint c k) = univ.map c.succAboveEmb :=
  (isOnTop_flagPoint_two c k).topSet_eq (by simp)

theorem topSet_three_flagPoint : topSet 3 (flagPoint c k) = univ :=
  (isOnTop_flagPoint_three c k).topSet_eq (by simp)

theorem hasTopSet_flagPoint : ∀ l ∈ ({1, 2, 3} : Finset ℕ), HasTopSet l (flagPoint c k) := by
  intro l hl
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨_, (flagEdge c k).2, isOnTop_flagPoint_one c k⟩
  · exact ⟨_, by simp, isOnTop_flagPoint_two c k⟩
  · exact ⟨_, by simp, isOnTop_flagPoint_three c k⟩

end QuantumTeichmuller

end
