/-
The signed Gauss code of an oriented diagram code is planar.
-/
import Canon.Lemmas.Reidemeister.GaussCodePD
import Canon.Lemmas.Reidemeister.GaussOfPD
import Canon.Lemmas.Diagram.Iso

/-!
# Planarity of the Gauss code of a diagram code

The arcs of the signed Gauss code of an oriented diagram code are the arcs of the code after a
rotation of the labels at each crossing, which changes neither the faces nor the pieces.

## Main result

* `Reidemeister.planar_gaussOfPD`.
-/

namespace Reidemeister

open Diagram

variable (P : PD) (o : P.Orientation)

/-- The rotation of the labels of the darts, as a bijection. -/
def shiftEquiv : P.Dart ≃ P.Crossing × ZMod 4 where
  toFun := shiftDart P o
  invFun d := (d.1, d.2 - slotShift P o d.1)
  left_inv d := by simp [shiftDart]
  right_inv d := by simp [shiftDart]

/-- The signed Gauss code of an oriented diagram code is planar. -/
theorem planar_gaussOfPD : (gaussOfPD P o).Planar := by
  refine ⟨?_⟩
  have hface : P.numFaces = faceCount (gaussOfPD P o).edge (gaussOfPD P o).edge_edge := by
    unfold PD.numFaces faceCount
    refine numCycles_eq_of_conj (shiftEquiv P o) _ _ fun d => ?_
    change quarterTurn _ ((gaussOfPD P o).edge (shiftDart P o d)) =
      shiftDart P o (P.rot (P.edge d))
    rw [edge_shiftDart]
    exact Prod.ext rfl (add_right_comm _ _ _)
  have hreach : ∀ (c : P.Crossing) (k : ℕ), reach (gaussOfPD P o).edge c k = P.ball c k := by
    intro c k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : ∀ c' : P.Crossing,
          (Finset.univ.image fun i => ((gaussOfPD P o).edge (c', i)).1) =
            Finset.univ.image fun i => (P.edge (c', i)).1 := by
        intro c'
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨i - slotShift P o c', ?_⟩
          have h := edge_shiftDart P o (c', i - slotShift P o c')
          simp only [shiftDart, sub_add_cancel] at h
          rw [h]
        · rintro ⟨i, rfl⟩
          refine ⟨i + slotShift P o c', ?_⟩
          have h := edge_shiftDart P o (c', i)
          simp only [shiftDart] at h
          rw [h]
      simp only [reach, PD.ball, ih, hstep]
  rw [← hface, P.numFaces_eq]
  congr 2
  unfold PD.numPieces pieceCount
  exact congrArg Finset.card (Finset.image_congr fun c _ => (hreach c _).symm)

end Reidemeister
