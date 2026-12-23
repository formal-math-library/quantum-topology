/-
Loops of matrices of positive determinant with a fixed first column.
-/
import Canon.Lemmas.Matrix.DetPosRotation
import Canon.Lemmas.Matrix.DetPosBlock
import Canon.Lemmas.Matrix.DetPosColumn
import Mathlib.Topology.Homotopy.Path

/-!
# Loops of matrices of positive determinant with a fixed first column

A loop at the identity in the real `(n+1) × (n+1)` matrices of positive determinant all of whose
matrices have the first coordinate vector as first column is homotopic, relative to its ends, to
a loop of block matrices `1 ⊕ B` with `B` of positive determinant: shrink the remaining entries
of the first row to zero.

## Main definitions and results

* `Matrix.DetPos.succBlock`: the block embedding `B ↦ 1 ⊕ B` of the matrices of positive
  determinant, as a continuous map.
* `Matrix.DetPos.exists_homotopic_map_succBlock`: the homotopy.
-/

open Matrix unitInterval

namespace Matrix

namespace DetPos

variable {n : ℕ}

/-- The block embedding of the matrices of positive determinant. -/
def succBlock : C(↥(DetPos (Fin n)), ↥(DetPos (Fin (n + 1)))) where
  toFun B := ⟨Matrix.succBlock B.1, by
    change 0 < (Matrix.succBlock B.1).det
    rw [Matrix.det_succBlock]
    exact B.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Matrix.continuous_succBlock.comp continuous_subtype_val

/-- The block embedding carries the identity matrix to the identity matrix. -/
theorem succBlock_one : succBlock (1 : ↥(DetPos (Fin n))) = 1 :=
  Subtype.ext Matrix.succBlock_one

/-- A loop at the identity in the matrices with first column the first coordinate vector is
homotopic to a loop of block matrices. -/
theorem exists_homotopic_map_succBlock (ℓ : Path (1 : ↥(DetPos (Fin (n + 1)))) 1)
    (hℓ : ∀ t, firstCol (ℓ t) = firstCol 1) :
    ∃ β : Path (1 : ↥(DetPos (Fin n))) 1,
      ℓ.Homotopic ((β.map succBlock.continuous).cast succBlock_one.symm succBlock_one.symm) := by
  have hcol : ∀ t a, (ℓ t).1 a 0 = if a = 0 then 1 else 0 := by
    intro t a
    have h1 := congrArg (fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} => v.1 a) (hℓ t)
    change (ℓ t).1 a 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a 0 at h1
    rw [h1, Matrix.one_apply]
  have hℓc : Continuous fun t : I => (ℓ t).1 := continuous_subtype_val.comp ℓ.continuous
  have hℓe : ∀ a b, Continuous fun t : I => (ℓ t).1 a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hℓc)
  -- the loop of blocks
  have hβpos : ∀ t, (ℓ t).1.submatrix Fin.succ Fin.succ ∈ DetPos (Fin n) := fun t => by
    change 0 < ((ℓ t).1.submatrix Fin.succ Fin.succ).det
    rw [← Matrix.det_eq_det_submatrix_succ (hcol t)]
    exact (ℓ t).2
  have hone : ∀ t, ℓ t = 1 → (ℓ t).1.submatrix Fin.succ Fin.succ = 1 := fun t ht => by
    rw [ht]
    exact Matrix.submatrix_one Fin.succ (Fin.succ_injective n)
  let β : Path (1 : ↥(DetPos (Fin n))) 1 :=
    { toFun := fun t => ⟨(ℓ t).1.submatrix Fin.succ Fin.succ, hβpos t⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun a : Fin n =>
        continuous_pi fun b : Fin n => hℓe a.succ b.succ) _
      source' := Subtype.ext (hone 0 ℓ.source)
      target' := Subtype.ext (hone 1 ℓ.target) }
  -- the homotopy
  let Mat : I → I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun s t =>
    Matrix.of fun a b => Fin.cases (Fin.cases ((ℓ t).1 0 0) (fun b' => (1 - (s : ℝ)) *
      (ℓ t).1 0 b'.succ) b) (fun a' => (ℓ t).1 a'.succ b) a
  have hMcol : ∀ s t a, Mat s t a 0 = if a = 0 then 1 else 0 := by
    intro s t a
    rw [← hcol t a]
    refine Fin.cases ?_ (fun a' => ?_) a <;> rfl
  have hMsub : ∀ s t, (Mat s t).submatrix Fin.succ Fin.succ =
      (ℓ t).1.submatrix Fin.succ Fin.succ := fun s t => rfl
  have hMpos : ∀ s t, Mat s t ∈ DetPos (Fin (n + 1)) := fun s t => by
    change 0 < (Mat s t).det
    rw [Matrix.det_eq_det_submatrix_succ (hMcol s t), hMsub]
    exact hβpos t
  have hMcont : Continuous fun q : I × I => Mat q.1 q.2 := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have h1 : ∀ a b, Continuous fun q : I × I => (ℓ q.2).1 a b := fun a b =>
      (hℓe a b).comp continuous_snd
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact h1 0 0
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (h1 0 b'.succ)
    · exact h1 a'.succ b
  have hM0 : ∀ t, Mat 0 t = (ℓ t).1 := by
    intro t
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · rfl
      · change (1 - ((0 : I) : ℝ)) * (ℓ t).1 0 b'.succ = _
        rw [Set.Icc.coe_zero, sub_zero, one_mul]
    · rfl
  have hM1 : ∀ t, Mat 1 t = Matrix.succBlock ((ℓ t).1.submatrix Fin.succ Fin.succ) := by
    intro t
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · change (ℓ t).1 0 0 = 1
        rw [hcol, if_pos rfl]
      · change (1 - ((1 : I) : ℝ)) * (ℓ t).1 0 b'.succ = 0
        rw [Set.Icc.coe_one, sub_self, zero_mul]
    · refine Fin.cases ?_ (fun b' => ?_) b
      · change (ℓ t).1 a'.succ 0 = 0
        rw [hcol, if_neg (Fin.succ_ne_zero a')]
      · rfl
  have hMend : ∀ s t, ℓ t = 1 → Mat s t = 1 := by
    intro s t ht
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · change (ℓ t).1 0 0 = _
        rw [ht]
        rfl
      · change (1 - (s : ℝ)) * (ℓ t).1 0 b'.succ = _
        rw [ht]
        change (1 - (s : ℝ)) * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 b'.succ = _
        rw [Matrix.one_apply_ne (Fin.succ_ne_zero b').symm, mul_zero]
    · change (ℓ t).1 a'.succ b = _
      rw [ht]
      rfl
  refine ⟨β, ⟨?_⟩⟩
  exact
    { toFun := fun q => ⟨Mat q.1 q.2, hMpos q.1 q.2⟩
      continuous_toFun := hMcont.subtype_mk _
      map_zero_left := fun t => Subtype.ext (hM0 t)
      map_one_left := fun t => Subtype.ext (hM1 t)
      prop' := fun s t ht => by
        have h1 : ℓ t = 1 := by
          rcases ht with rfl | rfl
          · exact ℓ.source
          · exact ℓ.target
        exact Subtype.ext ((hMend s t h1).trans (congrArg Subtype.val h1.symm)) }

end DetPos

end Matrix
