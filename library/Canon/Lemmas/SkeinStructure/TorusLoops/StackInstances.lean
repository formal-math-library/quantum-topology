/-
The stacks of a still or turning strand with a braid round an axis.
-/
import Canon.Lemmas.SkeinStructure.TorusLoops.AxisGroup
import Canon.Lemmas.SkeinStructure.TorusLoops.InsertFacts

/-!
# Stacks with one strand

The braids round an axis met in the inductions along the backward and forward turns and in the
doubled relation, as products in the skein of the thickened torus of a still or turning strand
and a shorter braid.

## Main results

* `SkeinStructure.TorusLoops.still_backward`, `SkeinStructure.TorusLoops.turn_backward`.
* `SkeinStructure.TorusLoops.still_forward`, `SkeinStructure.TorusLoops.turn_doubled`.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.BraidGroup Garside

/-- An ascending product of generators of the strands, as a braid with the axis. -/
theorem coe_ascProd_strands (n k d : ℕ) (h : k + d ≤ n) :
    ((ascProd (fun l => strands n (σNat (n + 1) (l + d))) k : axisGroup n) : BraidGroup (n + 2)) =
      ascProd (fun l => σNat (n + 2) (l + d + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ascProd_succ, ascProd_succ, Subgroup.coe_mul, ih (by omega),
      coe_strands_σNat (show k + d < n by omega)]

/-- A descending product of generators of the strands, as a braid with the axis. -/
theorem coe_descProd_strands (n k : ℕ) (h : k ≤ n) :
    ((descProd (fun l => strands n (σNat (n + 1) l)) k : axisGroup n) : BraidGroup (n + 2)) =
      descProd (fun l => σNat (n + 2) (l + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descProd_succ, descProd_succ, Subgroup.coe_mul, ih (by omega),
      coe_strands_σNat (show k < n by omega)]

/-- A generator among the first strands. -/
theorem shiftHom_zero_σNat {N M l : ℕ} (h : 0 + N ≤ M) (hl : l < N - 1) :
    shiftHom 0 h (σNat N l) = σNat M l := by
  rw [σNat_of_lt hl, shiftHom_σ, σNat_of_lt (show l < M - 1 by omega)]
  exact congrArg σ (Fin.ext (Nat.zero_add l))

/-- An ascending product among the first strands. -/
theorem shiftHom_zero_ascProd {N M d k : ℕ} (h : 0 + N ≤ M) (hk : k + d < N) :
    shiftHom 0 h (ascProd (fun l => σNat N (l + d)) k) = ascProd (fun l => σNat M (l + d)) k := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    rw [ascProd_succ, ascProd_succ, map_mul, ih (by omega),
      shiftHom_zero_σNat h (show k + d < N - 1 by omega)]

/-- The turn among the first strands. -/
theorem shiftHom_zero_coe_turn {n : ℕ} (h : 0 + (n + 2) ≤ n + 3) :
    shiftHom 0 h (turn n : BraidGroup (n + 2)) = (turn (n + 1) : BraidGroup (n + 3)) := by
  simp [turn]

/-- Inserting a strand next to the axis respects ascending products. -/
theorem isInserted_ascProd (n k : ℕ) (hk : k ≤ n) :
    IsInserted (ascProd (fun l => σNat (n + 2) (l + 1)) k)
      (ascProd (fun l => σNat (n + 3) (l + 2)) k) := by
  induction k with
  | zero => exact IsInserted.one
  | succ k ih =>
    rw [ascProd_succ, ascProd_succ]
    exact (ih (by omega)).mul (isInserted_σNat_succ (show k < n by omega))

/-- The turn with a strand inserted. -/
theorem isInserted_coe_turn (n : ℕ) :
    IsInserted (turn n : BraidGroup (n + 2))
      (σNat (n + 3) 1 * turn (n + 1) * σNat (n + 3) 1) := by
  rw [σNat_of_lt (show 1 < n + 3 - 1 by omega)]
  exact isInserted_turn

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A still strand outside or inside the backward turn. -/
theorem still_backward (n : ℕ) :
    value a z δ (n + 1) ((ascProd (fun l => strands (n + 1) (σNat (n + 2) l)) n)⁻¹ *
        (turn (n + 1))⁻¹) =
      value a z δ 0 1 *
        value a z δ n ((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹) ∧
    value a z δ (n + 1) ((ascProd (fun l => strands (n + 1) (σNat (n + 2) (l + 1))) n)⁻¹ *
        (strands (n + 1) (σNat (n + 2) 0) * turn (n + 1) *
          strands (n + 1) (σNat (n + 2) 0))⁻¹) =
      value a z δ n ((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹) *
        value a z δ 0 1 := by
  have hg := mem_axisGroup.1
    ((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹).2
  set g : BraidGroup (n + 2) :=
    (((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹ : axisGroup n) :
      BraidGroup (n + 2)) with hgdef
  have hg' : g = (ascProd (fun l => σNat (n + 2) (l + 1)) n)⁻¹ *
      (turn n : BraidGroup (n + 2))⁻¹ := by
    simp only [g, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← coe_ascProd_strands n n 0 (by omega)]
    rfl
  constructor
  · refine Eq.trans (congrArg (closure a z δ (0 : Fin (n + 3))) ?_)
      (closure_shiftHom_zero a z δ hg (by omega))
    rw [hg', map_mul, map_inv, map_inv, shiftHom_zero_coe_turn,
      shiftHom_zero_ascProd _ (show n + 1 < n + 2 by omega)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← coe_ascProd_strands (n + 1) n 0 (by omega)]
    rfl
  · have hasc := isInserted_ascProd n n le_rfl
    refine Eq.trans (congrArg (closure a z δ (0 : Fin (n + 3))) ?_)
      ((hasc.inv.mul (isInserted_coe_turn n).inv).closure_eq a z δ |>.trans
        (by rw [← hg']; rfl))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv,
      coe_strands_σNat (show 0 < n + 1 by omega)]
    rw [coe_ascProd_strands (n + 1) n 1 (by omega)]

/-- A turning strand outside or inside the backward turn. -/
theorem turn_backward (n : ℕ) :
    value a z δ (n + 1) (descProd (fun l => strands (n + 1) (σNat (n + 2) l)) (n + 1) *
        turn (n + 1) * ascProd (fun l => strands (n + 1) (σNat (n + 2) l)) (n + 1) *
        ((ascProd (fun l => strands (n + 1) (σNat (n + 2) l)) n)⁻¹ * (turn (n + 1))⁻¹)) =
      value a z δ 0 (turn 0) *
        value a z δ n ((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹) ∧
    value a z δ (n + 1) (turn (n + 1) *
        ((ascProd (fun l => strands (n + 1) (σNat (n + 2) (l + 1))) n)⁻¹ *
          (strands (n + 1) (σNat (n + 2) 0) * turn (n + 1) *
            strands (n + 1) (σNat (n + 2) 0))⁻¹)) =
      value a z δ n ((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹) *
        value a z δ 0 (turn 0) := by
  have hg := mem_axisGroup.1
    ((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹).2
  set g : BraidGroup (n + 2) :=
    (((ascProd (fun l => strands n (σNat (n + 1) l)) n)⁻¹ * (turn n)⁻¹ : axisGroup n) :
      BraidGroup (n + 2)) with hgdef
  have hg' : g = (ascProd (fun l => σNat (n + 2) (l + 1)) n)⁻¹ *
      (turn n : BraidGroup (n + 2))⁻¹ := by
    simp only [g, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← coe_ascProd_strands n n 0 (by omega)]
    rfl
  refine ⟨?_, ?_⟩
  · show closure a z δ 0 _ = closure a z δ 0 _ * closure a z δ 0 g
    refine Eq.trans (congrArg (closure a z δ (0 : Fin (n + 3))) ?_)
      (closure_desc_turn_asc_shiftHom a z δ hg (by omega))
    rw [hg', map_mul, map_inv, map_inv, shiftHom_zero_coe_turn,
      shiftHom_zero_ascProd _ (show n + 1 < n + 2 by omega)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_descProd_strands (n + 1) (n + 1) le_rfl]
    rw [← coe_ascProd_strands (n + 1) n 0 (by omega),
      ← coe_ascProd_strands (n + 1) (n + 1) 0 (by omega)]
    rfl
  · have hasc := isInserted_ascProd n n le_rfl
    rw [value_mul_comm]
    show closure a z δ 0 _ = closure a z δ 0 g * closure a z δ 0 _
    refine Eq.trans (congrArg (closure a z δ (0 : Fin (n + 3))) ?_)
      ((hasc.inv.mul (isInserted_coe_turn n).inv).closure_mul_turn a z δ |>.trans
        (by rw [← hg']; rfl))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv,
      coe_strands_σNat (show 0 < n + 1 by omega)]
    rw [coe_ascProd_strands (n + 1) n 1 (by omega)]
    simp only [zero_add, mul_assoc]
    rfl

/-- A still strand inside or outside the forward turn. -/
theorem still_forward (n : ℕ) :
    value a z δ (n + 1) (strands (n + 1) (σNat (n + 2) 0) * turn (n + 1) *
        strands (n + 1) (σNat (n + 2) 0) *
        ascProd (fun l => strands (n + 1) (σNat (n + 2) (l + 1))) n) =
      value a z δ n (turn n * ascProd (fun l => strands n (σNat (n + 1) l)) n) * value a z δ 0 1 ∧
    value a z δ (n + 1) (turn (n + 1) * ascProd (fun l => strands (n + 1) (σNat (n + 2) l)) n) =
      value a z δ 0 1 *
        value a z δ n (turn n * ascProd (fun l => strands n (σNat (n + 1) l)) n) := by
  have hg := mem_axisGroup.1 (turn n * ascProd (fun l => strands n (σNat (n + 1) l)) n).2
  set g : BraidGroup (n + 2) :=
    ((turn n * ascProd (fun l => strands n (σNat (n + 1) l)) n : axisGroup n) :
      BraidGroup (n + 2)) with hgdef
  have hg' : g = (turn n : BraidGroup (n + 2)) * ascProd (fun l => σNat (n + 2) (l + 1)) n := by
    simp only [g, Subgroup.coe_mul]
    rw [← coe_ascProd_strands n n 0 (by omega)]
    rfl
  constructor
  · have hasc := isInserted_ascProd n n le_rfl
    refine Eq.trans (congrArg (closure a z δ (0 : Fin (n + 3))) ?_)
      (((isInserted_coe_turn n).mul hasc).closure_eq a z δ |>.trans (by rw [← hg']; rfl))
    simp only [Subgroup.coe_mul, coe_strands_σNat (show 0 < n + 1 by omega)]
    rw [coe_ascProd_strands (n + 1) n 1 (by omega)]
  · refine Eq.trans (congrArg (closure a z δ (0 : Fin (n + 3))) ?_)
      (closure_shiftHom_zero a z δ hg (by omega))
    rw [hg', map_mul, shiftHom_zero_coe_turn,
      shiftHom_zero_ascProd _ (show n + 1 < n + 2 by omega)]
    simp only [Subgroup.coe_mul]
    rw [← coe_ascProd_strands (n + 1) n 0 (by omega)]
    rfl

/-- A turning strand outside or inside the doubled strand. -/
theorem turn_doubled :
    value a z δ 2 (strands 2 (σNat 3 1) * strands 2 (σNat 3 0) * turn 2 * strands 2 (σNat 3 0) *
        strands 2 (σNat 3 1) * strands 2 (σNat 3 0)) =
      value a z δ 0 (turn 0) * value a z δ 1 (strands 1 (σNat 2 0)) ∧
    value a z δ 2 (turn 2 * strands 2 (σNat 3 1)) =
      value a z δ 1 (strands 1 (σNat 2 0)) * value a z δ 0 (turn 0) := by
  have hg := mem_axisGroup.1 (strands 1 (σNat 2 0)).2
  have hS : ∀ i, i < 2 → (strands 2 (σNat 3 i) : BraidGroup 4) = σNat 4 (i + 1) :=
    fun i hi => coe_strands_σNat hi
  refine ⟨?_, ?_⟩
  · show closure a z δ 0 _ = closure a z δ 0 _ * closure a z δ 0 _
    refine Eq.trans (congrArg (closure a z δ (0 : Fin 4)) ?_)
      (closure_desc_turn_asc_shiftHom a z δ hg (by omega))
    simp only [Subgroup.coe_mul, hS 0 (by omega), hS 1 (by omega), descProd_succ,
      descProd_zero, ascProd_succ, ascProd_zero, coe_strands_σNat (show 0 < 1 by omega)]
    rw [shiftHom_zero_σNat _ (by omega)]
    simp only [mul_one, one_mul, mul_assoc]
    rfl
  · rw [value_mul_comm]
    show closure a z δ 0 _ = closure a z δ 0 _ * closure a z δ 0 _
    refine Eq.trans (congrArg (closure a z δ (0 : Fin 4)) ?_)
      ((isInserted_σNat_succ (n := 1) one_pos).closure_mul_turn a z δ |>.trans
        (by rw [coe_strands_σNat (show 0 < 1 by omega)]; rfl))
    simp only [Subgroup.coe_mul, hS 1 (by omega)]
    rfl

end SkeinStructure.TorusLoops

end
