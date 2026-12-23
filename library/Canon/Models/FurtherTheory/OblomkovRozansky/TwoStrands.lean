/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FunctionTwist
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.RowCone
import Canon.OblomkovRozansky.KoszulMatrices

/-!
# The strictly equivariant factorizations of two strands

On two strands the matrices of the unit and of the positive crossing have two rows.  Their
corrections can be taken to be one derivation: the radical of the first copy of the Borel subgroup
changes the generator `θ₁` of the row of `X̃` by a multiple of the other one, `θ₂`.

## Main definitions

* `FurtherTheory.TwoStrands.change`: this correction.
* `FurtherTheory.TwoStrands.IsPrintedUnit`: the unit with this structure.
* `FurtherTheory.TwoStrands.IsPrintedCrossing`: the positive crossing with this structure.
* `FurtherTheory.TwoStrands.IsPrintedBlob`: the blob with this structure.
* `FurtherTheory.TwoStrands.IsCone`: the cones of odd operators.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory.TwoStrands

/-- The root of `X̃` on two strands. -/
abbrev matrixRoot : Root 2 2 := ⟨0, 0, 1, by decide⟩

/-- The root of `u` on two strands. -/
abbrev ownRoot : Root 2 2 := ⟨1, 0, 1, by decide⟩

theorem eq_matrixRoot_or_ownRoot (k : Root 2 2) : k = matrixRoot ∨ k = ownRoot := by
  revert k
  decide

/-- A column of a matrix with two rows. -/
def column (f g : (configurationSpace 2 2).Point → ℂ) (k : Root 2 2) :
    (configurationSpace 2 2).Point → ℂ :=
  if k = matrixRoot then f else g

@[simp] theorem column_matrixRoot (f g : (configurationSpace 2 2).Point → ℂ) :
    column f g matrixRoot = f :=
  if_pos rfl

@[simp] theorem column_ownRoot (f g : (configurationSpace 2 2).Point → ℂ) :
    column f g ownRoot = g :=
  if_neg (by decide)

/-- The second entry of the row of `X̃`, in coordinates. -/
def yEntry (z : (configurationSpace 2 2).Point) : ℂ :=
  z.Y 0 0 1 - z.Y 1 0 1 * transition z 0 0 ^ 2 / (transition z).det

/-- The function `x̃₀ = u₁₁ (x̃₁₁ - x̃₂₂) + u₂₁ x̃₁₂`. -/
def tildeX (z : (configurationSpace 2 2).Point) : ℂ :=
  transition z 0 0 * (framedX z 0 0 - framedX z 1 1) + transition z 1 0 * framedX z 0 1

section Coordinates

variable (z : (configurationSpace 2 2).Point)

theorem det_ne_zero : (transition z).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit ((z.g 0)⁻¹ * z.g 1))).ne_zero

theorem inverseTransition_eq : inverseTransition z = (transition z)⁻¹ :=
  (Matrix.inv_eq_left_inv (inverseTransition_mul z)).symm

theorem framedColumn_two : framedColumn 0 1 z = yEntry z := by
  have hY : z.Y 1 0 0 = 0 ∧ z.Y 1 1 0 = 0 ∧ z.Y 1 1 1 = 0 :=
    ⟨z.Y_strict 1 0 0 le_rfl, z.Y_strict 1 1 0 (by decide), z.Y_strict 1 1 1 le_rfl⟩
  rw [framedColumn, inverseTransition_eq, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv', yEntry]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hY]
  ring

theorem crossingColumn_two : crossingColumn (n := 2) ⟨0, by decide⟩ z =
    transition z 1 0 * z.Y 1 0 1 / (transition z).det := by
  have hd := det_ne_zero z
  rw [crossingColumn, inverseTransition_eq, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv']
  simp [leftStrand, rightStrand]
  linear_combination -(transition z 1 0 * z.Y 1 0 1 * (transition z).det⁻¹ ^ 2) *
      Matrix.det_fin_two (transition z) +
    transition z 1 0 * z.Y 1 0 1 * (transition z).det⁻¹ * inv_mul_cancel₀ hd

/-- The potential in the equations of the crossing. -/
theorem potential_eq_two : potential 2 z = framedX z 1 0 * yEntry z +
    tildeX z * transition z 1 0 * (z.Y 1 0 1 / (transition z).det) := by
  have hY : z.Y 1 0 0 = 0 ∧ z.Y 1 1 0 = 0 ∧ z.Y 1 1 1 = 0 :=
    ⟨z.Y_strict 1 0 0 le_rfl, z.Y_strict 1 1 0 (by decide), z.Y_strict 1 1 1 le_rfl⟩
  rw [potential_eq, upperPart_apply, inverseTransition_eq, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv', tildeX, ← framedColumn_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hY]
  ring

variable (t : ℂ)

/-- The upper entries of the `Y` do not change along the radicals. -/
theorem Y_rootSubgroup (r : Root 2 2) (c : Fin 2) :
    ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z).Y c 0 1 = z.Y c 0 1 := by
  refine (congrFun (congrFun (smul_Y _ z c) 0) 1).trans ?_
  rw [rootSubgroup_inv]
  by_cases hc : c = r.copy
  · subst hc
    have hr : r.row = 0 ∧ r.col = 1 := by
      rcases eq_matrixRoot_or_ownRoot r with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have h0 := z.Y_strict r.copy 0 0 le_rfl
    have h1 := z.Y_strict r.copy 1 0 (by decide)
    have h2 := z.Y_strict r.copy 1 1 le_rfl
    rw [show (rootSubgroup (G := GL (Fin 2) ℂ) r (-t)).2.1 r.copy =
      borelTransvection r.row r.col r.row_lt_col (-t) from Function.update_self _ _ _,
      inv_borelTransvection, coe_borelTransvection, transvection_eq]
    simp [rootSubgroup, rootMatrix, Matrix.mul_apply, Fin.sum_univ_two, hr, h0, h1, h2]
  · simp [rootSubgroup, hc]

theorem transition_matrixRoot :
    transition ((rootSubgroup (G := GL (Fin 2) ℂ) matrixRoot t)⁻¹ • z) =
      !![transition z 0 0 - t * transition z 1 0, transition z 0 1 - t * transition z 1 1;
        transition z 1 0, transition z 1 1] := by
  rw [transition_rootSubgroup]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [transitionDeriv, rootMatrix_mul_apply, sub_eq_add_neg]

theorem transition_ownRoot :
    transition ((rootSubgroup (G := GL (Fin 2) ℂ) ownRoot t)⁻¹ • z) =
      !![transition z 0 0, transition z 0 1 + t * transition z 0 0;
        transition z 1 0, transition z 1 1 + t * transition z 1 0] := by
  rw [transition_rootSubgroup]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [transitionDeriv, mul_rootMatrix_apply]

theorem framedX_matrixRoot :
    framedX ((rootSubgroup (G := GL (Fin 2) ℂ) matrixRoot t)⁻¹ • z) =
      !![framedX z 0 0 - t * framedX z 1 0,
          framedX z 0 1 + t * (framedX z 0 0 - framedX z 1 1) - t ^ 2 * framedX z 1 0;
        framedX z 1 0, framedX z 1 1 + t * framedX z 1 0] := by
  rw [framedX_rootSubgroup]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [framedDeriv, mul_rootMatrix_apply, rootMatrix_mul_apply, sub_eq_add_neg, mul_add]

theorem framedX_ownRoot :
    framedX ((rootSubgroup (G := GL (Fin 2) ℂ) ownRoot t)⁻¹ • z) = framedX z := by
  rw [framedX_rootSubgroup]
  simp [framedDeriv]

theorem det_rootSubgroup (r : Root 2 2) :
    (transition ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z)).det = (transition z).det := by
  rw [Matrix.det_fin_two (transition z)]
  rcases eq_matrixRoot_or_ownRoot r with rfl | rfl
  · rw [transition_matrixRoot, Matrix.det_fin_two_of]
    ring
  · rw [transition_ownRoot, Matrix.det_fin_two_of]
    ring

end Coordinates

/-- The derivatives along both radicals of a function given by its translates. -/
theorem lie_two {f f₁ f₂ : (configurationSpace 2 2).Point → ℂ}
    (h : ∀ (t : ℂ) z, f ((rootSubgroup (G := GL (Fin 2) ℂ) matrixRoot t)⁻¹ • z) =
      f z + t * f₁ z + t ^ 2 * f₂ z)
    (h' : ∀ (t : ℂ) z, f ((rootSubgroup (G := GL (Fin 2) ℂ) ownRoot t)⁻¹ • z) = f z)
    (r : Root 2 2) : (configurationSpace 2 2).lie
      (1 : Representation ℂ (EquivGroup (GL (Fin 2) ℂ) 2 2) ℂ) r f =
        if r = matrixRoot then f₁ else 0 := by
  rcases eq_matrixRoot_or_ownRoot r with rfl | rfl
  · rw [if_pos rfl]
    exact lie_eq_of_quadratic h
  · rw [if_neg (by decide)]
    exact lie_eq_of_quadratic (f₂ := 0) fun t z => by simp [h']

/-- The derivatives of the second entry of the row of `X̃`. -/
theorem lie_framedColumn_two (r : Root 2 2) : (configurationSpace 2 2).lie
    (1 : Representation ℂ (EquivGroup (GL (Fin 2) ℂ) 2 2) ℂ) r (framedColumn 0 1) =
      if r = matrixRoot then
        fun z => 2 * z.Y 1 0 1 * transition z 0 0 * transition z 1 0 / (transition z).det
      else 0 := by
  refine lie_two (f₂ := fun z => -(z.Y 1 0 1 * transition z 1 0 ^ 2 / (transition z).det))
    (fun t z => ?_) (fun t z => ?_) r
  · rw [framedColumn_two, framedColumn_two, yEntry, yEntry, det_rootSubgroup, Y_rootSubgroup,
      Y_rootSubgroup, transition_matrixRoot]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]
    ring
  · rw [framedColumn_two, framedColumn_two, yEntry, yEntry, det_rootSubgroup, Y_rootSubgroup,
      Y_rootSubgroup, transition_ownRoot]
    rfl

theorem crossingRow_two : crossingRow (n := 2) ⟨0, by decide⟩ ownRoot = tildeX :=
  funext fun _ => if_pos rfl

/-- The columns of the unit on two strands. -/
theorem unit_columns (β : Root 2 2 → (configurationSpace 2 2).Point → ℂ) :
    (fun k : Root 2 2 => if k.copy = 0 then fun z => framedX z k.col k.row else β k) =
        column (fun z => framedX z 1 0) (β ownRoot) ∧
      (fun k : Root 2 2 => if k.copy = 0 then framedColumn k.row k.col
        else fun z => transition z k.col k.row) = column yEntry fun z => transition z 1 0 := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
  · rfl
  · rfl
  · exact funext framedColumn_two
  · rfl

/-- The columns of the crossing on two strands. -/
theorem crossing_columns (β : Root 2 2 → (configurationSpace 2 2).Point → ℂ) :
    (fun k : Root 2 2 => if k = crossingRoot ⟨0, by decide⟩ then crossingRow ⟨0, by decide⟩ k
        else if k.copy = 0 then fun z => framedX z k.col k.row else β k) =
        column (fun z => framedX z 1 0) tildeX ∧
      (fun k : Root 2 2 => if k = crossingRoot ⟨0, by decide⟩ then crossingColumn ⟨0, by decide⟩
        else if k.copy = 0 then framedColumn k.row k.col else fun z => transition z k.col k.row) =
        column yEntry fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
  · rfl
  · exact crossingRow_two
  · exact funext framedColumn_two
  · exact funext crossingColumn_two

section Weights

/-- The entry `u₂₁` does not change along the radicals. -/
theorem transition_one_zero_rootSubgroup (r : Root 2 2) (t : ℂ)
    (z : (configurationSpace 2 2).Point) :
    transition ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z) 1 0 = transition z 1 0 := by
  rcases eq_matrixRoot_or_ownRoot r with rfl | rfl
  · simp [transition_matrixRoot]
  · simp [transition_ownRoot]

theorem crossingRowCharacter_two (s : StrongGroup (GL (Fin 2) ℂ) 2 2) :
    crossingRowCharacter (n := 2) ⟨0, by decide⟩ ownRoot s =
      s.2.2.2 * s.2.2.1 ^ 2 * s.2.1 1 0 * (s.2.1 0 0)⁻¹ := by
  rw [crossingRowCharacter, if_pos (by decide)]
  simp [leftStrand]

/-- The function `y₂ / det u`. -/
def scaledY (z : (configurationSpace 2 2).Point) : ℂ :=
  z.Y 1 0 1 / (transition z).det

theorem det_inv_mem : (fun z : (configurationSpace 2 2).Point => (transition z).det⁻¹) ∈
    (configurationSpace 2 2).leftInvariants := by
  have h : (fun z : (configurationSpace 2 2).Point => (transition z).det⁻¹) = fun z =>
      inverseTransition z 0 0 * inverseTransition z 1 1 -
        inverseTransition z 0 1 * inverseTransition z 1 0 := funext fun z => by
    rw [← Matrix.det_fin_two, inverseTransition_eq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [h]
  exact sub_mem (mul_mem (inverseTransition_mem _ _) (inverseTransition_mem _ _))
    (mul_mem (inverseTransition_mem _ _) (inverseTransition_mem _ _))

theorem scaledY_mem : scaledY ∈ (configurationSpace 2 2).leftInvariants := by
  rw [show scaledY = fun z : (configurationSpace 2 2).Point => z.Y 1 0 1 * (transition z).det⁻¹ from
    funext fun z => div_eq_mul_inv _ _]
  exact mul_mem (Y_mem 1 0 1) det_inv_mem

theorem det_strongIncl (s : StrongGroup (GL (Fin 2) ℂ) 2 2) (z : (configurationSpace 2 2).Point) :
    (transition (strongIncl _ 2 2 s • z)).det =
      s.2.1 0 0 * s.2.1 0 1 / (s.2.1 1 0 * s.2.1 1 1) * (transition z).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [transition_strongIncl, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

theorem hasWeight_scaledY : (configurationSpace 2 2).HasWeight
    (crossingRowCharacter (n := 2) ⟨0, by decide⟩ ownRoot * unitRowCharacter ownRoot) scaledY := by
  intro s z
  rw [scaledY, scaledY, Y_strongIncl, MonoidHom.mul_apply, crossingRowCharacter_two,
    det_strongIncl]
  simp [unitRowCharacter]
  field_simp

theorem hasWeight_transition : (configurationSpace 2 2).HasWeight
    (muCharacter _ 2 2 * (unitRowCharacter ownRoot)⁻¹) fun z => transition z 1 0 :=
  hasWeight_unitRow ownRoot

theorem scaledY_rootSubgroup (r : Root 2 2) (t : ℂ) (z : (configurationSpace 2 2).Point) :
    scaledY ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z) = scaledY z := by
  rw [scaledY, scaledY, Y_rootSubgroup, det_rootSubgroup]

end Weights

section Rows

/-- The functions `f` and `g` and the weight `χ` of `θ₂` fit the row `[f x̃₀ | g | θ₂]`: the
radicals fix both functions, and `f x̃₀ g` is the second part of the potential. -/
structure IsRow (f g : (configurationSpace 2 2).Point → ℂ)
    (χ : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ) : Prop where
  character_mem : χ ∈ regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2
  left_mem : f ∈ (configurationSpace 2 2).leftInvariants
  right_mem : g ∈ (configurationSpace 2 2).leftInvariants
  left_weight : (configurationSpace 2 2).HasWeight
    (crossingRowCharacter (n := 2) ⟨0, by decide⟩ ownRoot * χ⁻¹) f
  right_weight : (configurationSpace 2 2).HasWeight (muCharacter _ 2 2 * χ) g
  left_fixed : ∀ (r : Root 2 2) t z, f ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z) = f z
  right_fixed : ∀ (r : Root 2 2) t z, g ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z) = g z
  mul_eq : ∀ z, f z * g z = transition z 1 0 * scaledY z

/-- The characters by which the group acts on `θ₁` and `θ₂`. -/
def rowCharacter (χ : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ) (k : Root 2 2) :
    EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ :=
  (if k = matrixRoot then unitRowCharacter matrixRoot else χ)⁻¹.comp (strongProj _ 2 2)

variable {f g : (configurationSpace 2 2).Point → ℂ} {χ : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}

/-- In the matrix with the rows `[x̃₂₁ | (Y₁ - u Y₂ u⁻¹)₁₂ | θ₁]` and `[f x̃₀ | g | θ₂]` the radical
of the first copy changes `θ₁` by `2 f u₁₁ θ₂`. -/
theorem IsRow.isInvariantMatrix (h : IsRow f g χ) : IsInvariantMatrix (potential 2)
    (column (fun z => framedX z 1 0) fun z => f z * tildeX z) (column yEntry g) (rowCharacter χ)
    (fun z => 2 * f z * transition z 0 0) matrixRoot ownRoot matrixRoot := by
  have two : ∀ {p : Root 2 2 → Prop}, p matrixRoot → p ownRoot → ∀ k, p k := fun h h' k =>
    (eq_matrixRoot_or_ownRoot k).elim (fun e => e ▸ h) fun e => e ▸ h'
  have hcs : ∀ s, rowCharacter χ matrixRoot (strongIncl _ 2 2 s) =
        (unitRowCharacter matrixRoot s)⁻¹ ∧
      rowCharacter χ ownRoot (strongIncl _ 2 2 s) = (χ s)⁻¹ := fun s => by
    constructor <;> simp [rowCharacter, strongProj_strongIncl, show ownRoot ≠ matrixRoot by decide]
  have hreg : ∀ {φ}, φ ∈ (configurationSpace 2 2).leftInvariants →
      φ ∈ (configurationSpace 2 2).ring := fun h => (BorelSpace.mem_leftInvariants.1 h).1
  have hy : yEntry = framedColumn 0 1 := funext fun z => (framedColumn_two z).symm
  have ho := crossingRow_two ▸ crossingRow_mem (n := 2) ⟨0, by decide⟩ ownRoot
  have wo := crossingRow_two ▸ hasWeight_crossingRow (n := 2) ⟨0, by decide⟩ ownRoot
  have lo := lie_two (f := fun z => f z * tildeX z)
    (f₁ := fun z => -(2 * f z * transition z 0 0 * framedX z 1 0))
    (f₂ := fun z => f z * (transition z 1 0 * framedX z 1 0))
    (fun t z => by
      rw [h.left_fixed, tildeX, tildeX, transition_matrixRoot, framedX_matrixRoot]; simp; ring)
    fun t z => by rw [h.left_fixed, tildeX, tildeX, transition_ownRoot, framedX_ownRoot]; simp
  refine ⟨by decide, Subtype.isEmpty_of_false (by decide), fun k => ?_, two ?_ ?_, two ?_ ?_,
    hreg (mul_mem (Subalgebra.smul_mem _ h.left_mem 2) (transition_mem 0 0)), two ?_ ?_, two ?_ ?_,
    ?_, fun t => two ?_ ?_, fun t => two ?_ ?_, fun t ht => ?_, fun z => ?_⟩
  · have hk : (if k = matrixRoot then unitRowCharacter matrixRoot else χ) ∈
        regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 := by
      split_ifs
      · exact unitRowCharacter_mem _
      · exact h.character_mem
    exact (inv_mem hk).2.1
  · rw [column_matrixRoot]
    exact hreg (framedX_mem 1 0)
  · rw [column_ownRoot]
    exact hreg (mul_mem h.left_mem ho)
  · rw [column_matrixRoot, hy]
    exact hreg (framedColumn_mem 0 1)
  · rw [column_ownRoot]
    exact hreg h.right_mem
  · intro s z
    rw [column_matrixRoot, (hcs s).1]
    refine (hasWeight_unitRow matrixRoot s z).trans ?_
    rfl
  · intro s z
    rw [column_ownRoot, (hcs s).2, h.left_weight s z, wo s z]
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, muCharacter_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp
  · intro s z
    rw [column_matrixRoot, (hcs s).1, hy, show framedColumn 0 1 (strongIncl _ 2 2 s • z) = _ from
      hasWeight_framedColumn matrixRoot rfl s z]
    simp only [MonoidHom.mul_apply, muCharacter_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · intro s z
    rw [column_ownRoot, (hcs s).2, h.right_weight s z]
    simp only [MonoidHom.mul_apply, muCharacter_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · intro s z
    rw [(hcs s).1, (hcs s).2]
    simp only [h.left_weight s z, transition_strongIncl]
    rw [MonoidHom.mul_apply, crossingRowCharacter_two]
    simp [unitRowCharacter, monomialWeight, rootWeight]
    field_simp
  · rw [column_matrixRoot, if_neg fun h => absurd h.2 (by decide)]
    refine (lie_two (f₁ := 0) (f₂ := 0) (fun t z => ?_) (fun t z => ?_) t).trans (ite_self _)
    · simp [framedX_matrixRoot]
    · rw [framedX_ownRoot]
  · rw [column_ownRoot, column_matrixRoot, lo]
    simp only [and_true]
    rfl
  · rw [column_matrixRoot, column_ownRoot, hy, lie_framedColumn_two]
    simp only [and_true]
    refine if_congr Iff.rfl (funext fun z => ?_) rfl
    have h := h.mul_eq z
    rw [scaledY] at h
    simp only [Pi.mul_apply]
    linear_combination (-2 * transition z 0 0) * h
  · rw [column_ownRoot, if_neg fun h => absurd h.2 (by decide)]
    refine (lie_two (f₁ := 0) (f₂ := 0) (fun t z => ?_) (fun t z => ?_) t).trans (ite_self _) <;>
      simp [h.right_fixed]
  · rw [(eq_matrixRoot_or_ownRoot t).resolve_left ht]
    exact lie_eq_of_quadratic (f₂ := 0) fun t z => by simp [h.left_fixed, transition_ownRoot]
  · rw [show (Finset.univ : Finset (Root 2 2)) = {matrixRoot, ownRoot} by decide,
      Finset.sum_pair (by decide), column_matrixRoot, column_matrixRoot, column_ownRoot,
      column_ownRoot, potential_eq_two, ← scaledY]
    linear_combination tildeX z * h.mul_eq z

/-- The factorization of this matrix, with no other correction. -/
abbrev IsRow.factorization (h : IsRow f g χ) :
    MixedFactorization (configurationSpace 2 2) (potential 2) :=
  changedKoszul h.isInvariantMatrix

end Rows

section Change

variable {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
  {ρ : EquivGroup (GL (Fin 2) ℂ) 2 2 → (Root 2 2 → ℂ) →ₗ[ℂ] (Root 2 2 → ℂ)}
  {X : MixedFactorization (configurationSpace 2 2) (potential 2)}

/-- The correction that takes `θ₁` to `κ θ₂`, as a derivation, along the radical of the first copy
of the Borel subgroup. -/
def change (κ : (configurationSpace 2 2).Point → ℂ) : (configurationSpace 2 2).Field
    (ExteriorAlgebra ℂ (Root 2 2 → ℂ)) (ExteriorAlgebra ℂ (Root 2 2 → ℂ)) :=
  Forms.single {matrixRoot} fun z => κ z • generatorChange matrixRoot ownRoot

theorem isNormalised_of_change {κ : (configurationSpace 2 2).Point → ℂ}
    {P : KoszulPresentation a b ρ X} (h : P.HasCorrections (change κ)) (R : Finset (Root 2 2)) :
    P.IsNormalised R :=
  KoszulPresentation.isNormalised_of_change h (by decide) R

variable {f g β κ : (configurationSpace 2 2).Point → ℂ}
  {χ : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
  {w : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}

theorem IsRow.exists_presentation (h : IsRow f g χ) (hβ : ∀ z, β z = f z * tildeX z)
    (hκ : ∀ z, κ z = 2 * f z * transition z 0 0)
    (hw : ∀ k s, w k s = if k = matrixRoot then unitRowCharacter matrixRoot s else χ s) :
    ∃ P : KoszulPresentation (column (fun z => framedX z 1 0) β) (column yEntry g)
      (weightAction w) h.factorization, P.HasCorrections (change κ) := by
  obtain rfl := funext hβ
  obtain rfl := funext hκ
  have hρ : (fun h => LinearMap.mulLeft ℂ fun k => (rowCharacter χ k h : ℂ)) = weightAction w := by
    refine funext fun h => congrArg (LinearMap.mulLeft ℂ) (funext fun k => ?_)
    rw [hw, rowCharacter]
    split_ifs <;> rfl
  rw [← hρ]
  exact exists_presentation_changedKoszul h.isInvariantMatrix

/-- The unit as printed on p.77: the rows `[x̃₂₁ | y₁ - y₂ u₁₁² / Δ]` and `[y₂ x̃₀ / Δ | u₂₁]`, with
the derivation `δ θ₁ = -2 y₂ u₁₁ / Δ θ₂` and no other correction.  The derivative of functions here
is the source's `-δ`: it takes `u₁₁` to `-u₂₁` (`transition_matrixRoot`).  So the correction has the
opposite sign, `2 y₂ u₁₁ / Δ`. -/
def IsPrintedUnit (X : MixedFactorization (configurationSpace 2 2) (potential 2)) : Prop :=
  ∃ P : KoszulPresentation
    (column (fun z => framedX z 1 0) fun z => z.Y 1 0 1 * tildeX z / (transition z).det)
    (column yEntry fun z => transition z 1 0) (weightAction unitWeight) X,
    P.HasCorrections (change fun z => 2 * z.Y 1 0 1 * transition z 0 0 / (transition z).det)

/-- The positive crossing as printed on p.78, before its shift: the rows
`[x̃₂₁ | y₁ - y₂ u₁₁² / Δ]` and `[x̃₀ | u₂₁ y₂ / Δ]`, with `δ θ₁ = -2 u₁₁ θ₂`.  The derivative here
is `-δ`, and the correction is `2 u₁₁`. -/
def IsPrintedCrossing (X : MixedFactorization (configurationSpace 2 2) (potential 2)) :
    Prop :=
  ∃ P : KoszulPresentation (column (fun z => framedX z 1 0) tildeX)
    (column yEntry fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det)
    (weightAction (crossingWeight (n := 2) ⟨0, by decide⟩)) X,
    P.HasCorrections (change fun z => 2 * transition z 0 0)

/-- The weights of the generators of the blob: those of `y₁` and `y₂` up to the degree `(2, 1)`. -/
def blobWeight (k : Root 2 2) (s : StrongGroup (GL (Fin 2) ℂ) 2 2) : ℂˣ :=
  if k = ownRoot then s.2.2.1 ^ 2 * s.2.2.2 * s.2.1 1 0 ^ 2 * (s.2.1 0 0 * s.2.1 0 1)⁻¹
  else unitWeight k s

/-- The blob as printed on p.77: the rows `[x̃₂₁ | y₁ - y₂ u₁₁² / Δ]` and `[u₂₁ x̃₀ | y₂ / Δ]`, with
`δ θ₁ = -2 u₂₁ u₁₁ θ₂'`.  The derivative here is `-δ`, and the correction is `2 u₂₁ u₁₁`. -/
def IsPrintedBlob (X : MixedFactorization (configurationSpace 2 2) (potential 2)) : Prop :=
  ∃ P : KoszulPresentation
    (column (fun z => framedX z 1 0) fun z => transition z 1 0 * tildeX z)
    (column yEntry fun z => z.Y 1 0 1 / (transition z).det) (weightAction blobWeight) X,
    P.HasCorrections (change fun z => 2 * transition z 1 0 * transition z 0 0)

theorem isRow_unit : IsRow scaledY (fun z => transition z 1 0) (unitRowCharacter ownRoot)⁻¹ where
  character_mem := inv_mem (unitRowCharacter_mem _)
  left_mem := scaledY_mem
  right_mem := transition_mem 1 0
  left_weight := (inv_inv (unitRowCharacter ownRoot)).symm ▸ hasWeight_scaledY
  right_weight := hasWeight_transition
  left_fixed := scaledY_rootSubgroup
  right_fixed := transition_one_zero_rootSubgroup
  mul_eq _ := mul_comm _ _

theorem crossingColumn_eq_mul (z : (configurationSpace 2 2).Point) :
    transition z 1 0 * z.Y 1 0 1 / (transition z).det = transition z 1 0 * scaledY z :=
  mul_div_assoc _ _ _

theorem isRow_crossing : IsRow 1 (fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det)
    (crossingRowCharacter (n := 2) ⟨0, by decide⟩ ownRoot) where
  character_mem := crossingRowCharacter_mem _ _
  left_mem := one_mem _
  right_mem := by
    simp only [crossingColumn_eq_mul]
    exact mul_mem (transition_mem 1 0) scaledY_mem
  left_weight s z := by simp
  right_weight s z := by
    simp only [crossingColumn_eq_mul]
    refine (hasWeight_transition.mul hasWeight_scaledY s z).trans ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      Pi.mul_apply]
    field_simp
  left_fixed _ _ _ := rfl
  right_fixed r t z := by
    rw [crossingColumn_eq_mul, crossingColumn_eq_mul, transition_one_zero_rootSubgroup,
      scaledY_rootSubgroup]
  mul_eq z := (one_mul _).trans (crossingColumn_eq_mul z)

/-- The weight of the generator `θ₂'` of the blob. -/
def blobCharacter : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ :=
  crossingRowCharacter (n := 2) ⟨0, by decide⟩ ownRoot * unitRowCharacter ownRoot *
    (muCharacter _ 2 2)⁻¹

theorem blobCharacter_apply (s : StrongGroup (GL (Fin 2) ℂ) 2 2) : blobCharacter s =
    s.2.2.1 ^ 2 * s.2.2.2 * s.2.1 1 0 ^ 2 * (s.2.1 0 0 * s.2.1 0 1)⁻¹ := by
  rw [blobCharacter, MonoidHom.mul_apply, MonoidHom.mul_apply, crossingRowCharacter_two]
  ext
  simp [unitRowCharacter]
  field_simp

theorem isRow_blob : IsRow (fun z => transition z 1 0) scaledY blobCharacter where
  character_mem := mul_mem (mul_mem (crossingRowCharacter_mem _ _) (unitRowCharacter_mem _))
    (inv_mem muCharacter_mem)
  left_mem := transition_mem 1 0
  right_mem := scaledY_mem
  left_weight s z := (hasWeight_transition s z).trans (by
    simp only [blobCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp)
  right_weight s z := (hasWeight_scaledY s z).trans (by
    simp only [blobCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp)
  left_fixed := transition_one_zero_rootSubgroup
  right_fixed := scaledY_rootSubgroup
  mul_eq _ := rfl

theorem hasUnitMatrix_and_isPrintedUnit :
    HasUnitMatrix isRow_unit.factorization ∧ IsPrintedUnit isRow_unit.factorization := by
  obtain ⟨P, hP⟩ := isRow_unit.exists_presentation (w := unitWeight)
    (β := fun z => z.Y 1 0 1 * tildeX z / (transition z).det)
    (κ := fun z => 2 * z.Y 1 0 1 * transition z 0 0 / (transition z).det)
    (fun z => by rw [scaledY]; ring) (fun z => by rw [scaledY]; ring) fun k s => by
      rw [unitWeight_eq]
      rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
      · rw [if_pos rfl, if_pos (by decide), ← coe_unitRowCharacter]
      · rw [if_neg (by decide), if_neg (by decide), ← coe_unitRowCharacter]
        rfl
  refine ⟨⟨fun _ z => z.Y 1 0 1 * tildeX z / (transition z).det, ?_⟩, P, hP⟩
  rw [(unit_columns _).1, (unit_columns fun _ _ => 0).2]
  exact ⟨P, isNormalised_of_change hP _⟩

theorem hasCrossingMatrix_and_isPrintedCrossing :
    HasCrossingMatrix (n := 2) ⟨0, by decide⟩ isRow_crossing.factorization ∧
      IsPrintedCrossing isRow_crossing.factorization := by
  obtain ⟨P, hP⟩ := isRow_crossing.exists_presentation
    (w := crossingWeight (n := 2) ⟨0, by decide⟩) (β := tildeX) (κ := fun z => 2 * transition z 0 0)
    (fun z => (one_mul _).symm) (fun z => by simp) fun k s => by
      rw [crossingWeight_eq]
      rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
      · rw [if_pos rfl, if_pos (by decide), ← coe_crossingRowCharacter, crossingRowCharacter,
          if_neg (by decide)]
      · rw [if_pos (by decide), if_neg (by decide), ← coe_crossingRowCharacter]
  refine ⟨⟨fun _ _ => 0, ?_⟩, P, hP⟩
  rw [(crossing_columns _).1, (crossing_columns fun _ _ => 0).2]
  exact ⟨P, isNormalised_of_change hP _⟩

theorem isPrintedBlob_factorization : IsPrintedBlob isRow_blob.factorization :=
  isRow_blob.exists_presentation (fun z => rfl) (fun z => rfl) fun k s => by
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
    · rw [blobWeight, if_neg (by decide), if_pos rfl, unitWeight_eq, if_pos (by decide),
        ← coe_unitRowCharacter]
    · rw [blobWeight, if_pos rfl, if_neg (by decide), blobCharacter_apply]

end Change

section Cone

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- `Z` is the cone of an operator from `X`, with the action multiplied by the character `ω`, to
`Y`, with the action multiplied by `ω'`: their sum, with the operator, nowhere zero, added to the
differentials. -/
def IsCone (ω ω' : StrongGroup G n ℓ → ℂˣ) (X Y Z : MixedFactorization S F) : Prop :=
  ∃ (f : S.Field X.carrier Y.carrier) (e : (X.carrier × Y.carrier) ≃ₗ[ℂ] Z.carrier),
    (∀ z, f ∅ z ≠ 0) ∧
    (∀ h v w, Z.rep h (e (v, w)) =
      e ((ω (strongProj G n ℓ h) : ℂ) • X.rep h v, (ω' (strongProj G n ℓ h) : ℂ) • Y.rep h w)) ∧
    (∀ v w, Z.sign (e (v, w)) = e (X.sign v, Y.sign w)) ∧
    ∀ T z v w, Z.diff T z (e (v, w)) = e (X.diff T z v, f T z v + Y.diff T z w)

theorem IsCone.twist {ω ω' θ : StrongGroup G n ℓ → ℂˣ} {X Y Z : MixedFactorization S F}
    (h : IsCone ω ω' X Y Z) {ψ : EquivGroup G n ℓ →* ℂˣ}
    (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (e : ∀ h, ψ h = θ (strongProj G n ℓ h)) :
    IsCone (θ * ω) (θ * ω') X Y ((characterTwist ψ hψ).obj Z) := by
  obtain ⟨f, i, hf, hr, hs, hd⟩ := h
  refine ⟨f, i, hf, fun h v w => ?_, hs, hd⟩
  show (ψ h : ℂ) • Z.rep h (i (v, w)) = _
  rw [hr, e, ← map_smul, Prod.smul_mk, smul_smul, smul_smul]
  rfl

end Cone

theorem column_eq_update (f g : (configurationSpace 2 2).Point → ℂ) :
    column f g = Function.update (fun _ => f) ownRoot g := funext fun k => by
  rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
  · simp [show matrixRoot ≠ ownRoot by decide]
  · simp

section RowCone

variable {f g k : (configurationSpace 2 2).Point → ℂ}
  {χ χ' χ'' ω : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}

theorem IsRow.isInvariantMatrix_update (h : IsRow f g χ) : IsInvariantMatrix (potential 2)
    (Function.update (fun _ z => framedX z 1 0) ownRoot (f * tildeX))
    (Function.update (fun _ => yEntry) ownRoot g) (rowCharacter χ)
    (f * fun z => 2 * transition z 0 0) matrixRoot ownRoot matrixRoot := by
  have e := h.isInvariantMatrix
  rw [column_eq_update, column_eq_update] at e
  rwa [show (fun z => 2 * f z * transition z 0 0) = f * fun z => 2 * transition z 0 0 from
    funext fun z => by show _ = f z * (2 * transition z 0 0); ring] at e

theorem IsRow.factorization_eq (h : IsRow f g χ) :
    h.factorization = changedKoszul h.isInvariantMatrix_update :=
  changedKoszul_congr _ _ (column_eq_update _ _) (column_eq_update _ _) (funext fun z => by
    show _ = f z * (2 * transition z 0 0)
    ring)

/-- The matrix with the row `[x̃₀ | f g]` is the cone of an operator from that with the row
`[f x̃₀ | g]` to that with the row `[g x̃₀ | f]`. -/
theorem IsRow.exists_isCone (h : IsRow f g χ) (h' : IsRow g f χ') (h'' : IsRow 1 k χ'')
    (hk : ∀ z, k z = f z * g z)
    (hω : ω ∈ regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2)
    (e : ∀ s, χ s * s.2.2.2 * ω s = 1) (e' : ∀ s, χ'' s = χ s * χ' s * s.2.2.2) :
    ∃ Z, IsCone 1 ω h.factorization h'.factorization Z ∧
      Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Z ≅
        (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
          h''.factorization) := by
  have hr : ∀ {χ : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ} s,
      rowCharacter χ ownRoot (strongIncl _ 2 2 s) = (χ s)⁻¹ := fun s => by
    simp [rowCharacter, strongProj_strongIncl, show ownRoot ≠ matrixRoot by decide]
  have hm : ∀ {χ χ' : StrongGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}, ∀ k ≠ ownRoot,
      rowCharacter χ k = rowCharacter χ' k := fun k hk => by
    rw [(eq_matrixRoot_or_ownRoot k).resolve_right hk, rowCharacter, rowCharacter, if_pos rfl,
      if_pos rfl]
  have hC := h''.isInvariantMatrix_update
  rw [one_mul, one_mul, show k = f * g from funext hk] at hC
  have hfix : ∀ {φ : (configurationSpace 2 2).Point → ℂ},
      (∀ (r : Root 2 2) t z, φ ((rootSubgroup (G := GL (Fin 2) ℂ) r t)⁻¹ • z) = φ z) →
        ∀ (r : Root 2 2) t z, φ (rootSubgroup (G := GL (Fin 2) ℂ) r t • z) = φ z :=
    fun h r t z => by simpa [rootSubgroup_inv] using h r (-t) z
  have ho : ∀ s, ω s = (χ s * s.2.2.2)⁻¹ := fun s => eq_inv_of_mul_eq_one_right (e s)
  obtain ⟨h1, h2, ⟨i⟩⟩ := exists_cone_iso (ψ := ω.comp (strongProj _ 2 2))
    h.isInvariantMatrix_update h'.isInvariantMatrix_update hC hm hm (hfix h.left_fixed)
    (hfix h.right_fixed) hω.2.1
    (fun s => by
      rw [hr, hr, MonoidHom.comp_apply, strongProj_strongIncl, e', ho]
      simp only [mul_inv, mul_assoc, mul_comm])
    fun s => by
      rw [hr, MonoidHom.comp_apply, strongProj_strongIncl, ho, mul_inv, mul_comm (χ s)⁻¹,
        mul_inv_cancel_left]
  rw [h.factorization_eq, h'.factorization_eq, show h''.factorization = changedKoszul hC from
    changedKoszul_congr _ _
      ((column_eq_update _ _).trans (congrArg (Function.update _ ownRoot) (one_mul tildeX)))
      ((column_eq_update _ _).trans (congrArg (Function.update _ ownRoot) (funext hk)))
      (funext fun z => by simp)]
  exact ⟨cone _ h1 h2, ⟨_, LinearEquiv.refl ℂ _, fun z => rowOperator_ne_zero z,
    fun g v w => Prod.ext (one_smul ℂ _).symm rfl, fun v w => rfl, fun T z v w => rfl⟩, ⟨i⟩⟩

end RowCone

/-- The inverse determinant of `u` makes the twist by its character isomorphic. -/
theorem nonempty_iso_twist_det {χ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2)
    (h : ∀ s, χ (strongIncl _ 2 2 s) = s.2.1 1 0 * s.2.1 1 1 / (s.2.1 0 0 * s.2.1 0 1))
    (X : MixedFactorization (configurationSpace 2 2) (potential 2)) :
    Nonempty (X ≅ (characterTwist χ hχ).obj X) := by
  have hreg : ∀ {φ}, φ ∈ (configurationSpace 2 2).leftInvariants →
      φ ∈ (configurationSpace 2 2).ring := fun h => (BorelSpace.mem_leftInvariants.1 h).1
  have hdet : (fun z : (configurationSpace 2 2).Point => (transition z).det) ∈
      (configurationSpace 2 2).leftInvariants := by
    simp only [Matrix.det_fin_two]
    exact sub_mem (mul_mem (transition_mem _ _) (transition_mem _ _))
      (mul_mem (transition_mem _ _) (transition_mem _ _))
  refine nonempty_iso_twist_of_function (hreg det_inv_mem) (hreg hdet)
    (fun z => inv_mul_cancel₀ (det_ne_zero z)) hχ (fun s z => ?_) (fun r t z => ?_) X
  · rw [det_strongIncl, h]
    simp [mul_comm]
  · simpa [rootSubgroup_inv] using det_rootSubgroup z (-t) r

end FurtherTheory.TwoStrands
