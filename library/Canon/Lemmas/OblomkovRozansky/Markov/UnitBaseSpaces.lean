/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FramedPresentations
import Canon.Lemmas.OblomkovRozansky.FreeFlagHilbert
import Canon.Lemmas.OblomkovRozansky.Markov.BlockObj

/-!
# The locus of the unit over the locus of the last strands

The locus of the unit of rank `n + 1` lies over the locus of the last strands, where the equations
of the unit of rank `n` at the block are those of rank `n + 1` of the other rows, so present it.
On it the diagonal of `g₁⁻¹ g₂` gives an invertible semi-invariant function.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.unitStrands`: the framed configurations over the locus of the unit.
* `OblomkovRozansky.Markov.diagonalRatio`: the semi-invariant function.

## Main results

* `OblomkovRozansky.Markov.isRelativePresentation_blockRows`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

theorem notMem_range_succ_iff {a : Root (n + 1) 2} :
    a ∉ Set.range (Root.succ : Root n 2 → Root (n + 1) 2) ↔ a.row = 0 := by
  refine ⟨fun h => by_contra fun h' => h (Root.exists_succ_eq h'), ?_⟩
  rintro h ⟨b, rfl⟩
  exact Fin.succ_ne_zero _ h

theorem transition_eq_inv_backTransition (z : (configurationSpace (n + 1) 2).Point) :
    transition z = ((backTransition z)⁻¹).val := by
  simp [transition, backTransition]

theorem secondX_eq_conj (z : (configurationSpace (n + 1) 2).Point) :
    secondX z = (backTransition z).val * framedX z * ((backTransition z)⁻¹).val := by
  simp [secondX, backTransition, framedX, Matrix.mul_assoc, _root_.mul_inv_rev]

theorem framedX_eq_conj (z : (configurationSpace (n + 1) 2).Point) :
    framedX z = ((backTransition z)⁻¹).val * secondX z * (backTransition z).val := by
  rw [secondX_eq_conj, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
    Units.inv_mul_cancel_left]

/-- The locus of the last strands is cut out by the equations of the unit of the first row. -/
theorem mem_lastStrandsLocus_iff {z : (configurationSpace (n + 1) 2).Point} :
    z ∈ lastStrandsLocus n ↔
      ∀ a ∉ Set.range (Root.succ : Root n 2 → Root (n + 1) 2), unitRow a z = 0 := by
  simp only [notMem_range_succ_iff]
  constructor
  · rintro ⟨hw, hX⟩ ⟨k, r, c, h⟩ (rfl : r = 0)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
    · simp only [unitRow, if_true, framedX_eq_conj]
      simpa using firstColumn_conj (g := (backTransition z)⁻¹) (inv_succ_zero hw) hX i
    · simp only [unitRow, one_ne_zero, if_false, transition_eq_inv_backTransition]
      exact inv_succ_zero hw i
  · intro h
    have hu : FirstColumn ((backTransition z)⁻¹).val := fun i => by
      have := h ⟨1, 0, i.succ, Fin.succ_pos i⟩ rfl
      simpa [unitRow, transition_eq_inv_backTransition] using this
    have hX : FirstColumn (framedX z) := fun i => by
      have := h ⟨0, 0, i.succ, Fin.succ_pos i⟩ rfl
      simpa [unitRow] using this
    have hw : FirstColumn (backTransition z).val := fun i => by
      simpa using inv_succ_zero hu i
    exact ⟨hw, secondX_eq_conj z ▸ firstColumn_conj hw hX⟩

variable (n) in
theorem framedLocus_unitLocus_le :
    framedLocus (unitLocus (n + 1)) ≤ strandsLocus n :=
  fun _ hz => mem_lastStrandsLocus_iff.2 fun a _ => hz a

/-- The equations of the unit of rank `n` at the block are those of the other rows. -/
theorem unitRow_blockPoint (a : Root n 2) (z : (lastStrandsSpace n).Point) :
    unitRow a (blockPoint z) = unitRow a.succ z.1 := by
  obtain ⟨k, r, c, h⟩ := a
  rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
  · simp only [unitRow, Root.succ, if_true, framedX_eq_conj z.1]
    show (((blockUnit (backTransition z.1) z.2.1)⁻¹).val *
      (secondX z.1).submatrix Fin.succ Fin.succ *
      (blockUnit (backTransition z.1) z.2.1).val) c r = _
    have e : (((backTransition z.1)⁻¹).val * secondX z.1 *
        (backTransition z.1).val).submatrix Fin.succ Fin.succ =
      ((blockUnit (backTransition z.1) z.2.1)⁻¹).val *
        (secondX z.1).submatrix Fin.succ Fin.succ *
        (blockUnit (backTransition z.1) z.2.1).val := by
      rw [submatrix_succ_mul
        (FirstColumn.mul (inv_succ_zero z.2.1) z.2.2),
        submatrix_succ_mul (inv_succ_zero z.2.1)]
      rfl
    rw [← e]
    rfl
  · simp only [unitRow, Root.succ, one_ne_zero, if_false, transition_eq_inv_backTransition z.1]
    show ((blockUnit (backTransition z.1) z.2.1)⁻¹ * 1 : GL (Fin n) ℂ).val c r = _
    rw [mul_one]
    rfl

variable (n) in
/-- The framed configurations over the locus of the unit. -/
abbrev unitStrands :
    BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (framedSpace (n + 1) 2).restrictSpace (framedLocus (unitLocus (n + 1)))

/-- A point over the locus of the unit as one over the locus of the last strands. -/
def unitToStrands (z : (unitStrands n).Point) : (framedStrands n).Point :=
  ⟨z.1, framedLocus_unitLocus_le n z.2⟩

theorem unitToStrands_smul (h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (z : (unitStrands n).Point) : unitToStrands (h • z) = h • unitToStrands z :=
  rfl

theorem comp_unitToStrands_mem {a : (framedStrands n).Point → ℂ}
    (ha : a ∈ (framedStrands n).ring) :
    (fun z => a (unitToStrands z)) ∈ (unitStrands n).ring := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨b, hb, rfl⟩

theorem exists_comp_unitToStrands {a : (unitStrands n).Point → ℂ} (ha : a ∈ (unitStrands n).ring) :
    ∃ b ∈ (framedStrands n).ring, ∀ z, b (unitToStrands z) = a z := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨fun z => b z.1, ⟨b, hb, rfl⟩, fun z => rfl⟩

/-- An equation of the unit of rank `n` on the framed configurations over the locus. -/
def blockRow (a : Root n 2) : (framedStrands n).leftInvariants :=
  restrictInvariant (S := framedSpace (n + 1) 2) (strandsLocus n)
    (framedInvariant ⟨unitRow a.succ, unitRow_mem a.succ⟩)

theorem blockRow_apply (a : Root n 2) (z : (framedStrands n).Point) :
    (blockRow a : (framedStrands n).Point → ℂ) z = unitRow a ((framedBlock n).toFun z) :=
  (unitRow_blockPoint a ((strandsForget n).toFun z)).symm

variable (n) in
/-- **The equations of the unit of rank `n` present the locus of the unit.** -/
theorem isRelativePresentation_blockRows :
    IsRelativePresentation (framedStrands n) ⊤
      (((framedSpace (n + 1) 2).inclusion (strandsLocus n)).preimageLocus
        (framedLocus (unitLocus (n + 1)))) blockRow :=
  IsRelativePresentation.restrict (S := framedSpace (n + 1) 2) (framedSection 0)
    (Z₁ := strandsLocus n)
    (isRelativePresentation_framed 0
      (isRelativePresentation_unitRows (r := Root.succ) Root.succ_injective
        (Z₁ := lastStrandsLocus n) fun _ => mem_lastStrandsLocus_iff))

/-! ### The diagonal of `g₁⁻¹ g₂` -/

theorem blockTriangular_transition {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ unitLocus (n + 1)) :
    (transition z).BlockTriangular id ∧ (backTransition z).val.BlockTriangular id := by
  have hu : (transition z).BlockTriangular id :=
    fun k l h => (forall_unitRow_eq_zero_iff.1 hz).2 k l h
  refine ⟨hu, ?_⟩
  let b : borelSubgroup (n + 1) := ⟨(backTransition z)⁻¹,
    show ((backTransition z)⁻¹).val.BlockTriangular id by rwa [← transition_eq_inv_backTransition]⟩
  have h := (b⁻¹).2
  rw [Subgroup.coe_inv, inv_inv] at h
  exact h

/-- The diagonal entries of `g₁⁻¹ g₂` and `g₂⁻¹ g₁` are inverse. -/
theorem backTransition_apply_self_mul {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ unitLocus (n + 1)) (i : Fin (n + 1)) :
    (backTransition z).val i i * transition z i i = 1 := by
  rw [← mul_apply_self_of_blockTriangular (blockTriangular_transition hz).2
    (blockTriangular_transition hz).1, transition_eq_inv_backTransition, Units.mul_inv, one_apply_eq]

theorem transition_smul_diag {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ unitLocus (n + 1)) (s : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) (i : Fin (n + 1)) :
    transition (s • z) i i = ((copyEntry (GL (Fin (n + 1)) ℂ) 0 i s *
      (copyEntry (GL (Fin (n + 1)) ℂ) 1 i s)⁻¹ : ℂˣ) : ℂ) * transition z i i := by
  have hu := (blockTriangular_transition hz).1
  have h0 : (s.2.1 0 : GL (Fin (n + 1)) ℂ).val.BlockTriangular id := (s.2.1 0).2
  have h1 : ((s.2.1 1 : GL (Fin (n + 1)) ℂ)⁻¹).val.BlockTriangular id := by
    rw [← Subgroup.coe_inv]
    exact ((s.2.1 1)⁻¹).2
  rw [transition_smul, mul_apply_self_of_blockTriangular (h0.mul hu) h1,
    mul_apply_self_of_blockTriangular h0 hu, ← Subgroup.coe_inv, ← coe_borelEntry i,
    ← coe_borelEntry i, map_inv, Units.val_mul]
  simp only [copyEntry, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd]
  ring

theorem backTransition_apply_self {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ unitLocus (n + 1)) (i : Fin (n + 1)) :
    (backTransition z).val i i = (transition z i i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (backTransition_apply_self_mul hz i)

theorem backTransition_smul_diag {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ unitLocus (n + 1)) (s : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) (i : Fin (n + 1)) :
    (backTransition (s • z)).val i i = ((copyEntry (GL (Fin (n + 1)) ℂ) 1 i s *
      (copyEntry (GL (Fin (n + 1)) ℂ) 0 i s)⁻¹ : ℂˣ) : ℂ) * (backTransition z).val i i := by
  rw [backTransition_apply_self ((unitLocus (n + 1)).smul_mem s hz), backTransition_apply_self hz,
    transition_smul_diag hz]
  simp [mul_comm]

/-- The product by which `g₁⁻¹ g₂` differs on the first and the other strands. -/
def diagonalRatio (z : (unitStrands n).Point) : ℂ :=
  (∏ j : Fin n, transition z.1.config j.succ j.succ * (backTransition z.1.config).val 0 0)

/-- Its inverse. -/
def diagonalRatioInv (z : (unitStrands n).Point) : ℂ :=
  (∏ j : Fin n, (backTransition z.1.config).val j.succ j.succ * transition z.1.config 0 0)

theorem diagonalRatio_mul_inv (z : (unitStrands n).Point) :
    diagonalRatio z * diagonalRatioInv z = 1 := by
  rw [diagonalRatio, diagonalRatioInv, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  have h₁ := backTransition_apply_self_mul z.2 j.succ
  have h₀ := backTransition_apply_self_mul z.2 0
  linear_combination transition z.1.config 0 0 * (backTransition z.1.config).val 0 0 * h₁ + h₀

variable (n) in
/-- The character of the semi-invariant function. -/
def ratioShift : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 →* ℂˣ :=
  ∏ j : Fin n, (copyEntry (GL (Fin (n + 1)) ℂ) 0 j.succ / copyEntry (GL (Fin (n + 1)) ℂ) 1 j.succ) /
    (copyEntry (GL (Fin (n + 1)) ℂ) 0 0 / copyEntry (GL (Fin (n + 1)) ℂ) 1 0)

theorem diagonalRatio_smul (s : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (z : (unitStrands n).Point) :
    diagonalRatio (s • z) = (ratioShift n s : ℂ) * diagonalRatio z := by
  have h : ∀ i, transition (s • z.1.config) i i = _ := transition_smul_diag z.2 s
  have h' : (backTransition (s • z.1.config)).val 0 0 = _ := backTransition_smul_diag z.2 s 0
  show ∏ j : Fin n, transition (s • z.1.config) j.succ j.succ *
      (backTransition (s • z.1.config)).val 0 0 = _
  rw [diagonalRatio, ratioShift, MonoidHom.finsetProd_apply, Units.coe_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h, h']
  simp only [MonoidHom.div_apply, Units.val_mul, Units.val_div_eq_div_val,
    Units.val_inv_eq_inv_val]
  field_simp

end OblomkovRozansky.Markov
