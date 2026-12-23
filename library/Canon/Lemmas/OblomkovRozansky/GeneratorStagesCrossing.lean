/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStages
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.CrossingDual

/-!
# The stages of the unit and of the crossings

For the unit the equations kept in the first bottom are those of `X̃`, for a crossing also the one
of the crossing. Where the others vanish `u` is upper triangular, or lies in the parabolic, and
the potential pairs the kept equations with the entries above the diagonal of
`M = Y₁ - u Y₂ u⁻¹` and, for a crossing, with the dual factor `p`; their common zeros are
`M = 0`.

## Main definitions

* `OblomkovRozansky.framedDifference`: the matrix `M`.
* `OblomkovRozansky.unitDual`, `OblomkovRozansky.stageDual`: the functions paired.

## Main results

* `OblomkovRozansky.hasDualAt_unit`, `OblomkovRozansky.hasDualAt_crossing`.
* `OblomkovRozansky.mem_parabolicGraph_iff`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The matrix `u⁻¹`. -/
def transitionInv (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ :=
  (((z.g 0)⁻¹ * z.g 1)⁻¹).val

theorem transitionInv_mul_transition (z : (configurationSpace n 2).Point) :
    transitionInv z * transition z = 1 :=
  Units.inv_mul _

theorem transitionInv_mem (i j : Fin n) :
    (fun z => transitionInv z i j) ∈ (configurationSpace n 2).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · show (fun z : ConfigPoint n 2 => (((z.g 0)⁻¹ * z.g 1)⁻¹).val i j) ∈ configRing n 2
    simpa using matrixMul_mem (gInv_mem_configRing 1) (g_mem_configRing 0) i j
  · have hg : ∀ k, (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z).g k = g * z.g k :=
      fun k => (smul_g _ z k).trans (by simp)
    simp [transitionInv, hg, mul_assoc]

/-- The matrix `Y₁ - u Y₂ u⁻¹`. -/
def framedDifference (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ :=
  z.Y 0 - transition z * z.Y 1 * transitionInv z

theorem framedDifference_mem (k l : Fin n) :
    (fun z => framedDifference z k l) ∈ (configurationSpace n 2).leftInvariants :=
  sub_mem (Y_mem 0 k l) (matrixMul_mem (matrixMul_mem (fun i j => transition_mem i j)
    (fun i j => Y_mem 1 i j)) transitionInv_mem k l)

/-- The potential is the trace of `X̃ M`. -/
theorem potential_eq_trace (z : (configurationSpace n 2).Point) :
    potential n z = (framedX z * framedDifference z).trace := by
  rw [← Matrix.trace_units_conj (z.g 0), potential]
  congr 1
  simp [framedX, framedDifference, transition, transitionInv, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]

/-- Graphs are the zeros of `M`. -/
theorem adjointY_eq_iff (z : (configurationSpace n 2).Point) :
    adjointY 0 z = adjointY 1 z ↔ framedDifference z = 0 := by
  have h : ((z.g 0)⁻¹).val * (adjointY 0 z - adjointY 1 z) * (z.g 0).val = framedDifference z := by
    simp [adjointY, framedDifference, transition, transitionInv, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  rw [← h, ← sub_eq_zero, Units.mul_left_eq_zero, Units.mul_right_eq_zero]

/-- The point with the same `g`, `Y` and with `X̃` given. -/
def withFramedX (z : (configurationSpace n 2).Point) (M : Matrix (Fin n) (Fin n) ℂ) :
    (configurationSpace n 2).Point where
  X := (z.g 0).val * M * ((z.g 0)⁻¹).val
  g := z.g
  Y := z.Y
  Y_strict := z.Y_strict

@[simp] theorem framedX_withFramedX (z : (configurationSpace n 2).Point)
    (M : Matrix (Fin n) (Fin n) ℂ) : framedX (withFramedX z M) = M := by
  simp [framedX, withFramedX, Matrix.mul_assoc]

@[simp] theorem transition_withFramedX (z : (configurationSpace n 2).Point)
    (M : Matrix (Fin n) (Fin n) ℂ) : transition (withFramedX z M) = transition z :=
  rfl

theorem potential_withFramedX_single (z : (configurationSpace n 2).Point) (k l : Fin n) (c : ℂ) :
    potential n (withFramedX z (Matrix.single k l c)) = c * framedDifference z l k := by
  rw [potential_eq_trace, framedX_withFramedX]
  show (Matrix.single k l c * framedDifference z).trace = _
  rw [Matrix.trace, Finset.sum_eq_single k (fun j _ hj => ?_) fun h =>
    absurd (Finset.mem_univ k) h]
  · simp
  · simp [hj]

/-! ### The unit -/

/-- The roots of the equations of `X̃`. -/
def framedRoots (n : ℕ) : Finset (Root n 2) :=
  Finset.univ.filter fun a => a.copy = 0

theorem mem_framedRoots {a : Root n 2} : a ∈ framedRoots n ↔ a.copy = 0 := by
  simp [framedRoots]

theorem card_framedRoots : (framedRoots n).card = lowerCount n := by
  have h : (framedRoots n).card = ∑ k : Fin n, (Finset.Iio k).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun a _ => ⟨a.col, a.row⟩)
      (fun p hp => ⟨0, p.2, p.1, Finset.mem_Iio.1 (Finset.mem_sigma.1 hp).2⟩)
      (fun a _ => ?_) (fun p _ => mem_framedRoots.2 rfl) (fun a ha => ?_) (fun p _ => rfl)
    · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_Iio.2 a.row_lt_col⟩
    · exact Root.ext (mem_framedRoots.1 ha).symm rfl rfl
  simp only [h, Fin.card_Iio, lowerCount]
  rw [Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id]

/-- The function paired with an equation of `X̃`. -/
def unitDual (a : Root n 2) (z : (configurationSpace n 2).Point) : ℂ :=
  framedDifference z a.row a.col

theorem unitDual_mem (a : Root n 2) : unitDual a ∈ (configurationSpace n 2).leftInvariants :=
  framedDifference_mem a.row a.col

variable {X : MixedFactorization (configurationSpace n 2) (potential n)}

theorem IsUnitFactorization.exists_isSplitBasis (hX : IsUnitFactorization X) :
    ∃ e, IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) (X := X) e :=
  IsKoszulStabilisation.exists_isSplitBasis hX unitRowWeight_scalingPair

theorem even_unit : Even (lowerCount n + (framedRoots n).card) := by
  rw [card_framedRoots]
  exact ⟨_, rfl⟩

theorem exists_lie_unitRow_self (r a : Root n 2) :
    ∃ c : Root n 2 → (configurationSpace n 2).Point → ℂ, c a = 0 ∧
      (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) r
        (unitRow a) = ∑ b, c b * unitRow b := by
  obtain ⟨c, -, hc, he⟩ := exists_lie_unitRow r a
  exact ⟨c, hc a (lt_irrefl _), he⟩

/-- Where `u` is upper triangular the potential pairs the equations of `X̃` with `M`. -/
theorem hasDualAt_unit {z : (configurationSpace n 2).Point}
    (hz : ∀ k l : Fin n, l < k → transition z k l = 0) :
    HasDualAt (potential n) unitRow (framedRoots n) (fun a => unitDual a.1) z := fun a₀ => by
  have h₀ : a₀.1.copy = 0 := mem_framedRoots.1 a₀.2
  refine ⟨withFramedX z (Matrix.single a₀.1.col a₀.1.row 1), rfl, rfl, fun a => ?_, ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h
    · rw [unitRow, if_pos h, framedX_withFramedX, Matrix.single_apply]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · exact Root.ext (h.trans h₀.symm) e.2.symm e.1.symm
      · exact ⟨congrArg Root.col e.symm, congrArg Root.row e.symm⟩
    · rw [unitRow, if_neg (by simp [h]), transition_withFramedX, hz _ _ a.row_lt_col, if_neg]
      rintro rfl
      simp [h₀] at h
  · rw [potential_withFramedX_single, one_mul]
    rfl

/-- Where `u` is upper triangular so is `M`, strictly. -/
theorem framedDifference_apply_of_triangular {z : (configurationSpace n 2).Point}
    (hz : ∀ k l : Fin n, l < k → transition z k l = 0) {k l : Fin n} (h : l ≤ k) :
    framedDifference z k l = 0 := by
  have hu : (transition z).BlockTriangular id := fun _ _ h => hz _ _ h
  have hv : (transitionInv z).BlockTriangular id := by
    have : Invertible (transition z) :=
      invertibleOfLeftInverse _ _ (transitionInv_mul_transition z)
    have := blockTriangular_inv_of_blockTriangular hu
    rwa [Matrix.inv_eq_left_inv (transitionInv_mul_transition z)] at this
  rw [framedDifference, Matrix.sub_apply, z.Y_strict 0 k l h, zero_sub, neg_eq_zero,
    Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases lt_or_ge a k with ha | ha
  · simp [hu ha]
  rcases lt_or_ge l b with hb | hb
  · simp [hv hb]
  · simp [z.Y_strict 1 a b (hb.trans (h.trans ha))]

theorem forall_unitDual_eq_zero_iff {z : (configurationSpace n 2).Point}
    (hz : ∀ k l : Fin n, l < k → transition z k l = 0) :
    (∀ a : {a // a ∈ framedRoots n}, unitDual a.1 z = 0) ↔ adjointY 0 z = adjointY 1 z := by
  rw [adjointY_eq_iff]
  refine ⟨fun h => Matrix.ext fun k l => ?_, fun h a => by simp [unitDual, h]⟩
  rcases le_or_gt l k with hkl | hkl
  · rw [framedDifference_apply_of_triangular hz hkl, Matrix.zero_apply]
  · exact h ⟨⟨0, k, l, hkl⟩, mem_framedRoots.2 rfl⟩

/-! ### The crossings -/

variable (i : Fin (n - 1))

/-- The roots of the equations of a crossing that involve `X`. -/
def crossingRoots : Finset (Root n 2) :=
  Finset.univ.filter fun a => a.copy = 0 ∨ a = crossingRoot i

/-- The functions paired with the equations involving `X`: those of the unit and the dual factor
of the equation of the crossing. -/
def stageDual (a : Root n 2) (z : (configurationSpace n 2).Point) : ℂ :=
  if a = crossingRoot i then crossingDual i z else unitDual a z

variable {i}

theorem mem_crossingRoots {a : Root n 2} :
    a ∈ crossingRoots i ↔ a.copy = 0 ∨ a = crossingRoot i := by
  simp [crossingRoots]

theorem stageDual_crossingRoot : stageDual i (crossingRoot i) = crossingDual i :=
  funext fun _ => if_pos rfl

theorem stageDual_of_ne {a : Root n 2} (h : a ≠ crossingRoot i) :
    stageDual i a = unitDual a :=
  funext fun _ => if_neg h

theorem stageDual_mem (a : Root n 2) :
    stageDual i a ∈ (configurationSpace n 2).leftInvariants := by
  by_cases h : a = crossingRoot i
  · rw [h, stageDual_crossingRoot]
    exact crossingDual_mem i
  · rw [stageDual_of_ne h]
    exact unitDual_mem a

theorem even_crossing : Even (lowerCount n + 1 + (crossingRoots i).card) := by
  have h : crossingRoots i = insert (crossingRoot i) (framedRoots n) := by
    ext a
    simp [mem_crossingRoots, mem_framedRoots, or_comm]
  rw [h, Finset.card_insert_of_notMem (by simp [mem_framedRoots, crossingRoot]), card_framedRoots]
  exact ⟨_, rfl⟩

theorem IsNegativeCrossing.exists_isSplitBasis (hX : IsNegativeCrossing i X) :
    ∃ e, IsSplitBasis (crossingRow i) (crossingRowWeight i) (crossingBottom i) (lowerCount n + 1)
      (crossingRoots i) (X := X) e :=
  IsKoszulStabilisation.exists_isSplitBasis hX (crossingRowWeight_scalingPair i)

theorem IsPositiveCrossing.exists_isSplitBasis (hX : IsPositiveCrossing i X) :
    ∃ e, IsSplitBasis (crossingRow i) (crossingRowWeight i) (positiveBottom i) (lowerCount n + 1)
      (crossingRoots i) (X := X) e :=
  IsKoszulStabilisation.exists_isSplitBasis hX (crossingRowWeight_scalingPair i)

theorem exists_lie_crossingRow_self (r a : Root n 2) :
    ∃ c : Root n 2 → (configurationSpace n 2).Point → ℂ, c a = 0 ∧
      (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) r
        (crossingRow i a) = ∑ b, c b * crossingRow i b := by
  obtain ⟨c, -, hc, he⟩ := exists_lie_crossingRow i r a
  exact ⟨c, hc a (lt_irrefl _), he⟩

section Parabolic

variable {z : (configurationSpace n 2).Point} (hz : z ∈ parabolicLocus i)
include hz

/-- The first column of the crossing in `u` is not zero. -/
theorem exists_transition_ne_zero : transition z (leftStrand i) (leftStrand i) ≠ 0 ∨
    transition z (rightStrand i) (leftStrand i) ≠ 0 := by
  have hii := leftStrand_covBy_rightStrand i
  by_contra hc
  obtain ⟨h₁, h₂⟩ := not_or.1 hc
  rw [not_not] at h₁ h₂
  have h := congrFun (congrFun (transitionInv_mul_transition z) (leftStrand i)) (leftStrand i)
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero fun c _ => ?_] at h
  · exact zero_ne_one h
  rcases lt_trichotomy c (leftStrand i) with hc | rfl | hc
  · rw [show transitionInv z (leftStrand i) c = 0 from parabolic_inv_low hii
      (mem_parabolicLocus.1 hz) (transitionInv_mul_transition z) hc
      fun e => hii.1.ne (congrArg Prod.fst e), zero_mul]
  · rw [h₁, mul_zero]
  · by_cases hcr : c = rightStrand i
    · rw [hcr, h₂, mul_zero]
    · rw [hz c _ hc fun e => hcr (congrArg Prod.fst e), mul_zero]

/-- Below the diagonal and on it, `M` is a multiple of the dual factor. -/
theorem framedDifference_apply_of_le {k l : Fin n} (h : l ≤ k) :
    framedDifference z k l = crossingDual i z *
      (if k = leftStrand i ∧ l = leftStrand i then transition z (leftStrand i) (leftStrand i)
        else if k = rightStrand i ∧ l = rightStrand i then
          -transition z (leftStrand i) (leftStrand i)
        else if k = rightStrand i ∧ l = leftStrand i then
          transition z (rightStrand i) (leftStrand i)
        else 0) := by
  rw [framedDifference, Matrix.sub_apply, z.Y_strict 0 k l h, zero_sub,
    parabolic_conj_eq (leftStrand_covBy_rightStrand i) (mem_parabolicLocus.1 hz) (z.Y_strict 1)
      (transitionInv_mul_transition z) h, crossingDual]
  exact (neg_mul _ _).symm

/-- In the first column of the crossing, `M` is a multiple of `u`. -/
theorem framedDifference_crossing {k : Fin n} (hk : k = leftStrand i ∨ k = rightStrand i) :
    framedDifference z k (leftStrand i) = crossingDual i z * transition z k (leftStrand i) := by
  have hlr := leftStrand_lt_rightStrand i
  rcases hk with rfl | rfl
  · rw [framedDifference_apply_of_le hz le_rfl, if_pos ⟨rfl, rfl⟩]
  · rw [framedDifference_apply_of_le hz hlr.le, if_neg fun e => hlr.ne' e.1,
      if_neg fun e => hlr.ne e.2, if_pos ⟨rfl, rfl⟩]

/-- On the parabolic locus the potential pairs the equations involving `X` with these
functions. -/
theorem hasDualAt_crossing :
    HasDualAt (potential n) (crossingRow i) (crossingRoots i) (fun a => stageDual i a.1) z :=
    fun a₀ => by
  have hlr := leftStrand_lt_rightStrand i
  have hrow : ∀ M : Matrix (Fin n) (Fin n) ℂ, ∀ a, a ≠ crossingRoot i →
      crossingRow i a (withFramedX z M) = if a.copy = 0 then M a.col a.row else 0 :=
      fun M a ha => by
    rw [crossingRow_of_ne i ha, unitRow, framedX_withFramedX, transition_withFramedX]
    split_ifs with h
    · rfl
    · refine hz a.col a.row a.row_lt_col fun e => ha (Root.ext ?_ (congrArg Prod.snd e)
        (congrArg Prod.fst e))
      exact Fin.eq_one_of_ne_zero _ h
  have hroot : ∀ M : Matrix (Fin n) (Fin n) ℂ, crossingRow i (crossingRoot i) (withFramedX z M) =
      transition z (leftStrand i) (leftStrand i) *
          (M (leftStrand i) (leftStrand i) - M (rightStrand i) (rightStrand i)) +
        transition z (rightStrand i) (leftStrand i) * M (leftStrand i) (rightStrand i) :=
      fun M => by
    simp [crossingRow_crossingRoot]
  have hupper : ∀ (k l : Fin n) (c : ℂ) (a : Root n 2), k ≤ l →
      Matrix.single k l c a.col a.row = 0 := fun k l c a hkl => by
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hkl (not_le.2 a.row_lt_col)
  by_cases h₀ : a₀.1 = crossingRoot i
  · by_cases hu : transition z (leftStrand i) (leftStrand i) = 0
    · have hu' := (exists_transition_ne_zero hz).resolve_left (not_not.2 hu)
      refine ⟨withFramedX z (Matrix.single (leftStrand i) (rightStrand i)
        (transition z (rightStrand i) (leftStrand i))⁻¹), rfl, rfl, fun a => ?_, ?_⟩
      · by_cases ha : a = crossingRoot i
        · rw [ha, hroot, if_pos h₀.symm]
          simp [hlr.ne, hu, hu']
        · rw [hrow _ a ha, hupper _ _ _ a hlr.le, ite_self, if_neg fun e => ha (e.trans h₀)]
      · rw [potential_withFramedX_single, framedDifference_crossing hz (Or.inr rfl)]
        simp only [h₀, stageDual_crossingRoot]
        field_simp
    · refine ⟨withFramedX z (Matrix.single (leftStrand i) (leftStrand i)
        (transition z (leftStrand i) (leftStrand i))⁻¹), rfl, rfl, fun a => ?_, ?_⟩
      · by_cases ha : a = crossingRoot i
        · rw [ha, hroot, if_pos h₀.symm]
          simp [hlr.ne, hu]
        · rw [hrow _ a ha, hupper _ _ _ a le_rfl, ite_self, if_neg fun e => ha (e.trans h₀)]
      · rw [potential_withFramedX_single, framedDifference_crossing hz (Or.inl rfl)]
        simp only [h₀, stageDual_crossingRoot]
        field_simp
  · have hc₀ : a₀.1.copy = 0 :=
      (mem_crossingRoots.1 a₀.2).resolve_right h₀
    have hne : ∀ k l, k ≤ l → Matrix.single a₀.1.col a₀.1.row (1 : ℂ) k l = 0 := fun k l hkl => by
      rw [Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact absurd hkl (not_le.2 a₀.1.row_lt_col)
    refine ⟨withFramedX z (Matrix.single a₀.1.col a₀.1.row 1), rfl, rfl, fun a => ?_, ?_⟩
    · by_cases ha : a = crossingRoot i
      · rw [ha, hroot, if_neg fun e => h₀ e.symm, hne _ _ le_rfl, hne _ _ le_rfl, hne _ _ hlr.le]
        ring
      · rw [hrow _ a ha, Matrix.single_apply]
        by_cases hc : a.copy = 0
        · rw [if_pos hc]
          refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
          · exact Root.ext (hc.trans hc₀.symm) e.2.symm e.1.symm
          · exact ⟨congrArg Root.col e.symm, congrArg Root.row e.symm⟩
        · rw [if_neg hc, if_neg]
          rintro rfl
          exact hc hc₀
    · rw [potential_withFramedX_single, one_mul]
      exact (if_neg h₀).symm

/-- The graph is cut out by these functions. -/
theorem mem_parabolicGraph_iff :
    z ∈ parabolicGraph i ↔ ∀ a : {a // a ∈ crossingRoots i}, stageDual i a.1 z = 0 := by
  rw [mem_parabolicGraph, and_iff_right hz, adjointY_eq_iff]
  refine ⟨fun h a => ?_, fun h => Matrix.ext fun k l => ?_⟩
  · by_cases ha : a.1 = crossingRoot i
    · rw [ha, stageDual_crossingRoot, crossingDual_eq_zero_iff hz]
      intro k l hkl
      have e := congrFun (congrFun h k) l
      rw [framedDifference, Matrix.sub_apply, z.Y_strict 0 k l hkl, zero_sub,
        Matrix.zero_apply, neg_eq_zero] at e
      exact e
    · simp [stageDual_of_ne ha, unitDual, h]
  · rcases le_or_gt l k with hkl | hkl
    · have hp := h ⟨crossingRoot i, mem_crossingRoots.2 (Or.inr rfl)⟩
      rw [stageDual_crossingRoot] at hp
      rw [framedDifference_apply_of_le hz hkl, hp, zero_mul, Matrix.zero_apply]
    · have ha := h ⟨⟨0, k, l, hkl⟩, mem_crossingRoots.2 (Or.inl rfl)⟩
      rwa [stageDual_of_ne fun e => absurd (congrArg Root.copy e) (by simp [crossingRoot])] at ha

end Parabolic

end OblomkovRozansky
