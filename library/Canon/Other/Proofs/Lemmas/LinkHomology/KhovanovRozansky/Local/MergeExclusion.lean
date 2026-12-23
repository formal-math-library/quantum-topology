import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.DifferentialTerms
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# Excluding one mark from the cube

Where a refinement of markings adds one arc only, the second entry of the row of that arc
generates what setting the new mark equal to an old one sends to zero. Dividing by it gives an
explicit homotopy, and with it an inverse of the projection up to homotopy that commutes exactly
with the differentials of the factorizations and with the exclusion of all marks but one.

## Main results

* `LinkMarking.Refinement.totalDifferential_excludeHomotopy_add`;
* `LinkMarking.Refinement.project_inclusion`, `LinkMarking.Refinement.inclusion_project`,
  `LinkMarking.Refinement.totalDifferential_inclusion`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking

variable {D : LinkDiagram}

/-- The term of a row on the chains of one resolution. -/
lemma rowTerm_apply (μ : LinkMarking D) (n : ℕ) (i : Fin μ.numRows) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    μ.rowTerm n i v s S = koszulSign S i *
      (if i ∈ S then μ.first n s i else μ.second s i) * v s (symmDiff S {i}) :=
  rfl

/-- The terms of the rows of two different rows and exterior multiplication anticommute. -/
lemma rowTerm_rowUp_comm (μ : LinkMarking D) (n : ℕ) {i r : Fin μ.numRows} (h : i ≠ r)
    (v : μ.Chain) : μ.rowTerm n i (μ.rowUp r v) = -μ.rowUp r (μ.rowTerm n i v) := by
  funext s
  rw [Pi.neg_apply, rowUp_apply_eq_koszulTerm]
  show koszulTerm (μ.first n s) (μ.second s) i (μ.rowUp r v s) = _
  rw [rowUp_apply_eq_koszulTerm]
  let a := Function.update (μ.first n s) r 1
  let b := Function.update (μ.second s) r 0
  have ei : koszulTerm a b i = koszulTerm (μ.first n s) (μ.second s) i :=
    LinearMap.ext fun f => funext fun S => by simp [a, b, koszulTerm, h]
  have er : koszulTerm a b r = koszulTerm (R := μ.Ring) (Pi.single r 1) 0 r :=
    LinearMap.ext fun f => funext fun S => by simp [a, b, koszulTerm]
  have := koszulTerm_anticomm a b h (v s)
  rw [ei, er] at this
  exact eq_neg_of_add_eq_zero_left this

variable {μ ν : LinkMarking D}

/-- The difference of the ends of an arc. -/
abbrev arcDiff (ν : LinkMarking D) (j : Fin ν.arcs.length) : ν.Ring :=
  (ν.arcs.get j).1 - (ν.arcs.get j).2

namespace Refinement

variable (R : μ.Refinement ν) {n : ℕ} {j : Fin ν.arcs.length}

/-- The division by the difference of the ends of the arc on what the projection forgets. -/
abbrev ArcSection (j : Fin ν.arcs.length) : Type :=
  RowSection (rename R.retract : ν.Ring →ₐ[MvPolynomial (Fin 0) ℚ] μ.Ring) (ν.arcDiff j)

variable {R} (e : R.ArcSection j)

/-- The division on each coefficient of a chain. -/
def divide : ν.Chain →ₗ[ℚ] ν.Chain :=
  LinearMap.pi fun s => LinearMap.pi fun S =>
    e.quot.restrictScalars ℚ ∘ₗ LinearMap.proj S ∘ₗ LinearMap.proj s

lemma divide_apply (v : ν.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin ν.numRows)) : divide e v s S = e.quot (v s S) :=
  rfl

/-- A chain all of whose coefficients vanish when the added mark is set equal to an old one. -/
def IsForgotten (R : μ.Refinement ν) (v : ν.Chain) : Prop :=
  ∀ s S, R.retractRing (v s S) = 0

lemma mul_quot_of_eq_zero {u : ν.Ring} (hu : R.retractRing u = 0) :
    ν.arcDiff j * e.quot u = u := by
  rw [e.mul_quot, show rename R.retract u = 0 from hu, map_zero, sub_zero]

lemma quot_mul_of_eq_zero (c : ν.Ring) {u : ν.Ring} (hu : R.retractRing u = 0) :
    e.quot (c * u) = c * e.quot u := by
  conv_lhs => rw [← mul_quot_of_eq_zero e hu, mul_left_comm, e.quot_mul]

lemma quot_sign_mul (S : Finset (Fin ν.numRows)) (i : Fin ν.numRows) (u : ν.Ring) :
    e.quot (koszulSign S i * u) = koszulSign S i * e.quot u := by
  rcases neg_one_pow_eq_or ν.Ring (S.filter fun t => i < t).card with h | h <;>
    simp [koszulSign, h]

lemma divide_rowUp (i : Fin ν.numRows) (v : ν.Chain) :
    divide e (ν.rowUp i v) = ν.rowUp i (divide e v) := by
  funext s S
  rw [divide_apply, rowUp_apply_apply, rowUp_apply_apply]
  split
  · exact quot_sign_mul e S i _
  · exact map_zero _

lemma divide_rowDown (i : Fin ν.numRows) (v : ν.Chain) :
    divide e (ν.rowDown i v) = ν.rowDown i (divide e v) := by
  funext s S
  rw [divide_apply, rowDown_apply_apply, rowDown_apply_apply]
  split
  · exact map_zero _
  · exact quot_sign_mul e S i _

lemma divide_wideUp (c : Fin D.numCrossings) (v : ν.Chain) :
    divide e (ν.wideUp c v) = ν.wideUp c (divide e v) := by
  funext s S
  rw [divide_apply, wideUp_apply, wideUp_apply]
  split
  · exact map_smul (e.quot.restrictScalars ℚ) _ _
  · exact map_zero _

lemma divide_wideDown (c : Fin D.numCrossings) (v : ν.Chain) :
    divide e (ν.wideDown c v) = ν.wideDown c (divide e v) := by
  funext s S
  rw [divide_apply, wideDown_apply, wideDown_apply]
  split
  · exact map_zero _
  · exact map_smul (e.quot.restrictScalars ℚ) _ _

lemma divide_scale_arcDiff (v : ν.Chain) : divide e (ν.arcDiff j • v) = v :=
  funext fun s => funext fun S => e.quot_mul (v s S)

lemma arcDiff_smul_divide {v : ν.Chain} (hv : IsForgotten R v) :
    ν.arcDiff j • divide e v = v :=
  funext fun s => funext fun S => mul_quot_of_eq_zero e (hv s S)

lemma divide_rowTerm (n : ℕ) (i : Fin ν.numRows) {v : ν.Chain} (hv : IsForgotten R v) :
    divide e (ν.rowTerm n i v) = ν.rowTerm n i (divide e v) := by
  funext s S
  rw [divide_apply, rowTerm_apply, rowTerm_apply, quot_mul_of_eq_zero e _ (hv s _)]
  rfl

/-- The homotopy: exterior multiplication by the row of the arc, then division. -/
def excludeHomotopy : ν.Chain →ₗ[ℚ] ν.Chain :=
  divide e ∘ₗ ν.rowUp (Fin.natAdd _ j)

lemma excludeHomotopy_excludeHomotopy (v : ν.Chain) :
    excludeHomotopy e (excludeHomotopy e v) = 0 := by
  let r : Fin ν.numRows := Fin.natAdd _ j
  show divide e (ν.rowUp r (divide e (ν.rowUp r v))) = 0
  rw [← divide_rowUp, show ν.rowUp r (ν.rowUp r v) = 0 from
    LinearMap.congr_fun (ν.rowUp_rowUp r) v, map_zero, map_zero]

lemma excludeHomotopy_rowUp {i : Fin ν.numRows} (h : i ≠ Fin.natAdd _ j) (v : ν.Chain) :
    excludeHomotopy e (ν.rowUp i v) = (-1 : ℚ) • ν.rowUp i (excludeHomotopy e v) := by
  show divide e (ν.rowUp _ (ν.rowUp i v)) = (-1 : ℚ) • ν.rowUp i (divide e (ν.rowUp _ v))
  rw [(ν.skew_rows h.symm).1.apply, map_smul, divide_rowUp]

lemma excludeHomotopy_rowDown {i : Fin ν.numRows} (h : i ≠ Fin.natAdd _ j) (v : ν.Chain) :
    excludeHomotopy e (ν.rowDown i v) = (-1 : ℚ) • ν.rowDown i (excludeHomotopy e v) := by
  show divide e (ν.rowUp _ (ν.rowDown i v)) = (-1 : ℚ) • ν.rowDown i (divide e (ν.rowUp _ v))
  rw [(ν.skew_rows h.symm).2.1.apply, map_smul, divide_rowDown]

lemma excludeHomotopy_wideUp (c : Fin D.numCrossings) (v : ν.Chain) :
    excludeHomotopy e (ν.wideUp c v) = ν.wideUp c (excludeHomotopy e v) := by
  show divide e (ν.rowUp _ (ν.wideUp c v)) = ν.wideUp c (divide e (ν.rowUp _ v))
  rw [(ν.skew_row_crossing _ c).1.apply, one_smul, divide_wideUp]

lemma excludeHomotopy_wideDown (c : Fin D.numCrossings) (v : ν.Chain) :
    excludeHomotopy e (ν.wideDown c v) = ν.wideDown c (excludeHomotopy e v) := by
  show divide e (ν.rowUp _ (ν.wideDown c v)) = ν.wideDown c (divide e (ν.rowUp _ v))
  rw [(ν.skew_row_crossing _ c).2.1.apply, one_smul, divide_wideDown]

section Section

variable (he : ∀ u, e.lift u = rename R.mark u)
include he

lemma quot_rename_mark (u : μ.Ring) : e.quot (rename R.mark u) = 0 := by
  have h := e.mul_quot (rename R.mark u)
  rw [← he, e.map_lift, sub_self] at h
  rw [← he, ← e.quot_mul (e.quot (e.lift u)), h, map_zero]

lemma quot_mark_mul (P : μ.Ring) (u : ν.Ring) :
    e.quot (rename R.mark P * u) = rename R.mark P * e.quot u := by
  conv_lhs => rw [← sub_add_cancel u (e.lift (rename R.retract u)), ← e.mul_quot u, he,
    mul_add, ← map_mul, map_add, quot_rename_mark e he, add_zero, mul_left_comm, e.quot_mul]

lemma excludeHomotopy_X_smul (x : μ.InternalMark) (v : ν.Chain) :
    excludeHomotopy e ((X (R.mark x) : ν.Ring) • v) =
      (X (R.mark x) : ν.Ring) • excludeHomotopy e v := by
  let r : Fin ν.numRows := Fin.natAdd _ j
  have hup : ν.rowUp r ((X (R.mark x) : ν.Ring) • v) = (X (R.mark x) : ν.Ring) • ν.rowUp r v :=
    ((ν.skew_smul_row (X (R.mark x)) r).1.apply v).trans (one_smul _ _)
  show divide e (ν.rowUp r ((X (R.mark x) : ν.Ring) • v)) =
    (X (R.mark x) : ν.Ring) • divide e (ν.rowUp r v)
  funext s S
  rw [divide_apply, hup, ← rename_X R.mark x]
  exact quot_mark_mul e he _ _

lemma excludeHomotopy_lift (u : μ.Chain) : excludeHomotopy e (R.lift u) = 0 := by
  show divide e (ν.rowUp _ (R.lift u)) = 0
  rw [divide_rowUp]
  refine (congrArg _ (funext fun s => funext fun S => ?_)).trans (map_zero _)
  rw [divide_apply]
  classical
  by_cases hS : ↑S ⊆ Set.range R.row
  · obtain ⟨S, rfl⟩ := R.exists_map_row_eq hS
    rw [R.lift_map, quot_rename_mark e he]
    rfl
  · rw [R.lift_apply_of_not_subset _ _ hS, map_zero]
    rfl

end Section

variable (hr : ∀ i, i ∈ Set.range R.arc ↔ i ≠ j)
include hr

lemma mem_range_row {i : Fin ν.numRows} (h : i ≠ Fin.natAdd _ j) : i ∈ Set.range R.row := by
  induction i using Fin.addCases with
  | left a => exact ⟨_, R.row_castAdd a⟩
  | right k =>
    obtain ⟨l, hl⟩ := (hr k).2 fun hk => h (by rw [hk])
    exact ⟨_, (R.row_natAdd l).trans (by rw [hl])⟩

omit hr in
lemma natAdd_notMem_range_row (hj : j ∉ Set.range R.arc) :
    Fin.natAdd _ j ∉ Set.range R.row := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left a =>
    exact absurd (congrArg Fin.val ((R.row_castAdd a).symm.trans hi))
        (Nat.ne_of_lt (a.2.trans_le (Nat.le_add_right _ _)))
  | right k =>
    exact hj ⟨k, Fin.natAdd_injective _ _ ((R.row_natAdd k).symm.trans hi)⟩

lemma project_excludeHomotopy (v : ν.Chain) : R.project (excludeHomotopy e v) = 0 := by
  show R.project (divide e (ν.rowUp _ v)) = 0
  rw [divide_rowUp]
  exact R.project_rowUp_of_notMem (natAdd_notMem_range_row fun h => (hr j).1 h rfl) _

/-- Without the row of the arc only the coefficients that the projection forgets are left. -/
lemma retractRing_apply_eq_zero {v : ν.Chain} (hv : R.project v = 0)
    {S : Finset (Fin ν.numRows)} (hS : Fin.natAdd _ j ∉ S) (s : Finset (Fin D.numCrossings)) :
    R.retractRing (v s S) = 0 := by
  obtain ⟨T, rfl⟩ := R.exists_map_row_eq (T := S) fun i hi =>
    mem_range_row hr fun e => hS (e ▸ hi)
  exact congrFun (congrFun hv s) T

lemma isForgotten_rowUp {v : ν.Chain} (hv : R.project v = 0) :
    IsForgotten R (ν.rowUp (Fin.natAdd _ j) v) := fun s S => by
  rw [rowUp_apply_apply]
  split
  · next h =>
    rw [map_mul, retractRing_apply_eq_zero hr hv (by simp [Finset.mem_symmDiff, h]), mul_zero]
  · exact map_zero _

lemma isForgotten_rowDown_rowUp {v : ν.Chain} (hv : R.project v = 0) :
    IsForgotten R (ν.rowDown (Fin.natAdd _ j) (ν.rowUp (Fin.natAdd _ j) v)) := fun s S => by
  rw [rowDown_apply_apply]
  split
  · exact map_zero _
  · rw [map_mul, isForgotten_rowUp hr hv, mul_zero]

/-- On what the projection forgets the homotopy gives the identity. -/
theorem totalDifferential_excludeHomotopy_add {v : ν.Chain} (hv : R.project v = 0) :
    ν.totalDifferential n (excludeHomotopy e v) +
      excludeHomotopy e (ν.totalDifferential n v) = v := by
  set r : Fin ν.numRows := Fin.natAdd _ j with hr'
  have hterm : ∀ i, i ≠ r → ν.rowTerm n i (excludeHomotopy e v) +
      excludeHomotopy e (ν.rowTerm n i v) = 0 := by
    intro i hi
    have h := divide_rowTerm e n i (isForgotten_rowUp hr hv)
    rw [ν.rowTerm_rowUp_comm n hi, map_neg] at h
    show ν.rowTerm n i (divide e (ν.rowUp r v)) + divide e (ν.rowUp r (ν.rowTerm n i v)) = 0
    rw [← h, neg_add_cancel]
  simp only [totalDifferential_eq_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single r (fun i _ hi => hterm i hi) (by simp)]
  rw [rowTerm_eq_const r (fun _ => Fin.append_right _ _ j) (fun _ => Fin.append_right _ _ j)]
  generalize arcPolynomial n (ν.arcs.get j).1 (ν.arcs.get j).2 = A
  show A • ν.rowUp r (divide e (ν.rowUp r v)) +
      ν.arcDiff j • ν.rowDown r (divide e (ν.rowUp r v)) +
      divide e (ν.rowUp r (A • ν.rowUp r v + ν.arcDiff j • ν.rowDown r v)) = v
  have hup : ∀ w, ν.rowUp r (ν.rowUp r w) = 0 := LinearMap.congr_fun (ν.rowUp_rowUp r)
  have hmul : ∀ (P : ν.Ring) w, ν.rowUp r (P • w) = P • ν.rowUp r w := fun P w =>
    ((ν.skew_smul_row P r).1.apply w).trans (one_smul _ _)
  rw [← divide_rowUp, hup, map_zero, smul_zero, zero_add, ← divide_rowDown,
    arcDiff_smul_divide e (isForgotten_rowDown_rowUp hr hv), map_add, hmul, hmul, hup, smul_zero,
    zero_add, divide_scale_arcDiff]
  exact LinearMap.congr_fun (ν.rowDown_rowUp_add r) v

omit hr in
/-- The inclusion of the coarser cube: the lift corrected by the homotopy. -/
def inclusion (n : ℕ) : μ.Chain →ₗ[ℚ] ν.Chain :=
  R.lift - excludeHomotopy e ∘ₗ ν.totalDifferential n ∘ₗ R.lift

lemma project_inclusion (u : μ.Chain) : R.project (inclusion e n u) = u := by
  show R.project (R.lift u - excludeHomotopy e (ν.totalDifferential n (R.lift u))) = u
  rw [map_sub, project_excludeHomotopy e hr, R.project_lift, sub_zero]

variable (he : ∀ u, e.lift u = rename R.mark u)
include he

/-- The inclusion after the projection differs from the identity by the homotopy. -/
theorem inclusion_project (v : ν.Chain) :
    inclusion e n (R.project v) = v -
      (ν.totalDifferential n (excludeHomotopy e v) +
        excludeHomotopy e (ν.totalDifferential n v)) := by
  have h := totalDifferential_excludeHomotopy_add e hr (n := n)
    (v := v - R.lift (R.project v)) (by rw [map_sub, R.project_lift, sub_self])
  simp only [map_sub, excludeHomotopy_lift e he, sub_zero] at h
  show R.lift (R.project v) - excludeHomotopy e (ν.totalDifferential n (R.lift (R.project v))) = _
  linear_combination (norm := abel) h

omit hr in
lemma excludeHomotopy_inclusion (u : μ.Chain) : excludeHomotopy e (inclusion e n u) = 0 := by
  show excludeHomotopy e (R.lift u - excludeHomotopy e (ν.totalDifferential n (R.lift u))) = 0
  rw [map_sub, excludeHomotopy_lift e he, excludeHomotopy_excludeHomotopy, sub_zero]

lemma excludeHomotopy_totalDifferential_inclusion (u : μ.Chain) :
    excludeHomotopy e (ν.totalDifferential n (inclusion e n u)) = 0 := by
  have h := inclusion_project e hr he (n := n) (inclusion e n u)
  rw [project_inclusion e hr, excludeHomotopy_inclusion e he, map_zero, zero_add] at h
  exact sub_eq_self.1 h.symm

/-- The inclusion commutes with the differentials of the factorizations. -/
theorem totalDifferential_inclusion (u : μ.Chain) :
    ν.totalDifferential n (inclusion e n u) = inclusion e n (μ.totalDifferential n u) := by
  have hsq : ν.totalDifferential n (ν.totalDifferential n (inclusion e n u)) = 0 :=
    funext fun s => ν.koszulDifferential_sq_eq_zero n s _
  conv_rhs => rw [← project_inclusion e hr (n := n) u, ← R.project_totalDifferential,
    inclusion_project e hr he, hsq, map_zero, excludeHomotopy_totalDifferential_inclusion e hr he,
    map_zero, add_zero, sub_zero]

end Refinement

end Canon.LinkHomology.KhovanovRozansky.LinkMarking

end
