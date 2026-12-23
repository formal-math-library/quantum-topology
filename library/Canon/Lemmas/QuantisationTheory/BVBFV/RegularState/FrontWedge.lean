/-
Several one-forms in front of an alternating form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.OneForm

/-!
# Several one-forms in front of an alternating form

Products with one-forms anticommute.  The product of several of them and a form takes on a dual
frame the values of the form, up to a sign.

## Main definitions

* `QuantisationTheory.BVBFV.frontWedge`: the product of several one-forms and a form.

## Main results

* `QuantisationTheory.BVBFV.oneWedge_self`, `QuantisationTheory.BVBFV.oneWedge_comm`
* `QuantisationTheory.BVBFV.frontWedge_append`: its value on a dual frame.

This file contains lemmas and auxiliary definitions only.
-/

open Function ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {q k : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The square of a one-form is zero. -/
theorem oneWedge_self (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    oneWedge ℓ (oneWedge ℓ α) = 0 := by
  refine Eq.trans (congrArg alternatizeUncurryFin ?_)
    (alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      (f := ℓ.smulRight (ℓ.smulRight α)) fun x y => ?_)
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, map_smul]
    rfl
  · simp [smul_smul, mul_comm]

/-- One-forms anticommute. -/
theorem oneWedge_comm (ℓ ℓ' : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    oneWedge ℓ (oneWedge ℓ' α) = -oneWedge ℓ' (oneWedge ℓ α) := by
  have h := oneWedge_self (ℓ + ℓ') α
  simp only [oneWedge_add_left, oneWedge_add_right, oneWedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The product of the one-forms `ℓ`, in their order, and the form `α`. -/
def frontWedge : ∀ {k : ℕ}, (Fin k → E →L[ℝ] ℝ) → E [⋀^Fin q]→L[ℝ] ℝ → E [⋀^Fin (q + k)]→L[ℝ] ℝ
  | 0, _, α => α
  | _ + 1, ℓ, α => oneWedge (ℓ 0) (frontWedge (fun i => ℓ i.succ) α)

/-- The product is natural. -/
theorem frontWedge_compContinuousLinearMap (ℓ : Fin k → F →L[ℝ] ℝ) (α : F [⋀^Fin q]→L[ℝ] ℝ)
    (L : E →L[ℝ] F) : (frontWedge ℓ α).compContinuousLinearMap L =
      frontWedge (fun i => (ℓ i).comp L) (α.compContinuousLinearMap L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (oneWedge_compContinuousLinearMap _ _ _).trans (congrArg _ (ih _))

theorem frontWedge_smul_right (c : ℝ) (ℓ : Fin k → E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    frontWedge ℓ (c • α) = c • frontWedge ℓ α := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg _ (ih _)).trans (oneWedge_smul_right _ _ _)

theorem frontWedge_zero (ℓ : Fin k → E →L[ℝ] ℝ) :
    frontWedge ℓ (0 : E [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  simpa using frontWedge_smul_right 0 ℓ (0 : E [⋀^Fin q]→L[ℝ] ℝ)

theorem frontWedge_smul_left (c : ℝ) (ℓ : Fin k → E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    frontWedge (fun i => c • ℓ i) α = c ^ k • frontWedge ℓ α := by
  induction k with
  | zero => exact (one_smul _ _).symm
  | succ k ih =>
    refine (congrArg _ (ih _)).trans ?_
    rw [oneWedge_smul_left, oneWedge_smul_right, smul_smul, ← pow_succ']
    rfl

/-- **The value on a dual frame** behind vectors on which the one-forms vanish. -/
theorem frontWedge_append (ℓ : Fin k → E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin q → E)
    (w : Fin k → E) (hv : ∀ i j, ℓ i (v j) = 0) (hw : ∀ i j, ℓ i (w j) = if i = j then 1 else 0) :
    frontWedge ℓ α (Fin.append v w) = (-1) ^ (q * k) * α v := by
  induction k with
  | zero =>
    simp only [Fin.append_right_nil v w rfl]
    simp [frontWedge]
  | succ k ih =>
    set u : Fin (q + k + 1) → E := Fin.append (n := k + 1) v w with hu
    set p : Fin (q + k + 1) := Fin.natAdd q (0 : Fin (k + 1)) with hp
    have hu0 : ∀ i, i ≠ p → ℓ 0 (u i) = 0 := by
      intro i hi
      revert hi
      refine Fin.addCases (m := q) (n := k + 1) (fun a _ => ?_) (fun b hb => ?_) i
      · rw [hu, Fin.append_left, hv]
      · rw [hu, Fin.append_right, hw, if_neg]
        rintro rfl
        exact hb rfl
    have h1 : ℓ 0 (u p) = 1 := by
      rw [hu, hp, Fin.append_right, hw, if_pos rfl]
    have h2 : p.removeNth u = Fin.append v fun i => w i.succ := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left, Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _
          (by simp [hp, Fin.lt_def])]
        exact Fin.append_left v w a
      · rw [Fin.append_right, Fin.removeNth, Fin.succAbove_of_le_castSucc _ _
          (by simp [hp, Fin.le_def])]
        exact Fin.append_right v w b.succ
    refine (oneWedge_apply (ℓ 0) (frontWedge (fun i => ℓ i.succ) α) u).trans ?_
    rw [Finset.sum_eq_single p (fun i _ hi => by rw [hu0 i hi]; ring) (by simp), h1, h2,
      ih _ _ (fun i j => hv _ _) fun i j => by rw [hw]; simp [Fin.succ_inj]]
    simp only [hp, Fin.val_natAdd, Fin.val_zero, add_zero]
    ring

end QuantisationTheory.BVBFV

end
