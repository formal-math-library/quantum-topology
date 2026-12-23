import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Atlas

/-!
# Equivariant fields spanning the equations of a meeting

The real part of each quaternion equation and each scalar equation is moved by a constant field.
Where two members `a`, `b` of the first tuple do not commute, the imaginary parts of `a`, `b` and
`a * b - b * a` form a basis which turns with conjugation. Placed in one quaternion equation each,
these fields commute with conjugation, are smooth, and span all equations at each point of the
domain.

## Main definitions

* `Canon.CassonHeegaard.systemFields`

## Main results

* `Canon.CassonHeegaard.systemFields_systemAct`
* `Canon.CassonHeegaard.surjective_systemFields`
-/

noncomputable section

open Matrix Quaternion Set Function
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The fields: one for the real part in each slot, one for each scalar equation and three for
each slot and patch. -/
abbrev SystemFieldIndex (g : ℕ) : Type :=
  ((Fin g × Fin 2) ⊕ (Fin g ⊕ Fin g)) ⊕ ((Fin g × Fin 2) × SystemPatch g × Fin 3)

/-- The imaginary parts of the members of a patch and of their commutator. -/
def patchFrame (p : SystemPatch g) (z : Unknown g → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![imCoords (patchFirst p z), imCoords (patchSecond p z),
    imCoords (patchFirst p z * patchSecond p z - patchSecond p z * patchFirst p z)]

/-- The quaternion of a field in each slot. -/
def fieldQuaternion (c : SystemFieldIndex g) (z : Unknown g → ℝ) : Fin g × Fin 2 → ℍ[ℝ] :=
  match c with
  | Sum.inl (Sum.inl j) => Pi.single j 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (j, p, m) => Pi.single j (imQuaternion (patchFrame p z m))

/-- The scalar of a field in each scalar equation. -/
def fieldScalar (c : SystemFieldIndex g) : Fin g ⊕ Fin g → ℝ :=
  match c with
  | Sum.inl (Sum.inr s) => Pi.single s 1
  | _ => 0

/-- The fields, as the columns of a matrix. -/
def systemFields (g : ℕ) (z : Unknown g → ℝ) : Matrix (Equation g) (SystemFieldIndex g) ℝ :=
  Matrix.of fun r c =>
    Sum.elim (fun q => quatCoords (fieldQuaternion c z q.1) q.2) (fieldScalar c) r

theorem patchFrame_systemAct (p : SystemPatch g) (k : SUTwoGroup) (z : Unknown g → ℝ) (m : Fin 3) :
    patchFrame p (systemAct g k *ᵥ z) m = adMatrix k *ᵥ patchFrame p z m := by
  fin_cases m <;>
    simp [patchFrame, patchFirst, patchSecond, ← rotateQuaternion_apply,
      ← rotateQuaternion_mul_apply, mulVec_sub, ← imCoords_rotateQuaternion]

theorem fieldQuaternion_systemAct (c : SystemFieldIndex g) (k : SUTwoGroup) (z : Unknown g → ℝ)
    (j : Fin g × Fin 2) :
    fieldQuaternion c (systemAct g k *ᵥ z) j = rotateQuaternion k (fieldQuaternion c z j) := by
  rcases c with (i | s) | ⟨i, p, m⟩
  · rcases eq_or_ne j i with rfl | h
    · simpa [fieldQuaternion] using (rotateQuaternion_coe k 1).symm
    · simp [fieldQuaternion, h]
  · simp [fieldQuaternion]
  · rcases eq_or_ne j i with rfl | h
    · simp [fieldQuaternion, patchFrame_systemAct, rotateQuaternion_imQuaternion]
    · simp [fieldQuaternion, h]

/-- The fields commute with conjugation. -/
theorem systemFields_systemAct (k : SUTwoGroup) (z : Unknown g → ℝ) :
    systemFields g (systemAct g k *ᵥ z) = systemEqAct g k * systemFields g z := by
  ext r c
  have h : (systemEqAct g k * systemFields g z) r c =
      (systemEqAct g k *ᵥ Sum.elim (fun q => quatCoords (fieldQuaternion c z q.1) q.2)
        (fieldScalar c)) r := rfl
  rw [h, systemEqAct_mulVec]
  rcases r with ⟨j, n⟩ | s
  · simp [systemFields, fieldQuaternion_systemAct, rotateQuaternion_apply]
  · rfl

/-- The imaginary parts of two members and of their commutator have as determinant half the
square of the norm of the commutator. -/
theorem det_patchFrame (p : SystemPatch g) (z : Unknown g → ℝ) :
    (Matrix.of (patchFrame p z)).det = patchWeight p z / 2 := by
  simp only [det_fin_three, of_apply, patchFrame, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons, imCoords, LinearMap.coe_mk, AddHom.coe_mk, patchWeight, normSq_def',
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- The fields span the equations on the domain. -/
theorem surjective_systemFields {z : Unknown g → ℝ} (hz : z ∈ systemDomain g) :
    Surjective (systemFields g z).mulVec := fun y => by
  obtain ⟨p, hp⟩ := (systemAtlas g).exists_weight_pos z hz
  set M := (Matrix.of (patchFrame p z))ᵀ with hM
  have hu : IsUnit M := (isUnit_iff_isUnit_det M).2 (by
    rw [hM, det_transpose, det_patchFrame, isUnit_iff_ne_zero]
    exact (half_pos hp).ne')
  choose c hc using fun j : Fin g × Fin 2 =>
    (mulVec_surjective_iff_isUnit.2 hu) fun a : Fin 3 => y (Sum.inl (j, a.succ))
  refine ⟨Sum.elim (Sum.elim (fun j => y (Sum.inl (j, 0))) fun s => y (Sum.inr s))
    fun q => if q.2.1 = p then c q.1 q.2.2 else 0, funext fun r => ?_⟩
  rcases r with ⟨j, n⟩ | s
  · simp only [mulVec, dotProduct, systemFields, of_apply, Sum.elim_inl]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.sum_eq_single j (fun i _ hi => by simp [fieldQuaternion, Ne.symm hi]) (by simp),
      Finset.sum_eq_zero (fun i _ => by simp [fieldQuaternion]), add_zero,
      Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun i _ hi => by simp [fieldQuaternion, Ne.symm hi]) (by simp),
      Fintype.sum_prod_type,
      Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
    refine Fin.cases ?_ (fun a => ?_) n
    · simp [fieldQuaternion, quatCoords_eq_cons]
    · have h := congrFun (hc j) a
      simp only [mulVec, dotProduct] at h
      have h1 : imCoords (1 : ℍ[ℝ]) = 0 := by ext i; fin_cases i <;> simp [imCoords]
      rw [← h]
      simp [fieldQuaternion, quatCoords_eq_cons, hM, imCoords_imQuaternion, h1]
  · simp only [mulVec, dotProduct, systemFields, of_apply, Sum.elim_inr]
    rcases s with s | s <;> simp [fieldScalar, Pi.single_apply]

theorem contDiff_member (i : Fin g ⊕ Fin g) :
    ContDiff ℝ ∞ fun z : Unknown g → ℝ => member i z :=
  (member i).toContinuousLinearMap.contDiff

theorem contDiff_patchFrame (p : SystemPatch g) (m : Fin 3) :
    ContDiff ℝ ∞ fun z => patchFrame p z m := by
  have hi : ContDiff ℝ ∞ fun q : ℍ[ℝ] => imCoords q := imCoords.toContinuousLinearMap.contDiff
  have h1 : ContDiff ℝ ∞ fun z => patchFirst p z := contDiff_member _
  have h2 : ContDiff ℝ ∞ fun z => patchSecond p z := contDiff_member _
  fin_cases m
  exacts [hi.comp h1, hi.comp h2, hi.comp ((h1.mul h2).sub (h2.mul h1))]

/-- The fields are smooth. -/
theorem contDiff_systemFields (r : Equation g) (c : SystemFieldIndex g) :
    ContDiff ℝ ∞ fun z => systemFields g z r c := by
  rcases r with ⟨j, n⟩ | s
  · refine ((LinearMap.proj n).comp quatCoords.toLinearMap).toContinuousLinearMap.contDiff.comp
      (f := fun z => fieldQuaternion c z j) ?_
    rcases c with (i | s) | ⟨i, p, m⟩
    · exact contDiff_const
    · exact contDiff_const
    · rcases eq_or_ne j i with rfl | h
      · simp only [fieldQuaternion, Pi.single_eq_same]
        exact imQuaternion.toContinuousLinearMap.contDiff.comp (contDiff_patchFrame p m)
      · simp only [fieldQuaternion, Pi.single_eq_of_ne h]
        exact contDiff_const
  · exact contDiff_const

/-- The tangents of the orbits depend continuously on the point. -/
theorem continuous_systemOrbit (i : Unknown g) (l : Fin 3) :
    Continuous fun z => systemOrbit z i l := by
  rcases i with ⟨i, r⟩ | j | m
  · exact (continuous_apply r).comp ((quatCoords.toLinearMap.continuous_of_finiteDimensional).comp
      ((continuous_const.mul (contDiff_member i).continuous).sub
        ((contDiff_member i).continuous.mul continuous_const)))
  · exact continuous_const
  · have hm : Continuous fun z : Unknown g → ℝ => imQuaternion (multiplier z) :=
      imQuaternion.continuous_of_finiteDimensional.comp
        (continuous_pi fun l => continuous_apply _)
    exact (continuous_apply m).comp (imCoords.continuous_of_finiteDimensional.comp
      ((continuous_const.mul hm).sub (hm.mul continuous_const)))

end Canon.CassonHeegaard

end
