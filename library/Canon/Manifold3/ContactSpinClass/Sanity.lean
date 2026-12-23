/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Manifold3.TwistedContact
import Canon.Manifold3.Contact.Sanity
import Canon.Manifold3.ContactSpinClass

/-!
# Tests for the spin-c class of a contact structure

* The class is unique, and every positive contact form that is positive on some field without
  zeros has the class of this field; forms with the same sign on every vector share it.
* A form that has a class has none for the opposite orientation.
* On the three-sphere the standard form has exactly one class, that of the Hopf field.
* `dz` is no contact form and has no class, although it is positive on `∂/∂z`.
* On punctured space the twisted form has the class of the vector `A` it is positive on and not
  that of `-A`, which is a different one: the sign of the coorientation is seen.
-/

namespace Manifold3.ContactSpinClassSanity

open scoped Manifold ContDiff
open Set Module
open ContactSanity (sphereForm sphereForm_apply img)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A form is positive on the segment between two vectors it is positive on. -/
theorem segment_pos (x : M) {u v : TangentSpace (𝓡 3) x} (hu : 0 < α x fun _ => u)
    (hv : 0 < α x fun _ => v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < α x fun _ => (1 - t) • u + t • v := by
  let L := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
    (α x)
  have e : ∀ w, L w = α x fun _ => w := fun w => congrArg (α x) (funext fun i => by fin_cases i; rfl)
  rw [← e, map_add, map_smul, map_smul, e, e, smul_eq_mul, smul_eq_mul]
  rcases ht.1.eq_or_lt with rfl | h0
  · simpa using hu
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hu.le) (mul_pos h0 hv)

/-- **The class is unique.** -/
theorem isContactSpinClass_unique {s s' : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsContactSpinClass o α s) (h' : IsContactSpinClass o α s') : s = s' := by
  obtain ⟨-, u, hu, hpu, rfl⟩ := h
  obtain ⟨-, v, hv, hpv, rfl⟩ := h'
  refine Quotient.sound fun x => ⟨fun t y => (1 - t) • u y + t • v y, ?_, fun t ht y _ => ?_,
    fun y _ => by simp⟩
  · exact Manifold.continuousOn_tangent_smul_add_smul (hu.1.comp continuous_snd).continuousOn
      (hv.1.comp continuous_snd).continuousOn (by fun_prop) (by fun_prop)
  · refine ⟨fun h0 => ?_, fun hy => ?_⟩
    · have h1 := segment_pos (α := α) y (hpu y) (hpv y) ht
      rw [show (1 - t) • u y + t • v y = 0 from h0] at h1
      exact h1.ne' ((α y).map_coord_zero 0 rfl)
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact absurd hy (notMem_empty y)

/-- Forms that are positive on the same vectors have the same class: it depends only on the
cooriented planes. -/
theorem isContactSpinClass_congr {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsContactSpinClass o α s) (h' : IsContactForm o α')
    (hsame : ∀ x v, 0 < α x (fun _ => v) → 0 < α' x fun _ => v) :
    IsContactSpinClass o α' s := by
  obtain ⟨-, u, hu, hpos, rfl⟩ := h
  exact ⟨h', u, hu, fun x => hsame x _ (hpos x), rfl⟩

/-- **The orientation is seen.**  A form with a class has none for the opposite orientation, for
which it is a negative contact form. -/
theorem not_isContactSpinClass_neg_orientation [Nonempty M] {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsContactSpinClass o α s) (s' : Manifold.VectorFieldClass (𝓡 3) M) :
    ¬ IsContactSpinClass (-o) α s' := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨b, hb⟩ := ContactSanity.exists_positive_basis o x
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm (2 : Fin 3)
  let b' := b.unitsSMul fun i => if i = i₀ then -1 else 1
  have hb' : b'.orientation = (-o).toFun x := by
    refine Eq.trans ?_ (congrArg Neg.neg hb)
    refine (Basis.orientation_ne_iff_eq_neg b b'.orientation).1 fun e => ?_
    have hd := (Basis.orientation_eq_iff_det_pos b b').1 e.symm
    rw [Basis.det_unitsSMul_self] at hd
    simp [Finset.prod_ite_eq', apply_ite] at hd
    norm_num at hd
  have h1 := h.1.2 x b hb
  have h2 := h'.1.2 x b' hb'
  have e : (fun i => b' (finCongr finrank_euclideanSpace_fin.symm i)) =
      Function.update (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) 2 (-b i₀) := by
    funext i
    fin_cases i <;> simp [b', i₀, Basis.unitsSMul_apply]
  rw [e] at h2
  have h3 := lt_of_lt_of_eq h2 ((Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
    (Manifold.extDeriv (𝓡 3) α) x).toMultilinearMap.map_update_neg _ 2 (b i₀))
  rw [Function.update_eq_self_iff.2 rfl] at h3
  exact lt_asymm h1 (neg_pos.1 h3)

/-! ### The three-sphere -/

/-- The coordinates of the Hopf field in the quaternion frame. -/
noncomputable def hopfCoeff (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2, 2 * (x 1 * x 2 - x 0 * x 3),
    2 * (x 1 * x 3 + x 0 * x 2)]

/-- The Hopf field is positive for the standard form. -/
theorem sphereForm_hopf_pos (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < sphereForm x fun _ => Manifold.quatFrame x (hopfCoeff x.1) := by
  rw [sphereForm_apply x _ _ rfl,
    show img x (Manifold.quatFrame x (hopfCoeff x.1)) = Manifold.quatMul x.1 (hopfCoeff x.1)
      from Manifold.mvfderiv_coe_quatFrame x _]
  refine lt_of_lt_of_eq (one_pos (α := ℝ)) ?_
  rw [Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one, Manifold.quatMul_apply_two,
    Manifold.quatMul_apply_three]
  have h := Manifold.sum_sq_of_mem_sphere_fin_four x
  simp [hopfCoeff]
  linear_combination (-(x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) - 1) * h

/-- The Hopf field is a relative vector field. -/
theorem isRelativeVectorField_hopf :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3)
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Manifold.quatFrame x (hopfCoeff x.1) := by
  refine ⟨Manifold.continuous_quatFrame.comp (continuous_id.prodMk ?_), fun x h => ?_,
    fun x hx => ?_⟩
  · exact (by unfold hopfCoeff; fun_prop : Continuous hopfCoeff).comp continuous_subtype_val
  · have h1 := sphereForm_hopf_pos x
    rw [show Manifold.quatFrame x (hopfCoeff x.1) = 0 from h] at h1
    exact h1.ne' ((sphereForm x).map_coord_zero 0 rfl)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- **Example.**  The classes of the standard form of the sphere are exactly that of the Hopf
field. -/
theorem isContactSpinClass_sphereForm_iff
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsContactSpinClass (Manifold.sphereOrientation 3) sphereForm s ↔
      s = Manifold.VectorFieldClass.mk _ isRelativeVectorField_hopf :=
  have h : IsContactSpinClass (Manifold.sphereOrientation 3) sphereForm
      (Manifold.VectorFieldClass.mk _ isRelativeVectorField_hopf) :=
    ⟨ContactSanity.isContactForm_sphereForm, _, _, sphereForm_hopf_pos, rfl⟩
  ⟨fun hs => isContactSpinClass_unique hs h, fun e => e ▸ h⟩

/-- **Non-example.**  The form `dz` of three-space has no class, although it is positive on
`∂/∂z`. -/
theorem not_isContactSpinClass_dz
    (s : Manifold.VectorFieldClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsContactSpinClass (Manifold.Orientation.euclidean 3)
      (RadialForm.radialForm (fun _ => 1) fun _ => 0) s :=
  fun h => ContactSanity.not_isContactForm_dz h.1

/-- The constant field `∂/∂z` is positive for `dz`. -/
theorem dz_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < RadialForm.radialForm (fun _ => 1) (fun _ => 0) p ![EuclideanSpace.single 2 1] := by
  rw [RadialForm.radialForm, RadialForm.form_apply]
  simp [RadialForm.radialCoeff]

/-! ### Punctured space -/

open TwistedContact

/-- The twisted form has the class of the vector it is positive on. -/
theorem isContactSpinClass_twistedForm :
    IsContactSpinClass orientation twistedForm
      (Manifold.VectorFieldClass.mk _ isRelativeVectorField_field) :=
  ⟨isContactForm_twistedForm, _, _, twistedForm_field_pos, rfl⟩

/-- **The coorientation is seen.**  The class of the opposite vector is not the class of the
twisted form. -/
theorem not_isContactSpinClass_neg :
    ¬ IsContactSpinClass orientation twistedForm
      (Manifold.VectorFieldClass.mk _ isRelativeVectorField_neg_field) :=
  fun h => mk_ne_mk_neg (isContactSpinClass_unique isContactSpinClass_twistedForm h)

end Manifold3.ContactSpinClassSanity
