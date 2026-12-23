import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The unit sphere modulo the antipodal map is the real projective space

Let `E` be a real normed space. The real projective space of `E` is Mathlib's
`Projectivization ℝ E`, the set of lines of `E`; its topology is the quotient topology of the
space of non-zero vectors, for which a set `U` of lines is open when
`Projectivization.mk' ℝ ⁻¹' U` is open. Mathlib has no instance for it, so the statements below
spell it out.

* `Projectivization.mk_eq_mk_iff_normalize`: two non-zero vectors span the same line exactly when
  their normalisations are equal or opposite.
* `Projectivization.exists_equiv_of_antipodal`: a quotient map of the unit sphere of `E` whose
  fibres are the pairs `{x, -x}` identifies its target with the real projective space of `E`.
-/

open Topology

namespace Projectivization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalisation `v ↦ v / ‖v‖` of non-zero vectors, with values in the unit sphere. -/
noncomputable def normalize (v : {v : E // v ≠ 0}) : Metric.sphere (0 : E) 1 :=
  ⟨‖(v : E)‖⁻¹ • (v : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩

/-- The underlying vector of the normalisation of `v` is `v / ‖v‖`. -/
theorem coe_normalize (v : {v : E // v ≠ 0}) :
    (normalize v : E) = ‖(v : E)‖⁻¹ • (v : E) :=
  rfl

/-- Normalisation is continuous. -/
theorem continuous_normalize : Continuous (normalize (E := E)) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.smul ?_ continuous_subtype_val
  exact (continuous_norm.comp continuous_subtype_val).inv₀ fun v => norm_ne_zero_iff.mpr v.2

/-- Normalisation fixes the points of the unit sphere. -/
theorem normalize_coe (x : Metric.sphere (0 : E) 1) :
    normalize ⟨(x : E), ne_zero_of_mem_unit_sphere x⟩ = x := by
  apply Subtype.ext
  rw [coe_normalize]
  simp [mem_sphere_zero_iff_norm.mp x.2]

/-- Normalisation is a quotient map of the space of non-zero vectors onto the unit sphere. -/
theorem isQuotientMap_normalize : IsQuotientMap (normalize (E := E)) :=
  IsQuotientMap.of_inverse
    (f := fun x : Metric.sphere (0 : E) 1 =>
      (⟨(x : E), ne_zero_of_mem_unit_sphere x⟩ : {v : E // v ≠ 0}))
    (Continuous.subtype_mk continuous_subtype_val _) continuous_normalize normalize_coe

/-- Two non-zero vectors span the same real line exactly when their normalisations are equal or
opposite. -/
theorem mk_eq_mk_iff_normalize (v w : {v : E // v ≠ 0}) :
    Projectivization.mk' ℝ v = Projectivization.mk' ℝ w ↔
      normalize w = normalize v ∨ normalize w = -normalize v := by
  have hv : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.mpr v.2
  have hw : ‖(w : E)‖ ≠ 0 := norm_ne_zero_iff.mpr w.2
  rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk,
    Projectivization.mk_eq_mk_iff' ℝ _ _ v.2 w.2]
  constructor
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact v.2 ha.symm
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · right
      apply Subtype.ext
      rw [coe_neg_sphere, coe_normalize, coe_normalize, ← ha, norm_smul,
        Real.norm_eq_abs, abs_of_neg hneg, smul_smul, ← neg_smul]
      congr 1
      field_simp
    · left
      apply Subtype.ext
      rw [coe_normalize, coe_normalize, ← ha, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        smul_smul]
      congr 1
      field_simp
  · rintro (h | h)
    · have h' := congrArg (Subtype.val : Metric.sphere (0 : E) 1 → E) h
      rw [coe_normalize, coe_normalize] at h'
      refine ⟨‖(v : E)‖ * ‖(w : E)‖⁻¹, ?_⟩
      rw [mul_smul, h', smul_smul, mul_inv_cancel₀ hv, one_smul]
    · have h' := congrArg (Subtype.val : Metric.sphere (0 : E) 1 → E) h
      rw [coe_neg_sphere, coe_normalize, coe_normalize] at h'
      refine ⟨-(‖(v : E)‖ * ‖(w : E)‖⁻¹), ?_⟩
      rw [neg_smul, mul_smul, h', smul_neg, smul_smul, mul_inv_cancel₀ hv, one_smul, neg_neg]

/-- The unit sphere modulo the antipodal map is the real projective space: if the fibres of a
quotient map `f` of the unit sphere of `E` are the pairs `{x, -x}`, then sending `f x` to the line
through `x` is a bijection of the target of `f` onto the set of lines of `E`, and it is a
homeomorphism for the quotient topology of the latter: a set `U` of lines has open preimage in
the target of `f` exactly when the set of non-zero vectors spanning a line of `U` is open. -/
theorem exists_equiv_of_antipodal {X : Type*} [TopologicalSpace X]
    {f : Metric.sphere (0 : E) 1 → X} (hf : IsQuotientMap f)
    (hfib : ∀ x y, f x = f y ↔ y = x ∨ y = -x) :
    ∃ e : X ≃ Projectivization ℝ E,
      (∀ x : Metric.sphere (0 : E) 1,
        e (f x) = Projectivization.mk ℝ (x : E) (ne_zero_of_mem_unit_sphere x)) ∧
      ∀ U : Set (Projectivization ℝ E),
        IsOpen (e ⁻¹' U) ↔ IsOpen (Projectivization.mk' ℝ ⁻¹' U) := by
  let τ : TopologicalSpace (Projectivization ℝ E) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℝ) inferInstance
  have hP : IsQuotientMap (Projectivization.mk' ℝ : {v : E // v ≠ 0} → Projectivization ℝ E) :=
    ⟨⟨rfl⟩, Quotient.mk''_surjective⟩
  have hq : IsQuotientMap (f ∘ normalize) := hf.comp isQuotientMap_normalize
  have key : ∀ v w : {v : E // v ≠ 0},
      (f ∘ normalize) v = (f ∘ normalize) w ↔
        Projectivization.mk' ℝ v = Projectivization.mk' ℝ w := by
    intro v w
    rw [Function.comp_apply, Function.comp_apply, hfib, mk_eq_mk_iff_normalize]
  let e : X ≃ₜ Projectivization ℝ E := hq.homeomorphOfKerEq hP key
  refine ⟨e.toEquiv, fun x => ?_, fun U => ?_⟩
  · have h := hq.homeomorphOfKerEq_apply hP key ⟨(x : E), ne_zero_of_mem_unit_sphere x⟩
    rw [Function.comp_apply, normalize_coe] at h
    exact h
  · exact e.isOpen_preimage.trans isOpen_coinduced

end Projectivization
