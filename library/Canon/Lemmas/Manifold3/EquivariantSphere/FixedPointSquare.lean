/-
The square of a map of the two-sphere has a fixed point.
-/
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Homotopy.Basic

/-!
# Fixed points of squares of maps of the two-sphere

A map of the sphere without fixed points is homotopic to the antipodal map, whose square is the
identity.  So if a map and its square had no fixed points, the identity would be homotopic to the
antipodal map, which reverses orientation.  In particular a free action of a finite group on the
sphere has no element of order above two.

## Main results

* `EquivariantSphere.exists_apply_apply_eq`
-/

open Metric

noncomputable section

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 : Type := sphere (0 : E3) 1

/-- The antipodal map. -/
private def antipode : C(S2, S2) :=
  ⟨fun x => -x, continuous_neg⟩

/-- A map without fixed points is homotopic to the antipodal map. -/
private theorem homotopic_antipode (f : C(S2, S2)) (hf : ∀ x, f x ≠ x) :
    f.Homotopic antipode := by
  let G : unitInterval × S2 → E3 := fun a =>
    (1 - (a.1 : ℝ)) • (f a.2 : E3) - (a.1 : ℝ) • (a.2 : E3)
  have hG : Continuous G := by fun_prop
  have hne : ∀ a, G a ≠ 0 := by
    rintro ⟨t, x⟩ h
    have h' : (1 - (t : ℝ)) • (f x : E3) = (t : ℝ) • (x : E3) := sub_eq_zero.1 h
    have hn := congrArg norm h'
    simp only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one,
      abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg t.2.1] at hn
    refine hf x (Subtype.ext (smul_right_injective E3 (?_ : (t : ℝ) ≠ 0) ?_))
    · intro h0
      linarith
    · simpa [hn] using h'
  refine ⟨⟨⟨fun a => ⟨‖G a‖⁻¹ • G a, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne a))]
  · exact ((hG.norm.inv₀ fun a => norm_ne_zero_iff.2 (hne a)).smul hG).subtype_mk _
  · exact Subtype.ext (by simp [G])
  · exact Subtype.ext (by simp [G, antipode])

/-- **The square of a map of the two-sphere has a fixed point**. -/
theorem exists_apply_apply_eq (f : C(S2, S2)) : ∃ x, f (f x) = x := by
  by_contra! h
  have hf : ∀ x, f x ≠ x := fun x hx => h x (by rw [hx, hx])
  have h₁ := homotopic_antipode f hf
  have h₂ := homotopic_antipode (f.comp f) h
  have he : antipode.comp antipode = ContinuousMap.id S2 :=
    ContinuousMap.ext fun x => Subtype.ext (neg_neg (x : E3))
  have h₃ : (ContinuousMap.id S2).Homotopic antipode := (he ▸ (h₁.comp h₁)).symm.trans h₂
  refine SphereDegree.not_homotopic_id_of_det_ne_one (LinearIsometryEquiv.neg ℝ) ?_ antipode
    (fun _ => rfl) h₃
  have hm : ((LinearIsometryEquiv.neg ℝ (E := E3)).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      (-1 : ℝ) • LinearMap.id := by
    ext x
    simp
  rw [hm, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

end EquivariantSphere
