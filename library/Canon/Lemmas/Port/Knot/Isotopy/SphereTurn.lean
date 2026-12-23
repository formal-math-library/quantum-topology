import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Turns of the three-sphere

The three-sphere is the group of unit quaternions, so the left translations are linear maps
isotopic to the identity, and one of them takes any given point to the north pole.

## Main results

* `Port.exists_linear_areIsotopic_apply_eq`
-/

noncomputable section

open Metric
open scoped Quaternion unitInterval

namespace Port

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A point of the sphere goes to any other by a linear map of the sphere that is isotopic to the
identity. -/
theorem exists_linear_areIsotopic_apply_eq (x y : SphereThree) :
    ∃ (R : E4 ≃L[ℝ] E4) (h : SphereThree ≃ₜ SphereThree),
      AreIsotopic (Homeomorph.refl SphereThree) h ∧ (∀ q, (h q).1 = R q.1) ∧ h x = y := by
  let e := Quaternion.linearIsometryEquivTuple
  have hx : ‖e.symm x.1‖ = 1 := by simp
  set q := e.symm y.1 * (e.symm x.1)⁻¹ with hq
  have hq1 : ‖q‖ = 1 := by simp [hq]
  obtain ⟨γ⟩ := (isPathConnected_sphere (E := ℍ) (by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num) 0 zero_le_one).joinedIn
      1 (by simp) q (by simpa using hq1) |>.joined_subtype
  have hγ : ∀ t, ‖(γ t).1‖ = 1 := fun t => mem_sphere_zero_iff_norm.1 (γ t).2
  have hγ0 : ∀ t, (γ t).1 ≠ 0 := fun t h => by simpa [h] using hγ t
  let E : I × SphereThree ≃ I × SphereThree :=
    { toFun := fun p => (p.1, ⟨e ((γ p.1).1 * e.symm p.2.1), by simp [hγ]⟩)
      invFun := fun p => (p.1, ⟨e ((γ p.1).1⁻¹ * e.symm p.2.1), by simp [hγ]⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (by simp [hγ0]))
      right_inv := fun p => Prod.ext rfl (Subtype.ext (by simp [hγ0])) }
  have hc : Continuous E := continuous_fst.prodMk (Continuous.subtype_mk (e.continuous.comp
    ((continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).mul
      (e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)))) _)
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq1
  let L : ℍ ≃ₗ[ℝ] ℍ := LinearEquiv.ofLinearMap (LinearMap.mulLeft ℝ q) (LinearMap.mulLeft ℝ q⁻¹)
    (LinearMap.ext fun z => by simp [hq0]) (LinearMap.ext fun z => by simp [hq0])
  let R : E4 ≃L[ℝ] E4 :=
    (e.symm.toLinearEquiv.trans (L.trans e.toLinearEquiv)).toContinuousLinearEquiv
  have hR : ∀ z, R z = e (q * e.symm z) := fun z => rfl
  have hn : ∀ z : E4, ‖R z‖ = ‖z‖ := fun z => by simp [hR, hq1]
  let h : SphereThree ≃ₜ SphereThree := R.toHomeomorph.subtype fun z => by simp [hn]
  refine ⟨R, h, ⟨hc.homeoOfEquivCompactToT2, fun p => rfl, fun z => ?_, fun z => ?_⟩,
    fun _ => rfl, ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    show e ((γ 0).1 * e.symm z.1) = z.1
    simp
  · refine Prod.ext rfl (Subtype.ext ?_)
    show e ((γ 1).1 * e.symm z.1) = R z.1
    simp [hR]
  · refine Subtype.ext ?_
    show R x.1 = y.1
    rw [hR, hq, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)),
      mul_one, e.apply_symm_apply]

end Port
