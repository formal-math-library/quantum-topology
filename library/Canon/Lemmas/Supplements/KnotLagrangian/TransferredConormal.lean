/-
The shifted conormal of a knot, viewed in the resolved conifold.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.SegmentLagrangian

/-!
# The shifted conormal in the resolved conifold

The conifold transition takes the shifted conormal of a knot to a solid torus of the resolved
conifold.  When this is a Lagrangian for the Kähler form there, it is a Lagrangian of the knot, and
no deformation is needed.

## Main results

* `Supplements.isConormalDeformation_const_iff`
* `Supplements.isConormalDeformation_const`: a criterion for the forms `coneForm + c κ`.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real SkeinCount
open scoped ContDiff

namespace Supplements

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
  {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- A shifted conormal is a properly embedded solid torus that avoids the sphere, and a Lagrangian
of the cotangent bundle. -/
theorem isShiftedConormal_facts (h : IsShiftedConormal γ j) :
    IsProperSolidTorus j ∧ (∀ x, j x ∈ cotangentSphere ∧ (j x).2 ≠ 0) ∧
      IsLagrangianImmersion cotangentSphereTangent canonicalForm j := by
  obtain ⟨T, N, N', c, hc, hF, -, rfl⟩ := h.exists_isKnotFrame
  refine ⟨hF.displacedTorus_isProperSolidTorus c, fun x => ⟨⟨(hF.inner_table x.1).1,
    (hF.inner_combination x.1 c x.2.re x.2.im).1⟩, fun h0 => ?_⟩,
    hF.displacedTorus_isLagrangianImmersion c⟩
  have h := hF.norm_sq_displacedTorus_snd c x
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  nlinarith [sq_nonneg ‖x.2‖]

/-- **The shifted conormal, viewed in the resolved conifold**: the constant family of tori is a
deformation of the shifted conormal for exactly the Kähler forms for which the conifold transition
takes the shifted conormal itself to a Lagrangian. -/
theorem isConormalDeformation_const_iff (hη : IsKahlerForm η) (hj : IsShiftedConormal γ j) :
    IsConormalDeformation η γ 1 (fun _ => 0) (fun _ => j) ↔
      IsLagrangianImmersion resolvedConifoldTangent η fun x => conifoldMap (j x) := by
  obtain ⟨h1, h2, h3⟩ := isShiftedConormal_facts hj
  refine ⟨fun h => isLagrangianImmersion_conifoldMap hη
    (by simpa using h.isLagrangianImmersion 1 (by simp)) h2, fun h => ⟨one_pos,
      h1.1.comp contDiff_snd, hj, fun _ _ => h1, fun _ _ => h2, fun u hu =>
        isLagrangianImmersion_segment hη hu h1.1 h2 (fun x => (h3.2 x).1) fun x a b => ?_,
      fun k u _ θ φ s _ => ?_⟩⟩
  · have h4 := h3.isotropic x a b
    have h5 := h.isotropic x a b
    rw [fderiv_conifoldMap_comp h1.1 h2] at h5
    have h6 : conifoldDiscrepancy η (j x) ![fderiv ℝ j x a, fderiv ℝ j x b] = 0 := by
      rw [conifoldDiscrepancy_tangent _ (h2 x).1 (h2 x).2 (fderiv_mem_tangent h1.1 h2 x a)
        (fderiv_mem_tangent h1.1 h2 x b), h4, sub_zero]
      exact h5
    simp [h4, h6]
  · have h4 : (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
        (j (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
          j (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) = 0 := by
      funext x
      simp [liouvilleFlow]
    rw [h4]
    simp

/-- The shifted conormal needs no deformation for a Kähler form `coneForm + c κ` if `κ` vanishes on
it in the resolved conifold. -/
theorem isConormalDeformation_const {κ : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {c : ℝ}
    (hη : IsKahlerForm fun x => coneForm + c • κ x) (hj : IsShiftedConormal γ j)
    (h : ∀ x a b, κ (conifoldMap (j x)) ![fderiv ℝ (fun y => conifoldMap (j y)) x a,
      fderiv ℝ (fun y => conifoldMap (j y)) x b] = 0) :
    IsConormalDeformation (fun x => coneForm + c • κ x) γ 1 (fun _ => 0) fun _ => j := by
  obtain ⟨h1, h2, h3⟩ := isShiftedConormal_facts hj
  refine (isConormalDeformation_const_iff hη hj).2 (isLagrangianImmersion_resolvedConifold hη
    (contDiff_conifoldMap_comp h1.1 h2) (fun x => (conifoldMap_mem (h2 x).1 (h2 x).2).1)
    (fun x => injective_fderiv_conifoldMap_comp h1.1 h2 (h3.2 x).1) fun x a b => ?_)
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, h, smul_zero,
    add_zero, fderiv_conifoldMap_comp h1.1 h2]
  exact (coneForm_conifoldMap _ _ _ (h2 x).1 (h2 x).2 (fderiv_mem_tangent h1.1 h2 x a)
    (fderiv_mem_tangent h1.1 h2 x b)).trans (h3.isotropic x a b)

end Supplements
