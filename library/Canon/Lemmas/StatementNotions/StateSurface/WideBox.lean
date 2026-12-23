/-
Boxes of plane diagrams have charts on a neighbourhood of the closed square.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion

/-!
# Wide charts of boxes

A smooth map of the plane which is one-to-one on the closed square and has non-zero Jacobian there
is a chart on an open neighbourhood of the square.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_wideChart`
-/

open Set Filter Topology Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff

namespace StatementNotions.StateSurfaceGuts

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A smooth map of the plane with non-zero Jacobian has an invertible derivative. -/
theorem exists_hasStrictFDerivAt (hφ : ContDiff ℝ ∞ φ) {w : ℝ × ℝ}
    (hd : planeDet (fderiv ℝ φ w (1, 0)) (fderiv ℝ φ w (0, 1)) ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasStrictFDerivAt φ (A : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) w := by
  have hinj : Function.Injective (fderiv ℝ φ w : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, map_smul] at hv
    have c0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hv
    have c1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      ContinuousLinearMap.coe_coe] at c0 c1
    unfold planeDet at hd
    have m1 : v.1 * (fderiv ℝ φ w (1, 0) 0 * fderiv ℝ φ w (0, 1) 1 -
        fderiv ℝ φ w (1, 0) 1 * fderiv ℝ φ w (0, 1) 0) = 0 := by
      linear_combination fderiv ℝ φ w (0, 1) 1 * c0 - fderiv ℝ φ w (0, 1) 0 * c1
    have m2 : v.2 * (fderiv ℝ φ w (1, 0) 0 * fderiv ℝ φ w (0, 1) 1 -
        fderiv ℝ φ w (1, 0) 1 * fderiv ℝ φ w (0, 1) 0) = 0 := by
      linear_combination fderiv ℝ φ w (1, 0) 0 * c1 - fderiv ℝ φ w (1, 0) 1 * c0
    exact Prod.ext ((mul_eq_zero.1 m1).resolve_right hd) ((mul_eq_zero.1 m2).resolve_right hd)
  let A := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ φ w : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hinj (by simp)).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  have hA : (A : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = fderiv ℝ φ w :=
    ContinuousLinearMap.ext fun v => rfl
  rw [hA]
  exact hφ.contDiffAt.hasStrictFDerivAt (by simp)

/-- **A wide chart of a box.** -/
theorem exists_wideChart (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) ≠ 0)
    {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O) (hsub : φ '' square ⊆ O) :
    ∃ B : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)),
      square ⊆ B.source ∧ ⇑B = φ ∧ B.target ⊆ O := by
  obtain ⟨T, hT, hTi⟩ := hinj.exists_mem_nhdsSet (isCompact_Icc.prod isCompact_Icc)
    (fun p _ => hφ.continuous.continuousAt) fun p hp => by
      obtain ⟨A, hA⟩ := exists_hasStrictFDerivAt hφ (hdet p hp)
      exact ⟨_, (hA.toOpenPartialHomeomorph φ).open_source.mem_nhds
        hA.mem_toOpenPartialHomeomorph_source, (hA.toOpenPartialHomeomorph φ).injOn⟩
  obtain ⟨U, hUo, hU, hUT⟩ := mem_nhdsSet_iff_exists.1 hT
  have hVo : IsOpen (U ∩ φ ⁻¹' O) := hUo.inter (hO.preimage hφ.continuous)
  have hVi : InjOn φ (U ∩ φ ⁻¹' O) := hTi.mono (inter_subset_left.trans hUT)
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hVi.toPartialEquiv φ _)
    hφ.continuous.continuousOn (fun W hW => ?_) hVo, fun p hp => ⟨hU hp, hsub ⟨p, hp, rfl⟩⟩, rfl,
    ?_⟩
  · show IsOpen ((fun p => φ (Subtype.val p)) '' W)
    rw [← image_image]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) (hVo.isOpenMap_subtype_val W hW)
      hφ.continuous.continuousOn (hVi.mono (Subtype.coe_image_subset _ W))
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.2

end StatementNotions.StateSurfaceGuts
