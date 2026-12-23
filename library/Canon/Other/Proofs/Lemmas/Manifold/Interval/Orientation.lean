import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Orientations of the half-line and the unit interval

Maps of the line with positive derivative preserve its orientation; the coordinate of the
half-line and the collar of the interval preserve orientations, the reflection of the interval
reverses them.
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff Topology

namespace Canon

open Canon.Manifold in
theorem differential_halfLineCoord (z : EuclideanHalfSpace 1) :
    differential (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord z = EuclideanSpace.proj (0 : Fin 1) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasMFDerivAt.comp z
    ((𝓡∂ 1).hasMFDerivAt (x := z))
  exact h.mfderiv

/-- A map of the line with positive derivative preserves orientation. -/
theorem preservesOrientationAt_line_of_deriv_pos {g : ℝ → ℝ} {x : ℝ} (h : 0 < deriv g x) :
    PreservesOrientationAt ManifoldOrientation.real ManifoldOrientation.real g x := by
  show PreservesOrientation _ (ManifoldOrientation.real.orient x)
    (ManifoldOrientation.real.orient x)
  rw [preservesOrientation_self_iff_det_pos]
  show 0 < LinearMap.det (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x).toLinearMap
  rw [differential, mfderiv_eq_fderiv, LinearMap.det_ring, ContinuousLinearMap.coe_coe]
  exact h

/-- A map of the line with negative derivative reverses orientation. -/
theorem preservesOrientationAt_line_of_deriv_neg {g : ℝ → ℝ} {x : ℝ} (h : deriv g x < 0) :
    PreservesOrientationAt ManifoldOrientation.real (-ManifoldOrientation.real) g x := by
  refine (preservesOrientationAt_or_neg ?_).resolve_left fun hcon => ?_
  · have hne : (fderiv ℝ g x) 1 ≠ 0 := h.ne
    rw [differential, mfderiv_eq_fderiv]
    refine ⟨fun a b hab => ?_, fun r => ⟨r / (fderiv ℝ g x) 1, ?_⟩⟩
    · rw [← mul_one a, ← mul_one b, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul] at hab
      exact smul_left_injective ℝ hne hab
    · rw [← mul_one (r / _), ← smul_eq_mul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  · have hcon' : PreservesOrientation _ (ManifoldOrientation.real.orient x)
      (ManifoldOrientation.real.orient x) :=
      hcon
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      LinearMap.det_ring] at hcon'
    exact lt_asymm h (hcon'.trans_eq rfl)

theorem isOrientationPreserving_halfLineCoord :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1) ManifoldOrientation.real
      Manifold.halfLineCoord := fun z => by
  rw [differential_halfLineCoord]
  show PreservesOrientation _ (euclideanOrientation 1) realOrientation
  have h : finrank ℝ ℝ = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  rw [euclideanOrientation, realOrientation, Basis.orientation, Basis.orientation,
    preservesOrientation_rayOfNeZero_iff _ _ h
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)), Basis.det_self, one_mul]
  have hv : frameMap (EuclideanSpace.proj (0 : Fin 1)).toLinearMap h
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)) =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)) := by
    funext i
    have hi : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim j 0
    simp [frameMap, hi]
  rw [hv, Basis.det_self]
  exact one_pos

theorem isOrientationPreserving_intervalVal :
    IsOrientationPreserving (ManifoldOrientation.Icc 0 1) ManifoldOrientation.real Subtype.val :=
  ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

/-- The collar of the left end of the interval preserves orientation. -/
theorem isOrientationPreserving_intervalCollar :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1)
      (ManifoldOrientation.Icc 0 1) Manifold.intervalCollar :=
  fun z => by
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Manifold.collarProfile
        (Manifold.halfLineCoord z) :=
      (Manifold.differentiable_collarProfile _).mdifferentiableAt
    refine PreservesOrientationAt.of_comp_left (isOrientationPreserving_intervalVal _)
      ((preservesOrientationAt_line_of_deriv_pos (Manifold.deriv_collarProfile_pos _)).comp
        (isOrientationPreserving_halfLineCoord z) hc
        (Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero))
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
      (Manifold.contMDiff_intervalCollar.mdifferentiableAt (by simp))

/-- The reflection of the interval reverses orientation. -/
theorem isOrientationReversing_intervalFlip :
    IsOrientationReversing (ManifoldOrientation.Icc 0 1)
      (ManifoldOrientation.Icc 0 1) Manifold.intervalFlip :=
  fun t => by
    refine preservesOrientationAt_neg_left_iff.1 (PreservesOrientationAt.of_comp_left
      (isOrientationPreserving_intervalVal _) ?_
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
      (Manifold.intervalFlip.mdifferentiable (by simp) t))
    refine preservesOrientationAt_neg_left_iff.2 ?_
    have hd : deriv (fun r : ℝ => 1 - r) t < 0 := by simp
    exact (preservesOrientationAt_line_of_deriv_neg hd).comp
      (isOrientationPreserving_intervalVal t)
      ((differentiableAt_id.const_sub 1).mdifferentiableAt)
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)

end Canon
