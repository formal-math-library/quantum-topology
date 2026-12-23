import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Translation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation

/-!
# Polar coordinates of a tube

A point of the flat torus and a distance give a point of the open solid torus: the first coordinate
is the angle about the core, the second the angle along it. Away from distance zero these are
coordinates, in which an oriented tube preserves the product orientation, the torus first.

## Main definitions

* `Canon.tubePolar`

## Main results

* `Canon.IsOrientedTube.preservesOrientationAt_tubePolar`
-/

noncomputable section

open Module Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open Canon.Manifold (halfLineCoord halfLineMk)
open FlatTorus (quot)
open TorusTranslation (PlaneLine)

/-- Polar coordinates in the solid torus: meridian angle, longitude angle and distance. -/
def tubePolar (q : FlatTorus.Space 2 × EuclideanHalfSpace 1) : Circle × ℂ :=
  (AddCircle.toCircle (q.1 1), halfLineCoord q.2 • (AddCircle.toCircle (q.1 0) : ℂ))

@[simp] theorem norm_tubePolar_snd (q : FlatTorus.Space 2 × EuclideanHalfSpace 1) :
    ‖(tubePolar q).2‖ = halfLineCoord q.2 := by
  simp [tubePolar, Circle.norm_coe, abs_of_nonneg (Manifold.halfLineCoord_nonneg q.2)]

theorem tubePolar_snd_ne_zero {q : FlatTorus.Space 2 × EuclideanHalfSpace 1}
    (hq : 0 < halfLineCoord q.2) : (tubePolar q).2 ≠ 0 := fun h => by
  have := norm_tubePolar_snd q
  simp [h] at this
  linarith

/-- Away from distance zero the coordinates determine the point. -/
theorem injOn_tubePolar :
    InjOn tubePolar {q : FlatTorus.Space 2 × EuclideanHalfSpace 1 | 0 < halfLineCoord q.2} := by
  intro p hp q hq h
  have hn : halfLineCoord p.2 = halfLineCoord q.2 := by
    rw [← norm_tubePolar_snd, ← norm_tubePolar_snd, h]
  have h1 : (tubePolar p).1 = (tubePolar q).1 := congrArg Prod.fst h
  have h2 : (tubePolar p).2 = (tubePolar q).2 := congrArg Prod.snd h
  simp only [tubePolar, hn] at h1 h2
  have hi := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  refine Prod.ext (funext fun i => ?_) (Manifold.halfLineCoord_injective hn)
  fin_cases i
  · exact hi (Circle.ext
      (smul_right_injective ℂ (ne_of_gt (show 0 < halfLineCoord q.2 from hq)) h2))
  · exact hi h1

/-- Every point off the core has such coordinates. -/
theorem exists_tubePolar_eq {w : Circle × ℂ} (hw : w.2 ≠ 0) :
    ∃ x : FlatTorus.Space 2, tubePolar (x, halfLineMk ‖w.2‖) = w := by
  let u : Circle := ⟨(‖w.2‖ : ℂ)⁻¹ * w.2, mem_sphere_zero_iff_norm.2 (by simp [hw])⟩
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨![e.symm u, e.symm w.1], Prod.ext ?_ ?_⟩
  · show AddCircle.toCircle (e.symm w.1) = w.1
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, e.apply_symm_apply]
  · show halfLineCoord (halfLineMk ‖w.2‖) • (AddCircle.toCircle (e.symm u) : ℂ) = w.2
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, e.apply_symm_apply,
      Manifold.halfLineCoord_mk, max_eq_left (norm_nonneg _), Complex.real_smul]
    show (‖w.2‖ : ℂ) * ((‖w.2‖ : ℂ)⁻¹ * w.2) = w.2
    rw [← mul_assoc, mul_inv_cancel₀ (by simp [hw]), one_mul]

namespace TubePolar

/-- The lift of the coordinates to space. -/
def lift (p : PlaneLine) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * π * p.1 1, p.2 * Real.cos (2 * π * p.1 0), p.2 * Real.sin (2 * π * p.1 0)]

/-- The lift is the polar map in the coordinates of the solid torus. -/
theorem tubePolar_comp_quot (p : PlaneLine) (hp : 0 ≤ p.2) :
    tubePolar (quot p.1, halfLineMk p.2) = solidTorusCoord (lift p) := by
  refine Prod.ext ?_ ?_
  · simp [tubePolar, solidTorusCoord, lift, quot, AddCircle.toCircle_apply_mk]
  · apply Complex.ext <;>
      simp [tubePolar, solidTorusCoord, lift, quot, AddCircle.toCircle_apply_mk,
        max_eq_left hp, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

theorem contDiff_lift : ContDiff ℝ ∞ lift := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [lift] <;> fun_prop

theorem contMDiff_lift : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ lift := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_lift.contMDiff

/-- At a positive distance the differential of the lift preserves orientations. -/
theorem preservesOrientation_fderiv_lift {p : PlaneLine} (hp : 0 < p.2) :
    PreservesOrientation (fderiv ℝ lift p).toLinearMap
      (prodOrientation (euclideanOrientation 2) realOrientation) (euclideanOrientation 3) := by
  set A : PlaneLine ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := TorusTranslation.shear 0 with hA
  set M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (fderiv ℝ lift p).toLinearMap ∘ₗ A.symm.toLinearEquiv.toLinearMap with hM
  have hf : (fderiv ℝ lift p).toLinearMap = M ∘ₗ A.toLinearEquiv.toLinearMap := by
    ext v <;> simp [hM]
  rw [hf]
  refine (Skein.preservesOrientation_plane_line (c := 1) one_pos _ fun x t => ?_).comp ?_
  · simp [hA, TorusTranslation.shear]
  · rw [preservesOrientation_self_iff_det_pos]
    have hd : ∀ (v : PlaneLine) (i : Fin 3),
        fderiv ℝ lift p v i = fderiv ℝ (fun q => lift q i) p v := fun v i => by
      rw [show (fun q => lift q i) = EuclideanSpace.proj (𝕜 := ℝ) i ∘ lift from rfl,
        fderiv_comp p (EuclideanSpace.proj i).differentiableAt
          (contDiff_lift.differentiable (by simp) p), ContinuousLinearMap.fderiv]
      rfl
    have h0 : HasFDerivAt (fun q : PlaneLine => q.1 0)
        ((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)) p :=
      ((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
    have h1 : HasFDerivAt (fun q : PlaneLine => q.1 1)
        ((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)) p :=
      ((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
    have d0 : HasFDerivAt (fun q => lift q 0) _ p := h1.const_mul (2 * π)
    have d1 : HasFDerivAt (fun q => lift q 1) _ p := hasFDerivAt_snd.mul (h0.const_mul (2 * π)).cos
    have d2 : HasFDerivAt (fun q => lift q 2) _ p := hasFDerivAt_snd.mul (h0.const_mul (2 * π)).sin
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hM, hA, hd, d0.fderiv, d1.fderiv, d2.fderiv,
      TorusTranslation.shear]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * p.1 0), Real.pi_pos, hp,
      mul_pos (mul_pos Real.pi_pos Real.pi_pos) hp]

theorem mfderiv_lift (p : PlaneLine) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) lift p = fderiv ℝ lift p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]

/-- At a positive distance the lift is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lift {p : PlaneLine} (hp : 0 < p.2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ lift p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint univ_mem contMDiff_lift.contMDiffOn ?_
  rw [mfderiv_lift]
  exact (preservesOrientation_fderiv_lift hp).bijective

/-- The charts by which the coordinates are read. -/
def chartMap : PlaneLine → FlatTorus.Space 2 × EuclideanHalfSpace 1 := Prod.map quot halfLineMk

theorem isLocalDiffeomorphAt_chartMap {p : PlaneLine} (hp : 0 < p.2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞ chartMap p :=
  (TorusTranslation.isLocalDiffeomorph_quot p.1).prodMap
    (Manifold.isLocalDiffeomorphAt_halfLineMk hp)

theorem preservesOrientationAt_chartMap {p : PlaneLine} (hp : 0 < p.2) :
    PreservesOrientationAt ((standardOrientation 2).prod ManifoldOrientation.real)
      ((FlatTorus.orientation 2).prod (ManifoldOrientation.halfSpace 1)) chartMap p := by
  have hm := (Manifold.isLocalDiffeomorphAt_halfLineMk (n := ∞) hp).mdifferentiableAt (by simp)
  have hd : differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) chartMap p =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
        (differential 𝓘(ℝ) (𝓡∂ 1) halfLineMk p.2) := by
    have h := (FlatTorus.hasMFDerivAt_quot p.1).mfderiv
    rw [differential, differential, ← h]
    exact ((FlatTorus.hasMFDerivAt_quot p.1).mdifferentiableAt.hasMFDerivAt.prodMap
      hm.hasMFDerivAt).mfderiv
  have hl : PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.halfSpace 1)
      halfLineMk p.2 := by
    refine PreservesOrientationAt.of_comp_left
      (isOrientationPreserving_halfLineCoord (halfLineMk p.2)) ?_
      (Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero) hm
    refine ((preservesOrientationAt_line_of_deriv_pos (g := id) (x := p.2) (by simp))).congr ?_
    filter_upwards [Ioi_mem_nhds hp] with s hs
    simp [(mem_Ioi.1 hs).le]
  show PreservesOrientation _ _ _
  rw [hd]
  exact (preservesOrientation_id (euclideanOrientation 2)).prodMap hl

theorem exists_chartMap_eq (q : FlatTorus.Space 2 × EuclideanHalfSpace 1) :
    ∃ p : PlaneLine, p.2 = halfLineCoord q.2 ∧ chartMap p = q :=
  ⟨(FlatTorus.lift q.1, halfLineCoord q.2), rfl,
    Prod.ext (FlatTorus.quot_lift q.1) (Manifold.halfLineMk_coord q.2)⟩

theorem tubePolar_comp_chartMap {p : PlaneLine} (hp : 0 < p.2) :
    tubePolar ∘ chartMap =ᶠ[𝓝 p] solidTorusCoord ∘ lift := by
  filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hp] with v hv
  exact tubePolar_comp_quot v (le_of_lt hv)

end TubePolar

open TubePolar in
/-- Away from distance zero the polar map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubePolar {q : FlatTorus.Space 2 × EuclideanHalfSpace 1}
    (hq : 0 < halfLineCoord q.2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ tubePolar q := by
  obtain ⟨p, hp, rfl⟩ := exists_chartMap_eq q
  rw [← hp] at hq
  refine (isLocalDiffeomorphAt_chartMap hq).of_comp_right ?_
  exact ((isLocalDiffeomorphAt_lift hq).comp _ _
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord _)).congr_of_eventuallyEq
      (tubePolar_comp_chartMap hq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {K : Set M} {τ : Circle × ℂ → M}

open TubePolar in
/-- In polar coordinates an oriented tube preserves the orientation of the torus times the
half-line. -/
theorem IsOrientedTube.preservesOrientationAt_tubePolar (hτ : IsOrientedTube o K τ)
    {q : FlatTorus.Space 2 × EuclideanHalfSpace 1} (hq : 0 < halfLineCoord q.2) :
    PreservesOrientationAt ((FlatTorus.orientation 2).prod (ManifoldOrientation.halfSpace 1)) o
      (τ ∘ tubePolar) q := by
  obtain ⟨p, hp, rfl⟩ := exists_chartMap_eq q
  rw [← hp] at hq
  have hlift : PreservesOrientationAt ((standardOrientation 2).prod ManifoldOrientation.real)
      (standardOrientation 3) lift p := by
    show PreservesOrientation _ _ _
    rw [differential, mfderiv_lift]
    exact preservesOrientation_fderiv_lift hq
  refine PreservesOrientationAt.of_comp_right (preservesOrientationAt_chartMap hq) ?_
    (((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _
      ((isLocalDiffeomorphAt_tubePolar
        (by simpa [chartMap, hq.le] using hq)).mdifferentiableAt (by simp)))
    ((isLocalDiffeomorphAt_chartMap hq).mdifferentiableAt (by simp))
  refine ((hτ.preservesOrientationAt_coord _).comp hlift (hτ.mdifferentiableAt_coord _)
    (contMDiff_lift.mdifferentiableAt (by simp))).congr ?_
  filter_upwards [tubePolar_comp_chartMap hq] with v hv
  exact congrArg τ hv

end Canon

end
