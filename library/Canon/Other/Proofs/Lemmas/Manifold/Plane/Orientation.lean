import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Planar.Domain

/-!
# Orientations of collars in the plane

Whether a local diffeomorphism `Circle × ℝ → ℂ` preserves the orientation in which the
counter-clockwise circle comes first and the line second is decided by the sign of one Jacobian
determinant, as the cylinder is connected. A planar domain is oriented as a part of the plane, and
the sign then decides for its collars.
-/

open scoped Manifold Topology ContDiff
open Function Set Module

noncomputable section

namespace Canon.Manifold

open TQFT

/-- The orientation of the complex plane by the frame `(1, i)`, as a manifold. -/
abbrev planeOrientation : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ :=
  ManifoldOrientation.ofVectorSpace
    ((Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

variable {g : Circle × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ}

/-- The Jacobian determinant of a linear map `ℝ² → ℂ`. -/
def planeJacobian (L : ℝ × ℝ →L[ℝ] ℂ) : ℝ :=
  (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re

theorem preservesOrientationAt_comp_exp
    (hd : HasFDerivAt (fun q : ℝ × ℝ ↦ g (Circle.exp q.1, q.2)) L (0, 0))
    (hL : Bijective L) :
    (0 < planeJacobian L → PreservesOrientationAt
      (ManifoldOrientation.real.prod ManifoldOrientation.real) planeOrientation
      (g ∘ Prod.map Circle.exp id) (0, 0)) ∧
    (planeJacobian L < 0 → PreservesOrientationAt
      (ManifoldOrientation.real.prod ManifoldOrientation.real) (-planeOrientation)
      (g ∘ Prod.map Circle.exp id) (0, 0)) := by
  have hd' : differential (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (g ∘ Prod.map Circle.exp id) (0, 0) = L := by
    rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact hd.fderiv
  have h1 : IsPositiveFrame (ManifoldOrientation.real.orient (0 : ℝ)) fun _ ↦ (1 : ℝ) := by
    have h := isPositiveFrame_orientation_self
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
    simpa [ManifoldOrientation.real, realOrientation, ManifoldOrientation.ofVectorSpace,
      Function.comp_def] using h
  have hv : IsPositiveFrame ((ManifoldOrientation.real.prod ManifoldOrientation.real).orient
      ((0 : ℝ), (0 : ℝ))) (prodFrame (fun _ ↦ (1 : ℝ)) fun _ ↦ (1 : ℝ)) := by
    rw [ManifoldOrientation.prod_orient, isPositiveFrame_prodOrientation_iff]
    exact .inl ⟨h1, h1⟩
  have hfr : finrank ℝ ℂ = finrank ℝ (ℝ × ℝ) := by
    rw [Complex.finrank_real_complex, finrank_prod, finrank_self]
  have hdet : (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).det
      (frameMap (L.toLinearMap) hfr (prodFrame (fun _ ↦ (1 : ℝ)) fun _ ↦ (1 : ℝ))) =
      planeJacobian L := by
    rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    simp [planeJacobian, Basis.toMatrix_apply, frameMap, prodFrame, prodFrameEquiv,
      Complex.coe_basisOneI_repr, finSumFinEquiv, Fin.addCases]
    ring
  constructor <;> intro hs <;> show PreservesOrientation (differential _ _ _ _).toLinearMap _ _ <;>
    rw [hd'] <;> refine preservesOrientation_of_isPositiveFrame hL hv hfr ?_
  · exact (Basis.isPositiveFrame_orientation _).2 (hdet.symm ▸ hs)
  · exact (isPositiveFrame_neg_rayOfNeZero _).2 (hdet.symm ▸ hs)

theorem preservesOrientationAt_of_comp_exp (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ g)
    {o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ}
    (h₀ : PreservesOrientationAt (ManifoldOrientation.real.prod ManifoldOrientation.real) o
      (g ∘ Prod.map Circle.exp id) (0, 0)) :
    IsOrientationPreserving (circleOrientation.prod ManifoldOrientation.real) o g := by
  have hexp : MDifferentiable 𝓘(ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  have hpm : IsOrientationPreserving (ManifoldOrientation.real.prod ManifoldOrientation.real)
      (circleOrientation.prod ManifoldOrientation.real) (Prod.map Circle.exp id) :=
    isOrientationPreserving_circleExp.prodMap (isOrientationPreserving_id _) hexp
      mdifferentiable_id
  have h₁ := PreservesOrientationAt.of_comp_right (f := Prod.map Circle.exp id) (g := g)
    (hpm (0, 0)) h₀ ((hg _).mdifferentiableAt (by simp))
    ((hexp _).prodMap mdifferentiableAt_id)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact fun q ↦ h₁.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (hg y).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    (fun y _ ↦ bijective_differential (hg y) (by simp)) (mem_univ _) (mem_univ q)

theorem bijective_of_planeJacobian_ne_zero (h : planeJacobian L ≠ 0) : Bijective L := by
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
    have hL : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hL] at hv
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp at hre him
    unfold planeJacobian at h
    have h₁ : v.1 * ((L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re) = 0 := by
      linear_combination (L (0, 1)).im * hre - (L (0, 1)).re * him
    have h₂ : v.2 * ((L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re) = 0 := by
      linear_combination (L (1, 0)).re * him - (L (1, 0)).im * hre
    exact Prod.ext ((mul_eq_zero.1 h₁).resolve_right h) ((mul_eq_zero.1 h₂).resolve_right h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- A collar in the plane with positive Jacobian determinant preserves orientations. -/
theorem isOrientationPreserving_of_planeJacobian_pos
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ g)
    (hd : HasFDerivAt (fun q : ℝ × ℝ ↦ g (Circle.exp q.1, q.2)) L (0, 0))
    (h : 0 < planeJacobian L) :
    IsOrientationPreserving (circleOrientation.prod ManifoldOrientation.real) planeOrientation g :=
  preservesOrientationAt_of_comp_exp hg
    ((preservesOrientationAt_comp_exp hd (bijective_of_planeJacobian_ne_zero h.ne')).1 h)

/-- A collar in the plane with negative Jacobian determinant reverses orientations. -/
theorem isOrientationReversing_of_planeJacobian_neg
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ g)
    (hd : HasFDerivAt (fun q : ℝ × ℝ ↦ g (Circle.exp q.1, q.2)) L (0, 0))
    (h : planeJacobian L < 0) :
    IsOrientationReversing (circleOrientation.prod ManifoldOrientation.real) planeOrientation g :=
  preservesOrientationAt_of_comp_exp hg
    ((preservesOrientationAt_comp_exp hd (bijective_of_planeJacobian_ne_zero h.ne)).2 h)

namespace PlanarDomain

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T]
  [IsManifold (𝓡 1) ∞ T] (D : PlanarDomain T)

/-- A planar domain oriented as a part of the plane. -/
def orientation : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) D.Surface :=
  planeOrientation.comap D.val (D.contMDiff_val.of_le (WithTop.coe_le_coe.2 le_top))
    D.bijective_differential_val

theorem isOrientationPreserving_val :
    IsOrientationPreserving D.orientation planeOrientation D.val :=
  ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

/-- A collar of a planar domain compares orientations as its extension to the plane does. -/
theorem isOrientationPreserving_collar_comp {ι : Circle → T}
    (hι : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ι)
    {oS : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) D.Surface}
    {o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ} (hv : IsOrientationPreserving oS o D.val)
    (h : IsOrientationPreserving (circleOrientation.prod ManifoldOrientation.real) o
      (D.collarMap ∘ Prod.map ι id)) :
    IsOrientationPreserving (circleOrientation.prod (ManifoldOrientation.halfSpace 1)) oS
      (D.collar ∘ Prod.map ι id) := fun p ↦ by
  have hid : MDifferentiable (𝓡 1) (𝓡 1) (id : Circle → Circle) := mdifferentiable_id
  have hco : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) halfLineCoord :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiable one_ne_zero
  have hι' : MDifferentiable (𝓡 1) (𝓡 1) ι := hι.mdifferentiable (by simp)
  have h' := (h.comp ((isOrientationPreserving_id circleOrientation).prodMap
      isOrientationPreserving_halfLineCoord hid hco)
    ((D.isLocalDiffeomorph_collarMap.mdifferentiable (by simp)).comp
      (hι'.prodMap mdifferentiable_id)) (hid.prodMap hco)) p
  exact PreservesOrientationAt.of_comp_left (f := D.collar ∘ Prod.map ι id) (g := D.val)
    (hv _) h' ((D.contMDiff_val _).mdifferentiableAt (by simp))
    (((D.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp)).comp p
      ((hι' _).prodMap mdifferentiableAt_id))

end PlanarDomain

end Canon.Manifold
