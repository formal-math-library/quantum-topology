/-
Orientation of fibred solid tori in the 3-sphere, from the derivative of their parametrisation.
-/
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Manifold.Orientation.Sphere
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Orientation of parametrised solid tori in the 3-sphere

Let a map of the solid torus into the unit sphere of `ℝ⁴` be the restriction of a `C¹` map `F` of
the coordinates `(Re z, Im z, t)` into `ℝ⁴`.  When the position vector followed by the three
partial derivatives at `0` is a positive basis of `ℝ⁴`, the map has local degree one at the point
`(0, 1)` of the core for the standard orientation of the sphere, and not for the reversed one.
-/

open scoped Manifold Topology ContDiff
open Module Set Metric

noncomputable section

namespace Manifold3.SphereTube

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set E4 := Metric.sphere 0 1

/-- The coordinates of a solid torus. -/
private abbrev R3 : Type := Fin 3 → ℝ

variable (T : Metric.closedBall (0 : ℂ) 1 × Circle → S3) {F : R3 → E4}

/-- The image of the point `(0, 1)` of the core. -/
def centre : S3 := T (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1)

/-- The partial derivatives at `0` of a map into `ℝ⁴`, preceded by its value. -/
def frameAt (F : R3 → E4) : Fin 4 → E4 :=
  Fin.cons (F 0) fun i => fderiv ℝ F 0 (Pi.single i 1)

/-- The centre of a tube parametrised by `F` is `F 0`. -/
theorem centre_eq (hF : ∀ y h, (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩,
    Circle.exp (y 2)) : E4) = F y) : (centre T : E4) = F 0 := by
  rw [← hF 0 (by simp)]
  simp [centre]

/-- The chart expression of a `C¹` map into the sphere is differentiable at `0`, and the
derivative of the inclusion carries its derivative to the derivative in `ℝ⁴`. -/
theorem exists_chart_fderiv {F : R3 → E4} (hFd : ContDiff ℝ 1 F) (hFs : ∀ y, F y ∈ S3) :
    ∃ D : R3 →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y => extChartAt (𝓡 3) (Set.codRestrict F _ hFs 0)
        (Set.codRestrict F _ hFs y)) D 0 ∧
      ∀ v : R3, mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (Set.codRestrict F _ hFs 0) (D v) =
        fderiv ℝ F 0 v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hfs : ContMDiff 𝓘(ℝ, R3) (𝓡 3) 1 (Set.codRestrict F _ hFs : R3 → S3) :=
    ContMDiff.codRestrict_sphere hFd.contMDiff hFs
  have hfm := (hfs 0).mdifferentiableAt one_ne_zero
  refine ⟨mfderiv 𝓘(ℝ, R3) (𝓡 3) (Set.codRestrict F _ hFs : R3 → S3) 0, ?_, fun v => ?_⟩
  · have h := hfm.hasMFDerivAt.2
    simp only [modelWithCornersSelf_coe, range_id, writtenInExtChartAt,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe] at h
    rw [id_eq] at h
    exact hasFDerivWithinAt_univ.1 (by exact h)
  · have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4)
        (Set.codRestrict F _ hFs 0) := (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
    have h1 := Manifold.mvfderiv_comp_mfderiv hι hfm
    have h2 : (Subtype.val : S3 → E4) ∘ (Set.codRestrict F _ hFs : R3 → S3) = F := rfl
    rw [h2] at h1
    have h3 := congrArg (fun T : TangentSpace 𝓘(ℝ, R3) (0 : R3) →L[ℝ] E4 => T v) h1
    simp only [mvfderiv, mfderiv_eq_fderiv] at h3
    exact h3.symm

/-- A basis of the tangent space of the sphere at `x` is positive when the position vector
followed by its images in `ℝ⁴` is a positive basis. -/
theorem orientation_eq_sphereOrientation (x : S3) (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (w : Fin 3 → E4) (hw : ∀ i, mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x (e i) = w i)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons (x : E4) w)) :
    (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (Manifold.sphereOrientation 3).toFun x := by
  set e' := e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) with he'
  have hval : Manifold.sphereForm 3 x e' =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons (x : E4) w) := by
    rw [Manifold.sphereForm, AlternatingMap.domDomCongr_apply, AlternatingMap.compLinearMap_apply]
    refine congrArg (fun u => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (x : E4) u)) (funext fun i => ?_)
    exact (congrArg (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x) (by
      rw [he', Function.comp_apply, Basis.reindex_apply, Equiv.symm_apply_apply])).trans (hw i)
  show rayOfNeZero ℝ _ _ = rayOfNeZero ℝ _ _
  rw [ray_eq_iff]
  have h := (Manifold.sphereForm 3 x).eq_smul_basis_det e'
  rw [hval] at h
  rw [h]
  exact SameRay.sameRay_pos_smul_right e'.det hdet

/-- The data of a tube parametrised by a `C¹` map with independent frame: a positive basis of
the tangent space at the centre and the chart expression of the parametrisation, whose
derivative at `0` carries the unit vectors to that basis. -/
theorem exists_chartExpression (hFd : ContDiff ℝ 1 F) (hFs : ∀ y, F y ∈ S3)
    (hF : ∀ y h, (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2)) : E4) = F y)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (frameAt F)) :
    ∃ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (centre T))) (g : R3 → EuclideanSpace ℝ (Fin 3))
      (D : R3 →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (Manifold.sphereOrientation 3).toFun (centre T) ∧
        (∀ y h, g y = extChartAt (𝓡 3) (centre T)
          (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2)))) ∧
        HasFDerivAt g D 0 ∧ (∀ᶠ y in 𝓝 0, ContinuousAt g y) ∧
        ∀ i, D (Pi.single i 1) = e i := by
  obtain ⟨D, hgD, hchain⟩ := exists_chart_fderiv hFd hFs
  have hc : centre T = Set.codRestrict F _ hFs 0 := Subtype.ext (centre_eq T hF)
  rw [hc]
  set c : S3 := Set.codRestrict F _ hFs 0
  have hli : LinearIndependent ℝ (frameAt F) :=
    ((Basis.is_basis_iff_det _).2 (isUnit_iff_ne_zero.2 hdet.ne')).1
  have hli3 : LinearIndependent ℝ fun i : Fin 3 => D (Pi.single i 1) := by
    refine LinearIndependent.of_comp
      (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) c).toLinearMap ?_
    have h1 := hli.comp Fin.succ (Fin.succ_injective 3)
    have h2 : (fun i : Fin 3 => (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) c) (D (Pi.single i 1))) =
        frameAt F ∘ Fin.succ := funext fun i => hchain (Pi.single i 1)
    rw [← h2] at h1
    exact h1
  let e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) c) :=
    basisOfLinearIndependentOfCardEqFinrank hli3 (by
      rw [Fintype.card_fin]
      exact (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have he : ∀ i, e i = D (Pi.single i 1) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli3 _) i
  refine ⟨e, fun y => extChartAt (𝓡 3) c (Set.codRestrict F _ hFs y), D,
    orientation_eq_sphereOrientation c e _ (fun i => by rw [he i]; exact hchain _) hdet,
    fun y h => congrArg _ (Subtype.ext (hF y h).symm), hgD, ?_, fun i => (he i).symm⟩
  have hfc : Continuous (Set.codRestrict F _ hFs : R3 → S3) :=
    hFd.continuous.codRestrict hFs
  have hopen : (Set.codRestrict F _ hFs : R3 → S3) ⁻¹' (extChartAt (𝓡 3) c).source ∈ 𝓝 0 :=
    hfc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source c).mem_nhds
      (mem_extChartAt_source c))
  filter_upwards [eventually_mem_nhds_iff.mpr hopen] with y hy
  exact ((continuousOn_extChartAt c).continuousAt
    ((isOpen_extChartAt_source c).mem_nhds (mem_of_mem_nhds hy :))).comp hfc.continuousAt

/-- Such a map has local degree one for the standard orientation of the sphere. -/
theorem exists_chart_sphereOrientation (hFd : ContDiff ℝ 1 F) (hFs : ∀ y, F y ∈ S3)
    (hF : ∀ y h, (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2)) : E4) = F y)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (frameAt F)) :
    ∃ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (centre T))) (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (Manifold.sphereOrientation 3).toFun (centre T) ∧
        (∀ y h, G y = e.equivFun (extChartAt (𝓡 3) (centre T)
          (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
        IsOrientationPreservingAt G 0 := by
  obtain ⟨e, g, D, he, hg, hgD, hgc, hD⟩ := exists_chartExpression T hFd hFs hF hdet
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (e.equivFun : TangentSpace (𝓡 3) (centre T) →ₗ[ℝ] R3)
  refine ⟨e, fun y => L (g y), he, fun y h => congrArg L (hg y h), ?_⟩
  have hid : L.comp D = ContinuousLinearMap.id ℝ R3 :=
    ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin 3)).ext fun i => by
      show L (D (Pi.basisFun ℝ (Fin 3) i)) = Pi.basisFun ℝ (Fin 3) i
      rw [Pi.basisFun_apply, hD i]
      funext j
      show e.equivFun (e i) j = _
      rw [Basis.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl)
  refine isOrientationPreservingAt_of_hasFDerivAt_id (hid ▸ L.hasFDerivAt.comp 0 hgD) ?_
  filter_upwards [hgc] with y hy
  exact L.continuous.continuousAt.comp hy

/-- Such a map does not have local degree one for the reversed orientation. -/
theorem not_exists_chart_neg_sphereOrientation (hFd : ContDiff ℝ 1 F) (hFs : ∀ y, F y ∈ S3)
    (hF : ∀ y h, (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2)) : E4) = F y)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (frameAt F)) :
    ¬∃ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (centre T))) (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (-Manifold.sphereOrientation 3).toFun (centre T) ∧
        (∀ y h, G y = e.equivFun (extChartAt (𝓡 3) (centre T)
          (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
        IsOrientationPreservingAt G 0 := by
  rintro ⟨b, G, hb, hG, hGpos⟩
  obtain ⟨e, g, D, he, hg, hgD, hgc, hD⟩ := exists_chartExpression T hFd hFs hF hdet
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (b.equivFun : TangentSpace (𝓡 3) (centre T) →ₗ[ℝ] R3)
  have hev : (fun y => L (g y)) =ᶠ[𝓝 0] G := by
    have hcont : ContinuousAt (fun y : R3 => ‖(y 0 : ℂ) + (y 1 : ℂ) * Complex.I‖) 0 := by
      fun_prop
    filter_upwards [hcont.eventually_lt continuousAt_const (show
      ‖(((0 : R3) 0 : ℝ) : ℂ) + (((0 : R3) 1 : ℝ) : ℂ) * Complex.I‖ < 1 by simp)] with y hy
    have h : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr hy.le
    exact (hG y h).symm ▸ congrArg L (hg y h)
  have hLD : HasFDerivAt G (L.comp D) 0 :=
    (L.hasFDerivAt.comp 0 hgD).congr_of_eventuallyEq hev.symm
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hLD ?_ hGpos
  have hmat : LinearMap.toMatrix' ((L.comp D : R3 →L[ℝ] R3) : R3 →ₗ[ℝ] R3) = b.toMatrix e := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]
    show L (D (Pi.single j 1)) i = _
    rw [hD j]
    rfl
  show LinearMap.det ((L.comp D : R3 →L[ℝ] R3) : R3 →ₗ[ℝ] R3) < 0
  rw [← LinearMap.det_toMatrix', hmat, ← Basis.det_apply]
  rcases lt_trichotomy 0 (b.det e) with h | h | h
  · have h1 := congrArg (fun o => Orientation.reindex ℝ (TangentSpace (𝓡 3) (centre T))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) o)
      ((b.orientation_eq_iff_det_pos e).mpr h)
    simp only [← Basis.orientation_reindex, hb, he] at h1
    exact absurd h1.symm (Module.Ray.ne_neg_self _)
  · exact absurd h.symm (b.isUnit_det e).ne_zero
  · exact h

end Manifold3.SphereTube
