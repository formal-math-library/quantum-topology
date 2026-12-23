/-
Degrees for all frames and fields of two model classes.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.SphereCircleVolume
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.Manifold.TorusSlab
import Canon.Lemmas.SeibergWitten.HalfChernIndependence

/-!
# Degrees of the radial and the pillowcase class

Whatever positive frame and smooth field of the class are used, the degree with the projection
to the circle of `S² × S¹` is one for the radial class, and that with a character of the
three-torus is twice its third frequency for the pillowcase class.
-/

open scoped Manifold ContDiff Real
open Set Manifold Module AlgebraicTopology

noncomputable section

namespace MonopoleFloer

section Radial

open HeegaardFloer

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The degree of the radial class on the sphere is one. -/
theorem degree_radialClass
    {e : Fin 3 → (x : SphereCircleModel.Space) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        SphereCircleModel.orientation.toFun x)
    {u : (x : SphereCircleModel.Space) → TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hs : Manifold.VectorFieldClass.mk u hu = SphereCircleModel.radialClass)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) SphereCircleModel.Space))) :
    SeibergWitten.IsTuraevClass.degree SphereCircleModel.orientation he
      (SphereCircleModel.circlePow 1) u = 1 := by
  borelize SphereCircleModel.Space
  have : LocallyConnectedSpace SphereCircleModel.Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have h1 : ∀ p, ‖SphereCircleModel.circlePow 1 p‖ = 1 := fun _ => Circle.norm_coe _
  have h := FloerAnalysis.SpinAdmissible.degree_circlePow_radialField 1
  unfold SeibergWitten.IsTuraevClass.degree at h ⊢
  rw [SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous _ he ho
      (SphereCircleModel.contMDiff_circlePow 1) h1 hus hu.2.1
      SphereCircleModel.contMDiff_radialField SphereCircleModel.radialField_ne_zero
      (Quotient.exact hs),
    SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames _ he ho
      SphereCircleModel.isLocalFrameOn_frame (fun _ => rfl)
      (SphereCircleModel.contMDiff_circlePow 1) h1
      SphereCircleModel.contMDiff_radialField SphereCircleModel.radialField_ne_zero, h]
  norm_num

end Radial

open Manifold.FlatTorus

/-- The degree of the pillowcase class with a character is twice its third frequency. -/
theorem degree_pillowClass {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (orientation 3).toFun x)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hs : Manifold.VectorFieldClass.mk u hu = pillowClass)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (n : Fin 3 → ℤ) :
    SeibergWitten.IsTuraevClass.degree (orientation 3) he (torusPhase n) u = 2 * n 2 := by
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase n) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  obtain ⟨α, hα⟩ := exists_isWindingHom hθ.continuous (norm_torusPhase n)
  rw [degree_eq_two_mul_windingHom he ho hθ (norm_torusPhase n) hus hu.2.1 (Quotient.exact hs) hα]
  let φ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun t => n 2 * (t : Fin 2 → ℝ) 1,
      continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hφ : ∀ t, torusPhase n (coordSimplex 2 0 t) =
      Complex.exp (2 * Real.pi * φ t * Complex.I) := fun t => by
    show torusPhase n (proj (0 + (t : Fin 2 → ℝ) 1 • EuclideanSpace.single 2 (1 : ℝ))) = _
    rw [torusPhase_proj]
    refine congrArg Complex.exp ?_
    simp [Fin.sum_univ_three, φ]
    ring
  rw [hα.2.2 _ φ (coordSimplex_vertex 2 0) hφ]
  simp [φ, stdSimplex.vertex]

end MonopoleFloer
