/-
The integral over a set of a form of one point through a parametrisation of its support.
-/
import Canon.Lemmas.Gauge.KirkKlassen.CollarIntegral
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold3.KKT.Universality.Contraction

/-!
# The integral of a form of one point through a parametrisation

The integral over a measurable set of a form of top degree of one point, as a sum over charts, is
the integral of its pull-back by any map which parametrises injectively the part of the set where
it does not vanish.  No continuity of the form is needed, only that the pull-back be integrable.

## Main results

* `Jacobi.Diagram.regionSum_one_eq_setIntegral`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

/-- Three-space. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M]

/-- The value, with its sign, of a form of top degree on the image of the standard basis under a
linear map is the absolute value of the determinant times that on the standard basis. -/
theorem frameSign_mul_apply_comp (o : Manifold.Orientation (𝓡 3) M) {f : M → (Fin 3 → 𝔼) → ℝ}
    (hf : ∀ x w, ∀ T : 𝔼 →ₗ[ℝ] 𝔼, f x (fun i => T (w i)) = LinearMap.det T * f x w) (x : M)
    (T : 𝔼 →ₗ[ℝ] 𝔼) :
    Manifold.frameSign (o.toFun x) (fun i => (T (Gauge.collarBasis i) : TangentSpace (𝓡 3) x)) *
        f x (fun i => T (EuclideanSpace.single i 1)) =
      |LinearMap.det T| *
        (Manifold.frameSign (o.toFun x) (fun i => (Gauge.collarBasis i : TangentSpace (𝓡 3) x)) *
          f x (fun i => EuclideanSpace.single i 1)) := by
  rw [hf x _ T]
  by_cases hdet : LinearMap.det T = 0
  · simp [hdet]
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := inferInstanceAs (FiniteDimensional ℝ 𝔼)
  let b : Basis (Fin (finrank ℝ 𝔼)) ℝ (TangentSpace (𝓡 3) x) := Gauge.collarBasis
  have h1 : Manifold.frameSign (o.toFun x)
      (fun i => (T (Gauge.collarBasis i) : TangentSpace (𝓡 3) x)) = SignType.sign (LinearMap.det T) *
        Manifold.frameSign (o.toFun x) (fun i => (Gauge.collarBasis i : TangentSpace (𝓡 3) x)) :=
    Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) b T hdet
  rw [h1]
  calc _ = ((SignType.sign (LinearMap.det T) : ℝ) * LinearMap.det T) *
        (Manifold.frameSign (o.toFun x) (fun i => (Gauge.collarBasis i : TangentSpace (𝓡 3) x)) *
          f x (fun i => EuclideanSpace.single i 1)) := by ring
    _ = _ := by rw [sign_mul_self]

/-- The vectors of the standard basis, indexed by `Fin 3`. -/
theorem collarBasis_cast (i : Fin 3) :
    Gauge.collarBasis (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i) =
      EuclideanSpace.single i (1 : ℝ) := by
  rw [Gauge.collarBasis]
  simp

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ}

omit [T2Space M] in
/-- **The integral of a form of one point over a set through a parametrisation of its
support.** -/
theorem regionSum_one_eq_setIntegral (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source)
    {f : M → (Fin 3 → 𝔼) → ℝ}
    (hf : ∀ x w, ∀ T : 𝔼 →ₗ[ℝ] 𝔼, f x (fun i => T (w i)) = LinearMap.det T * f x w)
    {A : Set M} (hA : MeasurableSet A) {g : 𝔼 → M} {U : Set 𝔼} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, 𝔼) (𝓡 3) g z) (hinj : InjOn g U)
    (hgA : MapsTo g U A) (hzero : ∀ y ∈ A, y ∉ g '' U → f y = 0)
    (hint : IntegrableOn (fun z => Manifold.frameSign (o.toFun (g z))
        (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (Gauge.collarBasis i)) *
      f (g z) (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (EuclideanSpace.single i 1))) U) :
    regionSum o (vertexProduct fun _ : Fin 1 => f) ρ (fun _ => A) =
      ∫ z in U, Manifold.frameSign (o.toFun (g z))
          (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (Gauge.collarBasis i)) *
        f (g z) (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (EuclideanSpace.single i 1)) := by
  set D : M → ℝ := fun x =>
    Manifold.frameSign (o.toFun x) (fun i => (Gauge.collarBasis i : TangentSpace (𝓡 3) x)) *
      f x (fun i => EuclideanSpace.single i 1) with hD
  set J : 𝔼 → ℝ := fun z => |(mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z : 𝔼 →L[ℝ] 𝔼).det| * D (g z) with hJ
  have hJeq : EqOn (fun z => Manifold.frameSign (o.toFun (g z))
        (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (Gauge.collarBasis i)) *
      f (g z) (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (EuclideanSpace.single i 1))) J U := fun z _ =>
    frameSign_mul_apply_comp o hf (g z)
      (show 𝔼 →L[ℝ] 𝔼 from mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z : 𝔼 →L[ℝ] 𝔼).toLinearMap
  have hJint : IntegrableOn J U := hint.congr_fun hJeq hU
  rw [setIntegral_congr_fun hU hJeq, regionSum_vertexProduct_eq, Fin.prod_univ_one]
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hterm : ∀ c : M, ∫ z in chartPiece c A, vertexIntegrand o ρ f c z =
      ∫ z in U, ρ c (g z) * J z := by
    intro c
    have hcut : ∫ z in chartPiece c A, vertexIntegrand o ρ f c z =
        ∫ y in (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' (g '' U),
          (ρ c ((extChartAt (𝓡 3) c).symm y) *
            Manifold.chartJac (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)) •
            D ((extChartAt (𝓡 3) c).symm y) := by
      have hsub : (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' (g '' U) ⊆
          chartPiece c A := inter_subset_inter_right _ (preimage_mono hgA.image_subset)
      have hval : ∀ y : 𝔼, vertexIntegrand o ρ f c y = (ρ c ((extChartAt (𝓡 3) c).symm y) *
            Manifold.chartJac (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)) •
            D ((extChartAt (𝓡 3) c).symm y) := by
        intro y
        set x := (extChartAt (𝓡 3) c).symm y with hx
        have e : (fun i => (tangentCoordChange (𝓡 3) c x x
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)) :
              TangentSpace (𝓡 3) x)) = fun i => (tangentCoordChange (𝓡 3) c x x
            (Gauge.collarBasis i) : TangentSpace (𝓡 3) x) := by
          funext i
          rw [← collarBasis_cast]
          simp
        rw [vertexIntegrand, e, smul_eq_mul, mul_assoc, mul_assoc]
        exact congrArg (ρ c x * ·) (frameSign_mul_apply_comp o hf x
          (tangentCoordChange (𝓡 3) c x x).toLinearMap)
      simp only [← hval]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_chartPiece c hA)
        hsub fun y hy => ?_
      have h0 : f ((extChartAt (𝓡 3) c).symm y) = 0 :=
        hzero _ hy.1.2 fun hm => hy.2 ⟨hy.1.1, hm⟩
      rw [vertexIntegrand, h0]
      simp
    have hsm := Manifold.measurableSet_inter_preimage_source (𝓡 3) hU hcont c
    rw [hcut, Manifold.setIntegral_chart_eq_parametrization (𝓡 3) volume c hU hg hinj,
      setIntegral_congr_fun hsm fun z hz =>
        Manifold.abs_det_smul_chart_integrand (𝓡 3) D c (ρ c) hz.2]
    refine Eq.trans ?_ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (s := U ∩ g ⁻¹' (extChartAt (𝓡 3) c).source) hU inter_subset_left
      fun z hz => ?_).symm
    · exact setIntegral_congr_fun hsm fun z _ => by simp only [hJ, smul_eq_mul, mul_assoc]
    · have : ρ c (g z) = 0 := by
        by_contra hne
        refine hz.2 ⟨hz.1, ?_⟩
        rw [mem_preimage, extChartAt_source]
        exact hρ c (subset_tsupport _ hne)
      rw [this, zero_mul]
  simp only [hterm]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hU fun z _ => ?_
    simp only [← Finset.sum_mul, sum_activeIndices, one_mul]
  · intro c _
    refine hJint.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact ((ρ c).contMDiff.continuous.comp_continuousOn hcont).aestronglyMeasurable hU
    · rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg _ _)]
      exact ρ.le_one _ _

end Jacobi.Diagram
