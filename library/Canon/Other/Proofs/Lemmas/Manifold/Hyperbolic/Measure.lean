import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Invariance of the hyperbolic measure

Every isometry of hyperbolic three-space preserves the measure `dx dy dt / t³`.
-/

noncomputable section

open MeasureTheory Set Real Topology
open scoped ENNReal MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

theorem measurableEmbedding_toEuclidean : MeasurableEmbedding toEuclidean :=
  isOpenEmbedding_toEuclidean.measurableEmbedding

theorem hyperbolicMeasure_apply {s : Set UpperHalfSpace3} (hs : MeasurableSet s) :
    hyperbolicMeasure s = ∫⁻ v in toEuclidean '' s, ENNReal.ofReal (v 2 ^ 3)⁻¹ := by
  rw [hyperbolicMeasure, withDensity_apply _ hs]
  change ∫⁻ p in s, (fun v => ENNReal.ofReal (v 2 ^ 3)⁻¹) (toEuclidean p)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).comap toEuclidean = _
  rw [← measurableEmbedding_toEuclidean.lintegral_map
    (μ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap toEuclidean).restrict s)
    (fun v => ENNReal.ofReal (v 2 ^ 3)⁻¹), measurableEmbedding_toEuclidean.restrict_comap,
    measurableEmbedding_toEuclidean.map_comap,
    Measure.restrict_restrict measurableEmbedding_toEuclidean.measurableSet_range,
    inter_eq_right.2 (image_subset_range _ _)]

/-- A self-homeomorphism preserves the hyperbolic measure if in Euclidean coordinates it has a
derivative whose determinant is the cube of the ratio of the heights, up to sign. -/
theorem measurePreserving_of_det (g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : UpperHalfSpace3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ p, Φ p.toEuclidean = (g p).toEuclidean)
    (hD : ∀ p, HasFDerivAt Φ (D p) p.toEuclidean)
    (hdet : ∀ p, |(D p).det| * p.height ^ 3 = (g p).height ^ 3) :
    MeasurePreserving g hyperbolicMeasure hyperbolicMeasure := by
  refine ⟨g.continuous.measurable, Measure.ext fun s hs => ?_⟩
  have ht : MeasurableSet (g ⁻¹' s) := g.continuous.measurable hs
  rw [Measure.map_apply g.continuous.measurable hs, hyperbolicMeasure_apply ht,
    hyperbolicMeasure_apply hs]
  have himage : toEuclidean '' s = Φ '' (toEuclidean '' (g ⁻¹' s)) := by
    rw [← image_comp, show Φ ∘ toEuclidean = toEuclidean ∘ g from funext hΦ, image_comp,
      image_preimage_eq s g.surjective]
  set D' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun v => D (Function.invFun toEuclidean v) with hD'
  have hinv : ∀ p : UpperHalfSpace3, Function.invFun toEuclidean p.toEuclidean = p :=
    Function.leftInverse_invFun toEuclidean_injective
  have hinj : InjOn Φ (toEuclidean '' (g ⁻¹' s)) := by
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩ h
    rw [hΦ, hΦ] at h
    exact congrArg _ (g.injective (toEuclidean_injective h))
  rw [himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableEmbedding_toEuclidean.measurableSet_image.2 ht) (f' := D')
    (by rintro _ ⟨p, _, rfl⟩; simpa [hD', hinv] using (hD p).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun (measurableEmbedding_toEuclidean.measurableSet_image.2 ht) ?_
  rintro _ ⟨p, _, rfl⟩
  have hp := p.height_pos
  have hq := (g p).height_pos
  have h2 : ∀ q : UpperHalfSpace3, q.toEuclidean 2 = q.height := fun _ => rfl
  simp only [hD', hinv, hΦ, h2]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← hdet p]
  congr 1
  have : |(D p).det| ≠ 0 := fun h => by
    have := hdet p
    rw [h, zero_mul] at this
    exact (pow_ne_zero 3 hq.ne') this.symm
  field_simp

/-- The linear map of Euclidean three-space `(x, y, t) ↦ (a x - b y, ε (b x + a y), c t)`. -/
def coordinateMap (a b ε c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin !![a, -b, 0; ε * b, ε * a, 0; 0, 0, c]).toContinuousLinearMap

theorem det_coordinateMap (a b ε c : ℝ) :
    (coordinateMap a b ε c).det = ε * (a ^ 2 + b ^ 2) * c := by
  simp [coordinateMap, ContinuousLinearMap.det, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    Matrix.det_fin_three]
  ring

theorem coordinateMap_apply (a b ε c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    coordinateMap a b ε c v = !₂[a * v 0 - b * v 1, ε * (b * v 0 + a * v 1), c * v 2] := by
  ext i
  fin_cases i <;>
    simp [coordinateMap, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem measurePreserving_conjugation :
    MeasurePreserving conjugation hyperbolicMeasure hyperbolicMeasure :=
  measurePreserving_of_det conjugation (coordinateMap 1 0 (-1) 1)
    (fun _ => coordinateMap 1 0 (-1) 1)
    (fun p => by simp [coordinateMap_apply, toEuclidean, conjugation])
    (fun _ => ContinuousLinearMap.hasFDerivAt _)
    (fun p => by simp [det_coordinateMap, conjugation])

theorem measurePreserving_translationMatrix (w : ℂ) :
    MeasurePreserving (toIsometryEquiv (translationMatrix w)) hyperbolicMeasure
      hyperbolicMeasure :=
  measurePreserving_of_det _ (fun v => v + !₂[w.re, w.im, 0])
    (fun _ => ContinuousLinearMap.id ℝ _)
    (fun p => by
      ext i
      fin_cases i <;> simp [toIsometryEquiv_apply, toEuclidean])
    (fun _ => (hasFDerivAt_id _).add_const _)
    (fun p => by simp [toIsometryEquiv_apply, ContinuousLinearMap.det])

theorem measurePreserving_dilationMatrix (a : ℂˣ) :
    MeasurePreserving (toIsometryEquiv (dilationMatrix a)) hyperbolicMeasure hyperbolicMeasure :=
  measurePreserving_of_det _
    (coordinateMap ((a : ℂ) ^ 2).re ((a : ℂ) ^ 2).im 1 (Complex.normSq a))
    (fun _ => coordinateMap ((a : ℂ) ^ 2).re ((a : ℂ) ^ 2).im 1 (Complex.normSq a))
    (fun p => by
      ext i
      fin_cases i <;>
        simp [coordinateMap_apply, toIsometryEquiv_apply, toEuclidean, dilationMatrix_smul_base,
          dilationMatrix_smul_height] <;> ring)
    (fun _ => ContinuousLinearMap.hasFDerivAt _)
    (fun p => by
      have h : ((a : ℂ) ^ 2).re ^ 2 + ((a : ℂ) ^ 2).im ^ 2 = Complex.normSq a ^ 2 := by
        rw [← map_pow, Complex.normSq_apply]; ring
      rw [det_coordinateMap, one_mul, h, toIsometryEquiv_apply, dilationMatrix_smul_height,
        abs_of_nonneg (mul_nonneg (pow_nonneg (Complex.normSq_nonneg _) _)
          (Complex.normSq_nonneg _))]
      ring)

theorem measurePreserving_inversionMatrix :
    MeasurePreserving (toIsometryEquiv inversionMatrix) hyperbolicMeasure hyperbolicMeasure := by
  have hne : ∀ p : UpperHalfSpace3, p.toEuclidean ≠ 0 := fun p h =>
    p.height_pos.ne' (congrArg (fun v => v 2) h :)
  have hn : ∀ p : UpperHalfSpace3,
      ‖p.toEuclidean‖ ^ 2 = Complex.normSq p.base + p.height ^ 2 := fun p => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.normSq_apply]
    simp [toEuclidean, sq_abs]
    ring
  refine measurePreserving_of_det _
    (fun v => coordinateMap (-1) 0 (-1) 1 (EuclideanGeometry.inversion 0 1 v))
    (fun p => (coordinateMap (-1) 0 (-1) 1).comp
      ((1 / dist p.toEuclidean 0) ^ 2 •
        ((ℝ ∙ (p.toEuclidean - 0))ᗮ.reflection :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · have h := hn p
    simp only [coordinateMap_apply, EuclideanGeometry.inversion, dist_zero_right, one_div,
      inv_pow, toIsometryEquiv_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, h]
    ext i
    fin_cases i <;>
      simp [toEuclidean, inversionMatrix_smul_base, inversionMatrix_smul_height,
        -Complex.ofReal_pow, -Complex.ofReal_add, Complex.div_ofReal_re,
        Complex.div_ofReal_im] <;>
      ring
  · exact (ContinuousLinearMap.hasFDerivAt _).comp p.toEuclidean
      (EuclideanGeometry.hasFDerivAt_inversion (hne p))
  · have hp := p.height_pos
    have hr : 0 < Complex.normSq p.base + p.height ^ 2 := by
      have := Complex.normSq_nonneg p.base
      positivity
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, abs_mul, abs_mul,
      ← ContinuousLinearMap.det, det_coordinateMap]
    rw [show LinearMap.det (((ℝ ∙ (p.toEuclidean - 0))ᗮ.reflection :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        LinearMap.det ((ℝ ∙ (p.toEuclidean - 0))ᗮ.reflection.toLinearMap) from rfl,
      Submodule.det_reflection, toIsometryEquiv_apply, inversionMatrix_smul_height,
      finrank_euclideanSpace_fin, dist_zero_right, div_pow, hn]
    simp [abs_of_pos hr]
    field_simp

theorem measurePreserving_smul (g : SL(2, ℂ)) :
    MeasurePreserving (toIsometryEquiv g) hyperbolicMeasure hyperbolicMeasure := by
  have hmul : ∀ g h : SL(2, ℂ),
      MeasurePreserving (toIsometryEquiv g) hyperbolicMeasure hyperbolicMeasure →
      MeasurePreserving (toIsometryEquiv h) hyperbolicMeasure hyperbolicMeasure →
      MeasurePreserving (toIsometryEquiv (g * h)) hyperbolicMeasure hyperbolicMeasure :=
    fun g h hg hh => by
      rw [map_mul]
      exact hg.comp hh
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := fun h => by simp [hc, h] at hdet
    have hg : g = dilationMatrix (Units.mk0 _ ha) * translationMatrix (g 0 1 / g 0 0) := by
      ext i j
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [dilationMatrix, translationMatrix, hc] <;> field_simp
      rw [hc] at hdet
      linear_combination hdet
    rw [hg]
    exact hmul _ _ (measurePreserving_dilationMatrix _) (measurePreserving_translationMatrix _)
  · have hg : g = translationMatrix (g 0 0 / g 1 0) * (inversionMatrix *
        (dilationMatrix (Units.mk0 _ hc) * translationMatrix (g 1 1 / g 1 0))) := by
      ext i j
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [dilationMatrix, translationMatrix, inversionMatrix] <;> field_simp
      linear_combination -hdet
    rw [hg]
    exact hmul _ _ (measurePreserving_translationMatrix _) (hmul _ _
      measurePreserving_inversionMatrix (hmul _ _ (measurePreserving_dilationMatrix _)
        (measurePreserving_translationMatrix _)))

/-- Every isometry preserves the hyperbolic measure. -/
theorem measurePreserving_isometryEquiv (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    MeasurePreserving e hyperbolicMeasure hyperbolicMeasure := by
  obtain ⟨g, hg | hg⟩ := exists_eq_smul_or_eq_smul_conjugation e.isometry
  · rw [show ⇑e = toIsometryEquiv g from funext hg]
    exact measurePreserving_smul g
  · rw [show ⇑e = toIsometryEquiv g ∘ conjugation from funext hg]
    exact (measurePreserving_smul g).comp measurePreserving_conjugation

instance (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    SMulInvariantMeasure Γ UpperHalfSpace3 hyperbolicMeasure :=
  ⟨fun γ _ hs => (measurePreserving_isometryEquiv γ.1).measure_preimage hs.nullMeasurableSet⟩

instance (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    MeasurableConstSMul Γ UpperHalfSpace3 :=
  ⟨fun γ => γ.1.continuous.measurable⟩

end Canon.UpperHalfSpace3
