import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndTube

/-!
# The volume of the model of a deformed end

Bending preserves the hyperbolic measure: it multiplies horizontal areas by `|exp (c z)|²` and
heights by `|exp (c z)|`. The shear that takes `τ₀` to `τ` multiplies the measure by
`|Im τ / Im τ₀|`. So the model develops sets onto sets of at most that multiple of their measure,
and the end of a cusp above a great height onto sets of small measure, whatever the parameters.

## Main results

* `Canon.DeformedEnd.hyperbolicMeasure_image_endModel_le`
* `Canon.DeformedEnd.hyperbolicMeasure_image_endModel_cuspBox_le`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- A local homeomorphism which in Euclidean coordinates has a derivative of determinant at most
`c` times the cube of the ratio of the heights enlarges the hyperbolic measure at most `c`
times. -/
theorem hyperbolicMeasure_image_le_of_det {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : IsLocalHomeomorph f) {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ p : UpperHalfSpace3, Φ p.toEuclidean = (f p).toEuclidean)
    (hD : ∀ v, HasFDerivAt Φ (D v) v) {c : ℝ} (hc : 0 ≤ c)
    (hdet : ∀ p : UpperHalfSpace3, |(D p.toEuclidean).det| * p.height ^ 3 ≤ c * (f p).height ^ 3)
    {s : Set UpperHalfSpace3} (hs : MeasurableSet s) :
    hyperbolicMeasure (f '' s) ≤ ENNReal.ofReal c * hyperbolicMeasure s := by
  have : SecondCountableTopology UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.isEmbedding.secondCountableTopology
  have hinjective : ∀ t, MeasurableSet t → InjOn f t →
      hyperbolicMeasure (f '' t) ≤ ENNReal.ofReal c * hyperbolicMeasure t := by
    intro t ht hinj
    have hinj' : InjOn Φ (toEuclidean '' t) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
      rw [hΦ, hΦ] at h
      exact congrArg _ (hinj hp hq (toEuclidean_injective h))
    have ht' := measurableEmbedding_toEuclidean.measurableSet_image.2 ht
    have himage : Φ '' (toEuclidean '' t) = toEuclidean '' (f '' t) := by
      simp only [image_image, hΦ]
    have hft : MeasurableSet (f '' t) := measurableEmbedding_toEuclidean.measurableSet_image.1 <|
      himage ▸ measurable_image_of_fderivWithin ht' (fun v _ => (hD v).hasFDerivWithinAt) hinj'
    rw [hyperbolicMeasure_apply hft, hyperbolicMeasure_apply ht, ← himage,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht'
        (fun v _ => (hD v).hasFDerivWithinAt) hinj',
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' ht' ?_
    rintro _ ⟨p, -, rfl⟩
    have hp := p.height_pos
    have hq := (f p).height_pos
    rw [hΦ, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    show _ * ((f p).height ^ 3)⁻¹ ≤ c * (p.height ^ 3)⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hdet p
  obtain ⟨U, hU, hinj⟩ : ∃ U : ℕ → Set UpperHalfSpace3, (∀ k, IsOpen (U k) ∧ InjOn f (U k)) ∧
      ⋃ k, U k = univ := by
    choose e he hfe using hf
    obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable (fun p => (e p).source)
      fun p => (e p).open_source
    have hne : T.Nonempty := by
      have hp : (default : UpperHalfSpace3) ∈ ⋃ p ∈ T, (e p).source :=
        hcover ▸ mem_iUnion.2 ⟨_, he _⟩
      obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 hp
      exact ⟨p, hp⟩
    obtain ⟨g, rfl⟩ := hT.exists_eq_range hne
    refine ⟨fun k => (e (g k)).source, fun k => ⟨(e _).open_source, fun p hp q hq h => ?_⟩, ?_⟩
    · exact (e (g k)).injOn hp hq (by rwa [← congrFun (hfe (g k)) p, ← congrFun (hfe (g k)) q])
    · rw [biUnion_range] at hcover
      rw [hcover]
      exact eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, he p⟩
  set A : ℕ → Set UpperHalfSpace3 := fun k => s ∩ disjointed U k
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    hs.inter (.disjointed (fun l => (hU l).1.measurableSet) k)
  have hsA : s = ⋃ k, A k := by
    rw [← inter_iUnion, iUnion_disjointed, hinj, inter_univ]
  calc hyperbolicMeasure (f '' s) = hyperbolicMeasure (⋃ k, f '' A k) := by
        rw [← image_iUnion, ← hsA]
    _ ≤ ∑' k, hyperbolicMeasure (f '' A k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal c * hyperbolicMeasure (A k) := ENNReal.tsum_le_tsum fun k =>
        hinjective _ (hA k) ((hU k).2.mono fun p hp => disjointed_subset U k hp.2)
    _ = ENNReal.ofReal c * hyperbolicMeasure s := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun k l hkl =>
          ((disjoint_disjointed U) hkl).mono inter_subset_right inter_subset_right) hA, ← hsA]

end UpperHalfSpace3

namespace DeformedEnd

open LatticeCusp

/-- The shear in Euclidean coordinates. -/
def shearMap (τ₀ τ : ℂ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin !![1, (τ.re - τ₀.re) / τ₀.im, 0; 0, τ.im / τ₀.im, 0;
    0, 0, 1]).toContinuousLinearMap

/-- The horizontal coordinate. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight 1 +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

/-- The horizontal coordinate of a point. -/
theorem planePart_apply (v : EuclideanSpace ℝ (Fin 3)) : planePart v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [planePart]

/-- Bending in Euclidean coordinates. -/
def bendMap (c : ℂ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(bendBase c (planePart v)).re, (bendBase c (planePart v)).im,
    Real.exp (c * planePart v).re * v 2]

/-- The derivative of bending. -/
def bendDeriv (c : ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let a := Complex.exp (c * planePart v)
  let r := Real.exp (c * planePart v).re
  (Matrix.toEuclideanLin !![a.re, -a.im, 0; a.im, a.re, 0;
    r * v 2 * c.re, -(r * v 2 * c.im), r]).toContinuousLinearMap

/-- Bending is differentiable. -/
theorem hasFDerivAt_bendMap (c : ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (bendMap c) (bendDeriv c v) v := by
  have hb : HasFDerivAt (fun w => bendBase c (planePart w))
      ((Complex.exp (c * planePart v) • (1 : ℂ →L[ℝ] ℂ)).comp planePart) v :=
    ((hasStrictDerivAt_bendBase c (planePart v)).hasDerivAt.complexToReal_fderiv).comp v
      planePart.hasFDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => w 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hre := ((Complex.reCLM.hasFDerivAt.comp v (planePart.hasFDerivAt.const_smul c)).exp).mul h2
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (Complex.reCLM.hasFDerivAt.comp v hb).congr_fderiv ?_
    ext w
    simp [bendDeriv, planePart_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · refine (Complex.imCLM.hasFDerivAt.comp v hb).congr_fderiv ?_
    ext w
    simp [bendDeriv, planePart_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · refine HasFDerivAt.congr_of_eventuallyEq (hre.congr_fderiv ?_) (.of_forall fun w => ?_)
    · ext w
      simp [bendDeriv, planePart_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [bendMap]

/-- The model in Euclidean coordinates. -/
theorem toEuclidean_endModel (τ₀ τ c : ℂ) (p : UpperHalfSpace3) :
    bendMap c (shearMap τ₀ τ p.toEuclidean) = (endModel τ₀ τ c p).toEuclidean := by
  have hv : shearMap τ₀ τ p.toEuclidean = (shearPoint τ₀ τ p).toEuclidean := by
    ext i
    fin_cases i <;> simp [shearMap, toEuclidean, shearPoint, shearBase] <;> ring
  rw [hv]
  ext i
  fin_cases i <;> simp [bendMap, planePart_apply, toEuclidean, endModel, bend]

/-- **The model multiplies the hyperbolic measure at most by `|Im τ / Im τ₀|`.** -/
theorem hyperbolicMeasure_image_endModel_le {τ₀ τ : ℂ} (h₀ : τ₀.im ≠ 0) (hτ : τ.im ≠ 0) (c : ℂ)
    {s : Set UpperHalfSpace3} (hs : MeasurableSet s) :
    hyperbolicMeasure (endModel τ₀ τ c '' s) ≤
      ENNReal.ofReal |τ.im / τ₀.im| * hyperbolicMeasure s := by
  refine hyperbolicMeasure_image_le_of_det (isLocalHomeomorph_endModel h₀ hτ c)
    (D := fun v => (bendDeriv c (shearMap τ₀ τ v)).comp (shearMap τ₀ τ))
    (fun p => toEuclidean_endModel τ₀ τ c p)
    (fun v => (hasFDerivAt_bendMap c _).comp v (shearMap τ₀ τ).hasFDerivAt) (abs_nonneg _)
    (fun p => le_of_eq ?_) hs
  set z := c * planePart (shearMap τ₀ τ p.toEuclidean)
  have hh : (endModel τ₀ τ c p).height = Real.exp z.re * p.height := by
    have hz := congrArg (fun v => v 2) (toEuclidean_endModel τ₀ τ c p)
    simp [bendMap, toEuclidean] at hz
    rw [← hz]
    simp [shearMap, toEuclidean, z]
  have hdb : (bendDeriv c (shearMap τ₀ τ p.toEuclidean)).det =
      Complex.normSq (Complex.exp z) * Real.exp z.re := by
    simp [bendDeriv, ContinuousLinearMap.det, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
      Matrix.det_fin_three, Complex.normSq_apply, z]
    ring
  have hds : (shearMap τ₀ τ).det = τ.im / τ₀.im := by
    simp [shearMap, ContinuousLinearMap.det, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
      Matrix.det_fin_three]
  have hcomp : ((bendDeriv c (shearMap τ₀ τ p.toEuclidean)).comp (shearMap τ₀ τ)).det =
      (bendDeriv c (shearMap τ₀ τ p.toEuclidean)).det * (shearMap τ₀ τ).det :=
    LinearMap.det_comp _ _
  rw [hcomp, hdb, hds, hh, abs_mul, abs_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp,
    abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos (Real.exp_pos _) 2)]
  ring

/-- The model develops a box high in a cusp onto a set of measure at most a multiple of the
inverse square of the height. -/
theorem hyperbolicMeasure_image_endModel_cuspBox_le {τ₀ τ : ℂ} (h₀ : τ₀.im ≠ 0) (hτ : τ.im ≠ 0)
    (c : ℂ) (a b x y : ℝ) {H : ℝ} (hH : 0 < H) :
    hyperbolicMeasure (endModel τ₀ τ c '' cuspBox a b x y H) ≤
      ENNReal.ofReal |τ.im / τ₀.im| *
        (ENNReal.ofReal (2 * H ^ 2)⁻¹ * (ENNReal.ofReal (b - a) * ENNReal.ofReal (y - x))) :=
  (hyperbolicMeasure_image_endModel_le h₀ hτ c (isClosed_cuspBox a b x y H).measurableSet).trans_eq
    (by rw [hyperbolicMeasure_cuspBox hH])

end DeformedEnd

end Canon

end
