import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Twist
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphereAction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The round measure on the sphere at infinity

The plane is the sphere at infinity without the null form `(2, 0, 0, 0)`, and the round probability
measure of the sphere is the plane measure `π⁻¹ (1 + |z|²)⁻² dz`.

## Main definitions

* `Canon.UpperHalfSpace3.IdealSphere.ofBase`: the point of the sphere over a point of the plane.
* `Canon.UpperHalfSpace3.visualMeasure`: the round probability measure.

## Main results

* `Canon.UpperHalfSpace3.map_smul_visualMeasure`: an isometry carries the round measure to the
  round measure times the Poisson kernel of the image of `(0, 1)`.
* `Canon.UpperHalfSpace3.integral_formInner_sq`: the second moment of the Poisson kernel.
* `Canon.UpperHalfSpace3.eq_visualMeasure_of_lintegral_poisson`: the round measure is the one
  probability measure to which every Poisson kernel is a probability density.
-/

noncomputable section

open Complex Matrix MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal MatrixGroups

namespace Canon.UpperHalfSpace3

namespace IdealSphere

/-- The point of the sphere over a point of the boundary plane. -/
def ofBase (z : ℂ) : IdealSphere :=
  ⟨(2 / (normSq z + 1)) • ![normSq z, 1, z.re, z.im], by
    rw [formInner_smul_smul, mul_eq_zero]
    right
    simp [formInner, normSq_apply], by
    have h : 0 < normSq z + 1 := by linarith [normSq_nonneg z]
    rw [map_smul, smul_eq_mul,
      show formTrace ![normSq z, 1, z.re, z.im] = normSq z + 1 from rfl]
    field_simp⟩

/-- The coordinates of the point over a point of the plane. -/
theorem coe_ofBase (z : ℂ) :
    (ofBase z).1 = (2 / (normSq z + 1)) • ![normSq z, 1, z.re, z.im] :=
  rfl

/-- The point over a point of the plane depends continuously on it. -/
@[fun_prop]
theorem continuous_ofBase : Continuous ofBase := by
  refine continuous_induced_rng.2 (show Continuous fun z : ℂ =>
    (2 / (normSq z + 1)) • ![normSq z, 1, z.re, z.im] from ?_)
  refine Continuous.smul (f := fun z : ℂ => 2 / (normSq z + 1))
    (continuous_const.div ?_ fun z => ?_) ?_
  · exact continuous_normSq.add continuous_const
  · linarith [normSq_nonneg z]
  · refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop

/-- A special linear matrix carries the form over `z` to a multiple of the form over the image of
`z` under its fractional linear map. -/
theorem formAction_ofBase (g : SL(2, ℂ)) {z : ℂ} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    formAction (toIsometryEquiv g) (ofBase z).1 =
      (normSq (g 1 0 * z + g 1 1) *
        (normSq ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) + 1) / (normSq z + 1)) •
        (ofBase ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1))).1 := by
  obtain ⟨m, hm⟩ : ∃ m, g 1 0 * z + g 1 1 = m := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) = w := ⟨_, rfl⟩
  rw [hw, hm]
  have hn : g 0 0 * z + g 0 1 = w * m := by rw [← hw, ← hm, div_mul_cancel₀ _ hz]
  have hw1 : normSq w + 1 ≠ 0 := by linarith [normSq_nonneg w]
  have hz1 : normSq z + 1 ≠ 0 := by linarith [normSq_nonneg z]
  rw [formAction_toIsometryEquiv, coe_ofBase, coe_ofBase, Matrix.mulVec_smul, smul_smul,
    congrMatrix_mulVec]
  have hv : (g : Matrix (Fin 2) (Fin 2) ℂ) * coordForm ![normSq z, 1, z.re, z.im] *
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        !![(w * m) * conj (w * m), (w * m) * conj m; m * conj (w * m), m * conj m] := by
    rw [← hn, ← hm]
    have hz' : (⟨z.re, -z.im⟩ : ℂ) = conj z := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordForm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.eta, hz', ← mul_conj] <;> ring
  rw [hv]
  funext k
  fin_cases k <;> simp [formCoords, normSq_apply] <;> field_simp <;> ring

/-- Conjugation negates the last coordinate of an ideal point. -/
theorem conjugation_smul_ofBase (z : ℂ) : conjugation • ofBase z = ofBase (conj z) := by
  let C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, -1]
  have hC : (formAction conjugation : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = Matrix.toLin' C :=
    formMap_ext fun p => by
      rw [ContinuousLinearMap.coe_coe, formAction_lorentzPoint, lorentzPoint_conjugation]
      funext k
      fin_cases k <;> simp [C, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  refine smul_eq_of_formAction_eq one_ne_zero ?_
  refine (LinearMap.congr_fun hC _).trans ?_
  funext k
  fin_cases k <;> simp [C, coe_ofBase, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

end IdealSphere

open IdealSphere (ofBase)

/-- The round probability measure on the sphere at infinity, seen from `(0, 1)`. -/
def visualMeasure : Measure IdealSphere :=
  ((volume : Measure ℂ).withDensity fun z =>
    ENNReal.ofReal (Real.pi * (normSq z + 1) ^ 2)⁻¹).map ofBase

/-- The density of the round measure is integrable with integral one. -/
theorem integral_roundDensity : ∫ z : ℂ, (Real.pi * (normSq z + 1) ^ 2)⁻¹ = 1 := by
  have hint : ∫ y in Ioi (0 : ℝ), y * (Real.pi * (y ^ 2 + 1) ^ 2)⁻¹ = (2 * Real.pi)⁻¹ := by
    have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 * Real.pi * (y ^ 2 + 1))⁻¹)
        (y * (Real.pi * (y ^ 2 + 1) ^ 2)⁻¹) y := fun y _ => by
      have hy : 2 * Real.pi * (y ^ 2 + 1) ≠ 0 := by positivity
      refine ((((hasDerivAt_pow 2 y).add_const 1).const_mul
        (2 * Real.pi)).inv hy).neg.congr_deriv ?_
      field_simp
      ring
    have ht : Filter.Tendsto (fun y : ℝ => -(2 * Real.pi * (y ^ 2 + 1))⁻¹) Filter.atTop (𝓝 0) := by
      rw [← neg_zero]
      exact ((Filter.tendsto_atTop_add_const_right _ 1 (Filter.tendsto_pow_atTop two_ne_zero)
        ).const_mul_atTop (by positivity)).inv_tendsto_atTop.neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y hy => ?_) ht]
    · simp
    · have : 0 < y := hy
      positivity
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    fun r => (Real.pi * (r ^ 2 + 1) ^ 2)⁻¹
  simp only [← normSq_eq_norm_sq] at h
  rw [h, finrank_real_complex, measureReal_def, Complex.volume_ball]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, smul_eq_mul, hint]
  simp [nsmul_eq_mul]

/-- The integral over the sphere as an integral over the plane. -/
theorem lintegral_visualMeasure {f : IdealSphere → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f θ ∂visualMeasure =
      ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi * (normSq z + 1) ^ 2)⁻¹ * f (ofBase z) := by
  rw [visualMeasure, lintegral_map hf IdealSphere.continuous_ofBase.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun z => f (ofBase z)) (hf.comp IdealSphere.continuous_ofBase.measurable)]
  rfl

instance : IsProbabilityMeasure visualMeasure := by
  refine (Measure.isProbabilityMeasure_map_iff
    IdealSphere.continuous_ofBase.measurable.aemeasurable).2 ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [integral_roundDensity]; exact one_ne_zero))
      (Filter.Eventually.of_forall fun z => by positivity),
    integral_roundDensity, ENNReal.ofReal_one]

/-- An isometry carries the round measure to the round measure times the Poisson kernel of the
image of `(0, 1)`, on integrals. -/
theorem lintegral_smul_visualMeasure (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    {f : IdealSphere → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f (e • θ) ∂visualMeasure =
      ∫⁻ θ, ENNReal.ofReal (poisson (e default) θ) * f θ ∂visualMeasure := by
  suffices key : ∀ (g : SL(2, ℂ)) (f : IdealSphere → ℝ≥0∞), Measurable f →
      ∫⁻ θ, f (toIsometryEquiv g • θ) ∂visualMeasure =
        ∫⁻ θ, ENNReal.ofReal (poisson (g • default) θ) * f θ ∂visualMeasure by
    have hconj : ∀ f : IdealSphere → ℝ≥0∞, Measurable f →
        ∫⁻ θ, f (conjugation • θ) ∂visualMeasure = ∫⁻ θ, f θ ∂visualMeasure := fun f hf => by
      rw [lintegral_visualMeasure (f := fun θ => f (conjugation • θ))
          (hf.comp (measurable_const_smul conjugation)),
        lintegral_visualMeasure hf,
        ← conjLIE.measurePreserving.lintegral_comp_emb conjLIE.toHomeomorph.measurableEmbedding
          fun z : ℂ => ENNReal.ofReal (Real.pi * (normSq z + 1) ^ 2)⁻¹ * f (ofBase z)]
      exact lintegral_congr fun z => by simp [IdealSphere.conjugation_smul_ofBase]
    obtain ⟨g, ε, hg⟩ := exists_matrix_smul e
    cases ε
    · obtain rfl : e = toIsometryEquiv g := IsometryEquiv.ext hg
      exact key g f hf
    · obtain rfl : e = toIsometryEquiv g * conjugation := IsometryEquiv.ext hg
      simp_rw [mul_smul]
      rw [hconj (fun θ => f (toIsometryEquiv g • θ))
        (hf.comp (measurable_const_smul (toIsometryEquiv g))), key g f hf]
      have hc : conjugation (default : UpperHalfSpace3) = default := by
        ext1 <;> simp [conjugation, default]
      simp [IsometryEquiv.mul_apply, hc, toIsometryEquiv_apply]
  intro g f hf
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, ∀ z, T z = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) :=
    ⟨_, fun _ => rfl⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  -- the fractional linear map is defined and invertible off a null set
  let s : Set ℂ := {z | g 1 0 * z + g 1 1 ≠ 0}
  have hnull : ∀ c d : ℂ, (c = 0 → d ≠ 0) → ∀ᵐ z : ℂ, c * z + d ≠ 0 := fun c d hcd => by
    refine ae_iff.2 (Subsingleton.measure_zero (fun x hx y hy => ?_) _)
    simp only [mem_ofPred_eq, not_not] at hx hy
    by_cases hc : c = 0
    · simp [hc] at hx; exact absurd hx (hcd hc)
    · exact mul_left_cancel₀ hc (by linear_combination hx - hy)
  have hs : ∀ᵐ z : ℂ, z ∈ s := hnull _ _ fun hc hd => by simp [hc, hd] at hdet
  have hTs : ∀ᵐ z : ℂ, z ∈ T '' s := by
    filter_upwards [hnull (-g 1 0) (g 0 0) fun hc hd => by simp_all] with z hz
    have hm : g 1 0 * ((g 1 1 * z - g 0 1) / (-g 1 0 * z + g 0 0)) + g 1 1 =
        1 / (-g 1 0 * z + g 0 0) := by
      rw [mul_div_assoc', div_add' _ _ _ hz, div_left_inj' hz]
      linear_combination hdet
    refine ⟨(g 1 1 * z - g 0 1) / (-g 1 0 * z + g 0 0), ?_, ?_⟩
    · show g 1 0 * _ + g 1 1 ≠ 0
      rw [hm]
      exact div_ne_zero one_ne_zero hz
    · rw [hT, hm, div_div_eq_mul_div, div_one, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
      linear_combination z * hdet
  have hsm : MeasurableSet s :=
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have hd : ∀ z ∈ s, HasFDerivWithinAt T
      ((ContinuousLinearMap.toSpanSingleton ℂ (1 / (g 1 0 * z + g 1 1) ^ 2)).restrictScalars ℝ)
      s z := fun z (hz : g 1 0 * z + g 1 1 ≠ 0) => by
    refine (HasDerivAt.hasFDerivAt ?_).restrictScalars ℝ |>.hasFDerivWithinAt
    rw [funext hT]
    refine ((((hasDerivAt_id z).const_mul _).add_const _).div
      (((hasDerivAt_id z).const_mul _).add_const _) hz).congr_deriv ?_
    congr 1
    linear_combination hdet
  have hinj : InjOn T s := fun x (hx : g 1 0 * x + g 1 1 ≠ 0) y
      (hy : g 1 0 * y + g 1 1 ≠ 0) h => by
    rw [hT, hT, div_eq_div_iff hx hy] at h
    linear_combination h - (x - y) * hdet
  rw [lintegral_visualMeasure (f := fun θ => f (toIsometryEquiv g • θ))
      (hf.comp (measurable_const_smul _)),
    lintegral_visualMeasure (f := fun θ => ENNReal.ofReal (poisson (g • default) θ) * f θ)
      ((Continuous.uncurry_left (g • (default : UpperHalfSpace3))
        continuous_poisson).measurable.ennreal_ofReal.mul hf)]
  conv_rhs => rw [← Measure.restrict_eq_self_of_ae_mem hTs]
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hs]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsm hd hinj]
  refine setLIntegral_congr_fun hsm fun z (hz : g 1 0 * z + g 1 1 ≠ 0) => ?_
  have hA := IdealSphere.formAction_ofBase g hz
  rw [← hT] at hA
  have hw1 : 0 < normSq (T z) + 1 := by linarith [normSq_nonneg (T z)]
  have hz1 : 0 < normSq z + 1 := by linarith [normSq_nonneg z]
  have hm : 0 < normSq (g 1 0 * z + g 1 1) := normSq_pos.2 hz
  set k := normSq (g 1 0 * z + g 1 1) * (normSq (T z) + 1) / (normSq z + 1)
  have he : toIsometryEquiv g • ofBase z = ofBase (T z) :=
    IdealSphere.smul_eq_of_formAction_eq (by positivity) hA
  have hP : poisson (g • default) (ofBase (T z)) = k ^ 2 := by
    rw [← he, ← toIsometryEquiv_apply, poisson_smul_smul, poisson_default, poisson,
      ← half_formTrace_formAction, hA, map_smul, (ofBase (T z)).2.2, smul_eq_mul]
    field_simp
  have hJ : |((ContinuousLinearMap.toSpanSingleton ℂ
      (1 / (g 1 0 * z + g 1 1) ^ 2)).restrictScalars ℝ).det| =
        (normSq (g 1 0 * z + g 1 1) ^ 2)⁻¹ := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars]
    simp [Algebra.norm_complex_apply, abs_of_nonneg, normSq_nonneg]
  rw [he, hP, hJ, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (ENNReal.ofReal (k ^ 2)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [k]
  field_simp

/-- An isometry carries the round measure to the round measure times the Poisson kernel of the
image of `(0, 1)`. -/
theorem map_smul_visualMeasure (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    visualMeasure.map (e • ·) =
      visualMeasure.withDensity fun θ => ENNReal.ofReal (poisson (e default) θ) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_const_smul e) hs, withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator_one (measurable_const_smul e hs)]
  refine (lintegral_congr fun θ => ?_).trans
    ((lintegral_smul_visualMeasure e (measurable_const.indicator hs (f := fun _ => 1))).trans
      (lintegral_congr fun θ => ?_))
  · rfl
  · by_cases hθ : θ ∈ s <;> simp [hθ]

/-- The Poisson kernel of every point has integral one. -/
theorem lintegral_poisson (p : UpperHalfSpace3) :
    ∫⁻ θ, ENNReal.ofReal (poisson p θ) ∂visualMeasure = 1 := by
  obtain ⟨g, hg⟩ := p.exists_smul_eq_default
  have h := lintegral_smul_visualMeasure (toIsometryEquiv g⁻¹) (f := fun _ => 1) measurable_const
  rw [toIsometryEquiv_apply, inv_smul_eq_iff.2 hg.symm] at h
  simpa using h.symm

/-- The Poisson kernel of every point has integral one, as a real integral. -/
theorem integral_poisson (p : UpperHalfSpace3) : ∫ θ, poisson p θ ∂visualMeasure = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun θ => (poisson_pos p θ).le)
    (Continuous.uncurry_left p continuous_poisson).aestronglyMeasurable, lintegral_poisson,
    ENNReal.toReal_one]

/-- An isometry carries the round measure to the round measure times the Poisson kernel of the
image of `(0, 1)`, on integrals of real functions. -/
theorem integral_smul_visualMeasure (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    {f : IdealSphere → ℝ} (hf : Continuous f) :
    ∫ θ, f (e • θ) ∂visualMeasure = ∫ θ, poisson (e default) θ * f θ ∂visualMeasure := by
  have hP : ∀ q, Continuous (poisson q) := fun q => Continuous.uncurry_left q continuous_poisson
  have hmap : ∫ θ, f θ ∂visualMeasure.map (fun θ : IdealSphere => e • θ) =
      ∫ θ, f (e • θ) ∂visualMeasure :=
    MeasureTheory.integral_map (measurable_const_smul e).aemeasurable
      hf.measurable.stronglyMeasurable.aestronglyMeasurable
  rw [← hmap, map_smul_visualMeasure, integral_withDensity_eq_integral_toReal_smul
      (hP _).measurable.ennreal_ofReal (Filter.Eventually.of_forall fun θ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by
    simp [ENNReal.toReal_ofReal (poisson_pos _ θ).le])

/-- An isometry fixing `(0, 1)` keeps the round measure. -/
theorem map_smul_visualMeasure_of_fix {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (he : e default = default) : visualMeasure.map (e • ·) = visualMeasure := by
  simp [map_smul_visualMeasure, he]

instance : visualMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨θ, hθ⟩ => ?_⟩
  obtain ⟨e, he, heθ⟩ := IdealSphere.exists_smul_eq (ofBase 0) θ
  have hV : IsOpen (ofBase ⁻¹' ((e • ·) ⁻¹' U)) :=
    (hU.preimage (continuous_const_smul e)).preimage IdealSphere.continuous_ofBase
  rw [← map_smul_visualMeasure_of_fix he,
    Measure.map_apply (measurable_const_smul e) hU.measurableSet, visualMeasure,
    Measure.map_apply IdealSphere.continuous_ofBase.measurable
      (measurable_const_smul e hU.measurableSet), withDensity_apply _ hV.measurableSet]
  refine ((setLIntegral_pos_iff (by fun_prop)).2 ?_).ne'
  rw [Function.support_eq_univ fun z => ?_, univ_inter]
  · exact hV.measure_pos _ ⟨0, by simpa [heθ] using hθ⟩
  · have : 0 ≤ normSq z := normSq_nonneg z
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity

/-- For a form orthogonal to `(0, 1)` the squared product with the ideal points has round mean
minus a third of the square of the form. -/
theorem integral_formInner_sq_default {w : Fin 4 → ℝ}
    (hw : formInner (lorentzPoint default) w = 0) :
    ∫ θ : IdealSphere, formInner w θ.1 ^ 2 ∂visualMeasure = -formInner w w / 3 := by
  let d : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hd : lorentzPoint default = d := by
    funext k
    fin_cases k <;> simp [d, lorentzPoint_eq, default_eq, axisPoint]
  -- the squared deviation from an ideal point has the same mean for every ideal point
  let J : IdealSphere → ℝ := fun η =>
    ∫ θ : IdealSphere, (formInner η.1 θ.1 - 1) ^ 2 ∂visualMeasure
  have hint : ∀ η : IdealSphere, Continuous fun θ : IdealSphere => (formInner η.1 θ.1 - 1) ^ 2 :=
    fun η => by fun_prop
  have hJ : ∀ η η' : IdealSphere, J η = J η' := fun η η' => by
    obtain ⟨e, he, heη⟩ := IdealSphere.exists_smul_eq η η'
    have hfix : ∀ θ : IdealSphere, formAction e θ.1 = (e • θ).1 := fun θ => by
      have h := half_formTrace_formAction e θ.1
      rw [show e⁻¹ default = default by
        nth_rw 1 [← he]; exact e.inv_apply_self default, θ.formInner_default] at h
      rw [IdealSphere.coe_smul, show formTrace (formAction e θ.1) = 2 by linarith, div_self
        two_ne_zero, one_smul]
    calc J η = ∫ θ, (formInner η'.1 (e • θ).1 - 1) ^ 2 ∂visualMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun θ => by
            simp only [← heη, ← hfix, formInner_formAction])
      _ = J η' := by simp [integral_smul_visualMeasure e (hint η'), he, J]
  -- three orthogonal ones give the value
  let a : IdealSphere := ⟨![2, 0, 0, 0], by simp [formInner], by simp [formTrace]⟩
  let b : IdealSphere := ⟨![1, 1, 1, 0], by simp [formInner], by simp [formTrace]; norm_num⟩
  let c : IdealSphere := ⟨![1, 1, 0, 1], by simp [formInner], by simp [formTrace]; norm_num⟩
  have hsum : J a + J b + J c = 1 := by
    simp only [J]
    rw [← integral_add ((hint a).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hint b).integrable_of_hasCompactSupport (.of_compactSpace _)),
      ← integral_add (((hint a).fun_add (hint b)).integrable_of_hasCompactSupport
          (.of_compactSpace _)) ((hint c).integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)).trans
      (by simp : ∫ _ : IdealSphere, (1 : ℝ) ∂visualMeasure = 1)
    have h := θ.2.1
    have ht : θ.1 0 + θ.1 1 = 2 := θ.2.2
    have h0 : θ.1 0 = 2 - θ.1 1 := by linarith
    simp [a, b, c, formInner, h0] at h ⊢
    linear_combination -h
  have hJ3 : ∀ η, J η = 1 / 3 := fun η => by linarith [hJ η a, hJ η b, hJ η c]
  rw [hd] at hw
  simp only [formInner, d] at hw
  simp at hw
  have hw1 : w 1 = -w 0 := by linarith
  -- a form orthogonal to `(0, 1)` is a multiple of the deviation of an ideal point
  have hq : 0 ≤ -formInner w w := by
    simp only [formInner, hw1]
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3), sq_nonneg (w 0)]
  obtain hr | hr := hq.eq_or_lt
  · have h0 : w = 0 := by
      simp only [formInner, hw1] at hr
      funext k
      fin_cases k <;> simp [hw1] <;> nlinarith [sq_nonneg (w 2), sq_nonneg (w 3), sq_nonneg (w 0)]
    simp [h0, formInner]
  · set r := √(-formInner w w) with hr'
    have hr2 : r ^ 2 = -formInner w w := Real.sq_sqrt hq
    have hr0 : r ≠ 0 := by positivity
    let η : IdealSphere := ⟨d + r⁻¹ • w, by
      simp only [formInner, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw1] at hr2 ⊢
      simp
      field_simp
      linear_combination 2 * hr2, by
      rw [map_add, map_smul, smul_eq_mul, show formTrace w = w 0 + w 1 from rfl, hw1,
        add_neg_cancel, mul_zero, add_zero]
      show d 0 + d 1 = 2
      simp [d]
      norm_num⟩
    have hη : ∀ θ : IdealSphere, formInner w θ.1 ^ 2 = r ^ 2 * (formInner η.1 θ.1 - 1) ^ 2 :=
      fun θ => by
        have h1 := θ.formInner_default
        rw [hd] at h1
        have : formInner η.1 θ.1 = formInner d θ.1 + r⁻¹ * formInner w θ.1 := by
          simp [η, formInner]
          ring
        rw [this, h1]
        field_simp
        ring
    simp_rw [hη, integral_const_mul]
    rw [show ∫ θ : IdealSphere, (formInner η.1 θ.1 - 1) ^ 2 ∂visualMeasure = 1 / 3 from hJ3 η, hr2]
    ring

/-- The second moment of the Poisson kernel of a point. -/
theorem integral_formInner_sq (p : UpperHalfSpace3) {w : Fin 4 → ℝ}
    (hw : formInner (lorentzPoint p) w = 0) :
    ∫ θ, poisson p θ * (formInner w θ.1 / formInner (lorentzPoint p) θ.1) ^ 2 ∂visualMeasure =
      -formInner w w / 3 := by
  obtain ⟨g, hg⟩ := p.exists_smul_eq_default
  obtain ⟨e, he⟩ : ∃ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, e default = p :=
    ⟨toIsometryEquiv g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  subst he
  have hc : Continuous fun θ : IdealSphere =>
      (formInner w θ.1 / formInner (lorentzPoint (e default)) θ.1) ^ 2 :=
    ((continuous_formInner continuous_const IdealSphere.continuous_val).div (by fun_prop)
      fun θ => (θ.formInner_pos _).ne').pow 2
  have hw' : formAction e (formAction e⁻¹ w) = w := by
    simpa using formAction_inv_apply e⁻¹ w
  rw [← hw', ← formAction_lorentzPoint, formInner_formAction] at hw
  rw [← integral_smul_visualMeasure e hc]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)).trans
    ((integral_formInner_sq_default hw).trans (by rw [← formInner_formAction e, hw']))
  have lin : ∀ x : Fin 4 → ℝ, formInner (formAction e x) (e • θ).1 =
      2 / formTrace (formAction e θ.1) * formInner x θ.1 := fun x => by
    rw [IdealSphere.coe_smul, ← formBilin_apply, map_smul, smul_eq_mul, formBilin_apply,
      formInner_formAction]
  conv_lhs => rw [← hw', ← formAction_lorentzPoint]
  rw [lin, lin, θ.formInner_default, mul_one]
  rw [mul_div_cancel_left₀ _ (div_ne_zero two_ne_zero
    (IdealSphere.formTrace_formAction_pos e θ).ne')]

namespace IdealSphere

/-- The point at signed distance `log t` from `(0, 1)` on the line towards an ideal point. -/
theorem exists_lorentzPoint_eq (η : IdealSphere) {t : ℝ} (ht : 0 < t) :
    ∃ p : UpperHalfSpace3,
      lorentzPoint p = t⁻¹ • lorentzPoint default + ((t - t⁻¹) / 2) • η.1 := by
  obtain ⟨g, hg, hgη⟩ := exists_smul_top η
  have htop : formAction (toIsometryEquiv g) top.1 = η.1 := by
    have h := half_formTrace_formAction (toIsometryEquiv g) top.1
    rw [← map_inv, toIsometryEquiv_apply, inv_smul_eq_iff.2 hg.symm, top.formInner_default] at h
    rw [← hgη, coe_smul, show formTrace (formAction (toIsometryEquiv g) top.1) = 2 by linarith,
      div_self two_ne_zero, one_smul]
  refine ⟨toIsometryEquiv g (axisPoint t ht), ?_⟩
  rw [← formAction_lorentzPoint, ← htop]
  conv_rhs => rw [← hg, ← toIsometryEquiv_apply, ← formAction_lorentzPoint, ← map_smul,
    ← map_smul, ← map_add]
  congr 1
  funext k
  fin_cases k <;> simp [lorentzPoint_eq, default_eq, axisPoint, top]; field_simp

end IdealSphere

/-- The round measure is the one probability measure to which every Poisson kernel is a probability
density. -/
theorem eq_visualMeasure_of_lintegral_poisson (ν : Measure IdealSphere) [IsProbabilityMeasure ν]
    (h : ∀ p, ∫⁻ θ, ENNReal.ofReal (poisson p θ) ∂ν = 1) : ν = visualMeasure := by
  -- the kernels of the points at height `n` over `η` are symmetric and concentrate at `η`
  obtain ⟨K, hK⟩ : ∃ K : ℕ → IdealSphere → IdealSphere → ℝ, ∀ n η θ, K n η θ =
      ((((n : ℝ) + 2)⁻¹ + (((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹) / 2 * formInner η.1 θ.1) ^ 2)⁻¹ :=
    ⟨_, fun _ _ _ => rfl⟩
  have hKP : ∀ n η, ∃ p, K n η = poisson p := fun n η => by
    obtain ⟨p, hp⟩ := η.exists_lorentzPoint_eq (t := (n : ℝ) + 2) (by positivity)
    refine ⟨p, funext fun θ => ?_⟩
    have h1 : formInner (lorentzPoint p) θ.1 =
        ((n : ℝ) + 2)⁻¹ * formInner (lorentzPoint default) θ.1 +
          (((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹) / 2 * formInner η.1 θ.1 := by
      rw [← formBilin_apply, hp, map_add, map_smul, map_smul]
      rfl
    rw [hK, poisson, h1, θ.formInner_default, mul_one]
  have hKsymm : ∀ n η θ, K n η θ = K n θ η := fun n η θ => by
    simp [hK, formInner, mul_comm, add_comm]
  have hKc : ∀ n, Continuous (Function.uncurry (K n)) := fun n => by
    have hne : ∀ q : IdealSphere × IdealSphere, ((((n : ℝ) + 2)⁻¹ +
        (((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹) / 2 * formInner q.1.1 q.2.1) ^ 2) ≠ 0 := fun q => by
      obtain ⟨p, hp⟩ := hKP n q.1
      have := poisson_pos p q.2
      rw [← congrFun hp, hK] at this
      exact fun h => by simp [h] at this
    refine Continuous.congr (Continuous.inv₀ ?_ hne) fun q => (hK n q.1 q.2).symm
    refine (continuous_const.add (continuous_const.mul ?_)).pow 2
    have hc : ∀ i, Continuous fun q : IdealSphere × IdealSphere => q.1.1 i := fun i =>
      (continuous_apply i).comp (IdealSphere.continuous_val.comp continuous_fst)
    have hd : ∀ i, Continuous fun q : IdealSphere × IdealSphere => q.2.1 i := fun i =>
      (continuous_apply i).comp (IdealSphere.continuous_val.comp continuous_snd)
    exact (((((hc 0).mul (hd 1)).add ((hc 1).mul (hd 0))).div_const 2).sub
      ((hc 2).mul (hd 2))).sub ((hc 3).mul (hd 3))
  have hK1 : ∀ n η, ∫ θ, K n η θ ∂visualMeasure = 1 ∧ ∫ θ, K n η θ ∂ν = 1 := fun n η => by
    obtain ⟨p, hp⟩ := hKP n η
    refine ⟨by rw [hp, integral_poisson], ?_⟩
    rw [hp, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ => (poisson_pos p θ).le)
      (Continuous.uncurry_left p continuous_poisson).aestronglyMeasurable, h p,
      ENNReal.toReal_one]
  have hK0 : ∀ n η θ, 0 ≤ K n η θ := fun n η θ => by rw [hK]; positivity
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let A : ℕ → IdealSphere → ℝ := fun n θ => ∫ η, K n θ η * f η ∂visualMeasure
  have hI : ∀ n θ, Integrable (fun η => K n θ η * f η) visualMeasure := fun n θ =>
    (((hKc n).comp (Continuous.prodMk_right θ)).mul f.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hI' : ∀ n θ, Integrable (K n θ) visualMeasure := fun n θ =>
    ((hKc n).comp (Continuous.prodMk_right θ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- the averages have the integral of `f` against the round measure
  have hA : ∀ n, ∫ θ, A n θ ∂ν = ∫ η, f η ∂visualMeasure := fun n => by
    have hc : Continuous fun q : IdealSphere × IdealSphere => K n q.1 q.2 * f q.2 :=
      (hKc n).mul (f.continuous.comp continuous_snd)
    rw [integral_integral_swap_of_hasCompactSupport hc (.of_compactSpace _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp_rw [integral_mul_const, hKsymm n _ η, (hK1 n η).2, one_mul]
  -- and tend to `f`
  have hbound : ∀ n θ, ‖A n θ‖ ≤ ‖f‖ := fun n θ => by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ η, ‖K n θ η * f η‖ ∂visualMeasure
        ≤ ∫ η, K n θ η * ‖f‖ ∂visualMeasure :=
          integral_mono (hI n θ).norm ((hI' n θ).mul_const _) fun η => by
            rw [norm_mul, Real.norm_of_nonneg (hK0 n θ η)]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm η) (hK0 n θ η)
      _ = ‖f‖ := by rw [integral_mul_const, (hK1 n θ).1, one_mul]
  have hlim : ∀ θ, Filter.Tendsto (fun n => A n θ) Filter.atTop (𝓝 (f θ)) := fun θ => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ η, ε / 2 ≤ |f η - f θ| → δ ≤ formInner θ.1 η.1 := by
      let S : Set IdealSphere := {η | ε / 2 ≤ |f η - f θ|}
      rcases S.eq_empty_or_nonempty with hS | hS
      · exact ⟨1, one_pos, fun η hη => absurd (hS ▸ (hη : η ∈ S)) (notMem_empty η)⟩
      · obtain ⟨η₀, hη₀, hmin⟩ := (isClosed_le continuous_const
          (by fun_prop)).isCompact.exists_isMinOn hS
          (f := fun η => formInner θ.1 η.1)
          (continuous_formInner continuous_const IdealSphere.continuous_val).continuousOn
        refine ⟨_, (formInner_nonneg θ.isConeForm η₀.isConeForm).lt_of_ne' fun h0 => ?_,
          fun η hη => hmin hη⟩
        rw [← IdealSphere.eq_of_formInner_eq_zero h0] at hη₀
        simp only [mem_ofPred_eq, sub_self, abs_zero] at hη₀
        linarith
    -- away from `θ` the kernel tends to zero
    have hsmall : Filter.Tendsto (fun n : ℕ => 2 * ‖f‖ * (((n : ℝ) + 1) * δ / 2) ^ (-2 : ℤ))
        Filter.atTop (𝓝 0) := by
      have := ((((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const hδ).atTop_div_const two_pos)
      simpa using ((tendsto_zpow_atTop_zero (by norm_num : (-2 : ℤ) < 0)).comp this).const_mul
        (2 * ‖f‖)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsmall (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hN' : 2 * ‖f‖ * (((n : ℝ) + 1) * δ / 2) ^ (-2 : ℤ) < ε / 2 :=
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn)
    have hpt : ∀ η, |K n θ η * f η - K n θ η * f θ| ≤
        K n θ η * (ε / 2) + 2 * ‖f‖ * (((n : ℝ) + 1) * δ / 2) ^ (-2 : ℤ) := fun η => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hK0 n θ η)]
      rcases lt_or_ge (|f η - f θ|) (ε / 2) with h1 | h1
      · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1.le (hK0 n θ η)) ?_
        positivity
      · refine le_add_of_nonneg_of_le (mul_nonneg (hK0 n θ η) (by positivity)) ?_
        have hf2 : |f η - f θ| ≤ 2 * ‖f‖ := by
          have h1 := f.norm_coe_le_norm η
          have h2 := f.norm_coe_le_norm θ
          rw [Real.norm_eq_abs] at h1 h2
          linarith [abs_sub (f η) (f θ)]
        have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
        have hle : ((n : ℝ) + 1) * δ / 2 ≤ ((n : ℝ) + 2)⁻¹ +
            (((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹) / 2 * formInner θ.1 η.1 := by
          have h3 := hδ' η h1
          have h4 : 0 ≤ ((n : ℝ) + 2)⁻¹ := by positivity
          nlinarith [mul_le_mul (show (n : ℝ) + 1 ≤ ((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹ by linarith)
            h3 hδ.le (by linarith)]
        rw [mul_comm, _root_.zpow_neg]
        refine mul_le_mul hf2 ?_ (hK0 n θ η) (by positivity)
        rw [hK]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
    have heq : A n θ - f θ = ∫ η, (K n θ η * f η - K n θ η * f θ) ∂visualMeasure := by
      rw [integral_sub (hI n θ) ((hI' n θ).mul_const _), integral_mul_const, (hK1 n θ).1, one_mul]
    rw [Real.dist_eq, heq]
    refine abs_integral_le_integral_abs.trans_lt ((integral_mono
      ((hI n θ).sub ((hI' n θ).mul_const _)).abs
      (((hI' n θ).mul_const _).add (integrable_const _)) hpt).trans_lt ?_)
    simp only [Pi.add_apply]
    rw [integral_add ((hI' n θ).mul_const _) (integrable_const _), integral_mul_const,
      (hK1 n θ).1, integral_const, probReal_univ, one_smul, one_mul]
    linarith
  have hAc : ∀ n, AEStronglyMeasurable (A n) ν := fun n =>
    (((hKc n).mul (f.continuous.comp continuous_snd)).stronglyMeasurable.integral_prod_right'
      (ν := visualMeasure)).aestronglyMeasurable
  have ht := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => ‖f‖) hAc
    (integrable_const _) (fun n => Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall hlim)
  simp only [hA] at ht
  exact (tendsto_const_nhds_iff.1 ht).symm

/-- The round measure is the one probability measure carried by every isometry to itself times the
Poisson kernel of the image of `(0, 1)`. -/
theorem eq_visualMeasure_of_map_smul (μ : Measure IdealSphere) [IsProbabilityMeasure μ]
    (h : ∀ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3,
      μ.map (e • ·) = μ.withDensity fun θ => ENNReal.ofReal (poisson (e default) θ)) :
    μ = visualMeasure := by
  refine eq_visualMeasure_of_lintegral_poisson μ fun p => ?_
  obtain ⟨g, hg⟩ := p.exists_smul_eq_default
  have h1 := congrArg (fun m : Measure IdealSphere => m univ) (h (toIsometryEquiv g⁻¹))
  rw [Measure.map_apply (measurable_const_smul _) MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, toIsometryEquiv_apply,
    inv_smul_eq_iff.2 hg.symm] at h1
  exact h1.symm

end Canon.UpperHalfSpace3

end
