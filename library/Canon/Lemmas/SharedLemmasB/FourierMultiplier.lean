import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.PhaseCalculus
import Canon.Skein.Cluster.QuantumEnsemble.Intertwiner
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier multipliers and translations

## Main results

* `SharedLemmasB.logFeedFourierMultiplier_eq_translation`: the Fourier multiplier of a character is a
  translation.
* `SharedLemmasB.functionalCalculus_translation`: the functions of the generator of a group of
  translations are Fourier multipliers.
-/

namespace SharedLemmasB

open MeasureTheory Schrodinger ClusterAlgebra
open scoped BoundedContinuousFunction FourierTransform RealInnerProductSpace SchwartzMap

/-- The Fourier transform takes a translation to the multiplication by a character. -/
theorem fourierTransform_translation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) {m : C(E, Circle)}
    (hm : ∀ ξ, m ξ = 𝐞 ⟪v, ξ⟫) (h : Lp ℂ 2 (volume : Measure E)) :
    Lp.fourierTransformₗᵢ E ℂ
        (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v) h) =
      Lp.circleMul m (Lp.fourierTransformₗᵢ E ℂ h) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on h (isClosed_eq ((LinearIsometryEquiv.continuous _).comp
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
        (measurePreserving_add_right volume v)).continuous) (by fun_prop)) fun f => ?_
  have h1 : Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)
      (f.toLp 2 volume) = (f.compSubConstCLM ℂ (-v)).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2 volume)
        (measurePreserving_add_right volume v),
      (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp 2 volume), (f.compSubConstCLM ℂ (-v)).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply, Function.comp_apply, sub_neg_eq_add]
  change 𝓕 (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)
    (f.toLp 2 volume)) = Lp.circleMul m (𝓕 (f.toLp 2 volume))
  rw [h1, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_circleMul_apply m ((𝓕 f).toLp 2 volume), (𝓕 f).coeFn_toLp 2 volume,
    (𝓕 (f.compSubConstCLM ℂ (-v))).coeFn_toLp 2 volume] with ξ h2 h3 h4
  rw [h2, h3, h4, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hm]
  have h5 := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E)
    (f : E → ℂ) v) ξ
  refine Eq.trans ?_ h5
  refine congrArg (fun g : E → ℂ => 𝓕 g ξ) (funext fun x => ?_)
  simp

variable {I : Type} [Fintype I]

/-- The Fourier multiplier of a character is a translation. -/
theorem logFeedFourierMultiplier_eq_translation (v : I → ℝ) {m : C(EuclideanSpace ℝ I, Circle)}
    (hm : ∀ ξ, m ξ = 𝐞 (∑ i, v i * ξ i)) (h : L2 I) :
    logFeedFourierMultiplier m h = translation v h := by
  set e := MeasurableEquiv.toLp 2 (I → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp I
  have hv : ∀ ξ, m ξ = 𝐞 ⟪WithLp.toLp 2 v, ξ⟫ := fun ξ => by
    rw [hm, PiLp.inner_apply]
    simp [mul_comm]
  change Lp.compMeasurableEquiv e he ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).symm
    (Lp.circleMul m (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ
      ((Lp.compMeasurableEquiv e he).symm h)))) = _
  rw [← fourierTransform_translation _ hv, LinearIsometryEquiv.symm_apply_apply]
  change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving _ _
    (Lp.compMeasurePreserving e.symm he.symm h)) = Lp.compMeasurePreserving _ _ h
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  rfl

/-- The translations by the multiples of a vector are a unitary group. -/
theorem unitaryGroup_translation (v : I → ℝ) :
    UnitaryGroup fun t : ℝ => translation (t • v) := by
  refine (funext fun t => ?_ : _ = fun t : ℝ => translation (t • v)) ▸
    unitaryGroup_phase_translation 0 v 0 (by simp)
  ext x : 1
  refine Lp.ext ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_phase ⟨fun x => t * (0 : (I → ℝ) →L[ℝ] ℝ) x + t ^ 2 * 0, by fun_prop⟩
    (translation (t • v) x)] with a h1
  rw [h1]
  simp

/-- The functions of the generator of a group of translations are Fourier multipliers. -/
theorem functionalCalculus_translation (v : I → ℝ) {F : ℝ →ᵇ ℂ}
    {m : C(EuclideanSpace ℝ I, Circle)} (hm : ∀ ξ, (m ξ : ℂ) = F (2 * Real.pi * ∑ i, v i * ξ i))
    (h : L2 I) :
    (unitaryGroup_translation v).functionalCalculus F h = logFeedFourierMultiplier m h := by
  set e := MeasurableEquiv.toLp 2 (I → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp I
  let T := Lp.compMeasurableEquiv e he
  let S : L2 I ≃ₗᵢ[ℂ] L2 I :=
    T.symm.trans ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).trans T)
  have hS (n : C(EuclideanSpace ℝ I, Circle)) (x : L2 I) :
      (S (logFeedFourierMultiplier n x) : (I → ℝ) → ℂ) =ᵐ[volume] fun ξ =>
        n (WithLp.toLp 2 ξ) * S x ξ := by
    have h1 : S (logFeedFourierMultiplier n x) =
        T (Lp.circleMul n (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ (T.symm x))) := by
      change T (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ (T.symm (T
        ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).symm _)))) = _
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [h1]
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.circleMul n
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ (T.symm x))) he,
      he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_circleMul_apply n
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ (T.symm x))),
      Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ (T.symm x)) he]
      with ξ h2 h3 h4
    exact (h2.trans h3).trans (congrArg _ h4.symm)
  let φ : (I → ℝ) →L[ℝ] ℝ := (2 * Real.pi) • ∑ i, v i • ContinuousLinearMap.proj i
  have hφ (ξ : I → ℝ) : φ ξ = 2 * Real.pi * ∑ i, v i * ξ i := by simp [φ]
  have hQ : UnitaryGroup fun t : ℝ => phase (I := I) (t • (φ : C(I → ℝ, ℝ))) := by
    refine (funext fun t => ?_ : _ = fun t : ℝ => phase (I := I) (t • (φ : C(I → ℝ, ℝ)))) ▸
      unitaryGroup_phase_translation φ 0 0 (by simp)
    ext x : 1
    refine Lp.ext ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_phase ⟨fun x => t * φ x + t ^ 2 * 0, by fun_prop⟩
      (translation (t • (0 : I → ℝ)) x), coeFn_translation (t • (0 : I → ℝ)) x,
      coeFn_phase (t • (φ : C(I → ℝ, ℝ))) x] with a h1 h2 h3
    rw [h1, h2, h3]
    simp
  refine S.injective (Lp.ext ?_)
  have h1 : S ((unitaryGroup_translation v).functionalCalculus F h) =
      hQ.functionalCalculus F (S h) := by
    rw [UnitaryGroup.functionalCalculus_eq_calculus, UnitaryGroup.functionalCalculus_eq_calculus]
    refine (unitaryGroup_translation v).intertwine_calculus hQ (S : L2 I →L[ℂ] L2 I)
      (fun t x => Lp.ext ?_) F h
    let n : C(EuclideanSpace ℝ I, Circle) := ⟨fun ξ => 𝐞 (∑ i, (t • v) i * ξ i), by fun_prop⟩
    rw [← logFeedFourierMultiplier_eq_translation (t • v) (m := n) fun ξ => rfl]
    filter_upwards [hS n x, coeFn_phase (t • (φ : C(I → ℝ, ℝ))) (S x)] with ξ h1 h2
    refine h1.trans (Eq.trans (congrArg (· * S x ξ) ?_) h2.symm)
    change ((𝐞 (∑ i, (t • v) i * ξ i) : Circle) : ℂ) = Complex.exp ((t * φ ξ : ℝ) * Complex.I)
    rw [Real.fourierChar_apply, hφ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 3
    ring
  rw [h1]
  filter_upwards [coeFn_functionalCalculus_phase hQ (fun t => rfl) F (S h), hS m h] with ξ h2 h3
  rw [h2, h3, hm]
  exact congrArg (F · * S h ξ) (hφ ξ)

end SharedLemmasB
