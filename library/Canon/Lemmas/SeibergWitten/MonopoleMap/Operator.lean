/-
The linearised Seiberg-Witten operator as a bounded operator from `L²_1` to `L²`.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Canon.SeibergWitten.Linearization

/-!
# The linearised operator on a closed three-manifold

On a closed three-manifold with a frame, for a smooth field without zeros, the linearised operator
of the configuration `(0, A₀)` has continuous coefficients and the dependence on the configuration
is bilinear with continuous coefficients.  So `T_(ψ,A)` is a bounded operator from `L²_1` to `L²`,
affine in the configuration.

## Main results

* `SeibergWitten.exists_linearizationLp`: the bounded operator.
* `SeibergWitten.injective_lpToGerm`: square integrable classes inject into classes of functions.
* `SeibergWitten.bijective_of_isNondegenerate`: at a non-degenerate monopole it is bijective.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeibergWitten

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The operator of the configuration `(0, A₀)` has continuous coefficients. -/
theorem continuous_linearizationSymbol_zero (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    Continuous fun x => linearizationSymbol he u x 0 0 J := by
  have hdir := contMDiff_direction he u hu hu0
  have hn : Continuous (direction he u) := hdir.continuous
  have hdn : ∀ i, Continuous (frameDeriv e i fun y => imQ (direction he u y)) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
      (imQCLM.contMDiff.comp hdir) (m := ∞) (by exact_mod_cast le_top)
  have hs := continuous_spinCoeff he
  have hdiv : ∀ i, Continuous (frameDivergence he i) := continuous_frameDivergence he
  have hc : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  have hq : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hn
  have h0 : ∀ v : Fin 3 → ℝ, clifford v 0 = 0 := fun v => mul_zero _
  have hre : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
  refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_pi fun k => ?_) ?_)
  · simp only [linearizationSpinor, dirac, spinorDeriv, clifford, spinorSMul]
    fun_prop
  · simp only [linearizationForm, quadraticPolar_im, h0]
    simp only [spinorInner, zero_mul, mul_zero, Quaternion.re_zero]
    fun_prop
  · simp only [linearizationFunction, spinorInner, spinorSMul, zero_mul, star_zero, mul_zero,
      Quaternion.re_zero]
    fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The bilinear part of the linearised operator has continuous coefficients. -/
theorem continuous_linearizationCross_direction (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    Continuous fun x => linearizationCross (direction he u x) := by
  have hq : Continuous fun x => imQ (direction he u x) :=
    continuous_imQ.comp (contMDiff_direction he u hu hu0).continuous
  refine continuous_toContinuousLinearMap fun p => continuous_toContinuousLinearMap fun q => ?_
  simp only [linearizationCross_apply, linearizationCrossFun, quadraticPolar_im, spinorInner]
  have hre : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
  simp only [spinorSMul, clifford]
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The part of degree two of the Seiberg-Witten map has continuous coefficients. -/
theorem continuous_monopoleQuadratic_direction (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    Continuous fun x => monopoleQuadratic (direction he u x) := by
  have hq : Continuous fun x => imQ (direction he u x) :=
    continuous_imQ.comp (contMDiff_direction he u hu hu0).continuous
  refine continuous_toContinuousLinearMap fun p => continuous_toContinuousLinearMap fun q => ?_
  have hre : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
  simp only [monopoleQuadratic_apply, linearizationCross_apply, linearizationCrossFun,
    quadraticPolar_im, spinorInner, spinorSMul, clifford, tripleToPair_apply, pairToTriple_apply]
  fun_prop

end Coefficients

/-- A square integrable class as a class of functions modulo equality almost everywhere. -/
def lpToGerm {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure X) : Lp V 2 μ →ₗ[ℝ] (ae μ).Germ V where
  toFun f := ((⇑f : X → V) : (ae μ).Germ V)
  map_add' f g := by
    rw [← Germ.coe_add]
    exact Germ.coe_eq.2 (Lp.coeFn_add f g)
  map_smul' c f := by
    rw [← Germ.coe_smul]
    exact Germ.coe_eq.2 (Lp.coeFn_smul c f)

theorem injective_lpToGerm {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure X) : Function.Injective (lpToGerm (V := V) μ) :=
  fun _ _ h => Lp.ext (Germ.coe_eq.1 h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The linearised operator from `L²_1` to `L²`**, affine in the configuration: `T₀` is the
operator of `(0, A₀)` and `B` the bilinear part. -/
theorem exists_linearizationLp (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ (T₀ : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) 2 (frameVolume e))
      (B : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) 2 (frameVolume e)),
      (∀ J, ⇑(T₀ J) =ᵐ[frameVolume e] fun x => linearizationSymbol he u x 0 0 (J.1 x)) ∧
      (∀ c J, ⇑(B c J) =ᵐ[frameVolume e]
        fun x => linearizationCross (direction he u x) (c.1 x).1 (J.1 x).1) ∧
      ∀ c J, linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
        lpToGerm (frameVolume e) (T₀ J + B c J) := by
  have hA : Continuous fun x => LinearMap.toContinuousLinearMap (linearizationAt he u x 0 0) :=
    continuous_toContinuousLinearMap fun J => continuous_linearizationSymbol_zero he hu hu0 J
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) hA
  obtain ⟨B, hB⟩ := exists_bilinLp hE he (continuous_linearizationCross_direction he hu hu0)
  refine ⟨T.comp (frameSobolevJets _ he).subtypeL, B, fun J => hT J.1, hB, fun c J => ?_⟩
  refine Germ.coe_eq.2 ?_
  filter_upwards [Lp.coeFn_add (T J.1) (B c J), hT J.1, hB c J] with x h1 h2 h3
  show linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2 (J.1 x) =
    (T J.1 + B c J : Lp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) 2 (frameVolume e)) x
  rw [h1, Pi.add_apply, h2, h3]
  exact linearizationSymbol_eq_add_cross he u x _ _ _

omit [T2Space M] [CompactSpace M] in
/-- **At a non-degenerate monopole the operator is a bijection.** -/
theorem bijective_of_isNondegenerate {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (hc : IsNondegenerate he u η c)
    {T : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) 2 (frameVolume e)}
    (hT : ∀ J, linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
      lpToGerm (frameVolume e) (T J)) :
    Function.Bijective T := by
  obtain ⟨-, -, hinj, hrange⟩ := hc
  refine ⟨fun J K h => hinj (by rw [hT, hT, h]), fun f => ?_⟩
  have hf : lpToGerm (frameVolume e) f ∈
      squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := ⟨f, rfl⟩
  rw [← hrange] at hf
  obtain ⟨J, hJ⟩ := hf
  exact ⟨J, injective_lpToGerm _ (by rw [← hT, hJ])⟩

end SeibergWitten
