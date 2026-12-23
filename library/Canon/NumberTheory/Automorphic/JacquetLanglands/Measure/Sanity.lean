import Canon.NumberTheory.Automorphic.JacquetLanglands.Measure
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.ZMod

noncomputable section

open MeasureTheory Module Complex
open scoped NNReal ENNReal FourierTransform Real

namespace Algebra.IsQuadraticOrQuaternion

/-- A field is not one of the four algebras over itself (it has dimension 1). -/
theorem not_self (F : Type*) [Field F] : ¬ IsQuadraticOrQuaternion F F := by
  have h1 : finrank F F = 1 := Module.finrank_self F
  rintro (⟨e⟩ | ⟨-, h2, -⟩ | ⟨-, -, h4⟩ | ⟨e⟩)
  · have := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, h1] at this
    omega
  · omega
  · omega
  · have := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_matrix, h1] at this
    simp at this

/-- `ℂ` is a separable quadratic extension of `ℝ` (case (ii)). -/
theorem real_complex : IsQuadraticOrQuaternion ℝ ℂ :=
  .field (Field.toIsField ℂ) Complex.finrank_real_complex inferInstance

end Algebra.IsQuadraticOrQuaternion

namespace Algebra.StandardInvolution

variable {F : Type*} [Field F]

/-- `M(2, F)` has the standard involution `x ↦ tr(x) - x = adj(x)`, with `τ = tr`, `ν = det`. -/
theorem exists_matrix : ∃ s : StandardInvolution F (Matrix (Fin 2) (Fin 2) F),
    ∀ x, s.conj x = x.adjugate ∧ s.trace x = x.trace ∧ s.norm x = x.det := by
  refine ⟨{ conj := (Algebra.linearMap F _).comp (Matrix.traceLinearMap (Fin 2) F F) -
                LinearMap.id
            trace := Matrix.traceLinearMap (Fin 2) F F
            norm := Matrix.detMonoidHom
            conj_one := ?_, conj_mul := ?_, conj_conj := ?_, add_conj := ?_, mul_conj := ?_,
            conj_mul_self := ?_ }, ?_⟩ <;>
    intros <;>
    first
    | (refine ⟨?_, rfl, rfl⟩
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply])
    | (ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
           Matrix.algebraMap_matrix_apply] <;> ring)

/-- Every standard involution of `M(2, F)` has reduced trace the trace and reduced norm the
determinant. -/
theorem trace_norm_matrix (s : StandardInvolution F (Matrix (Fin 2) (Fin 2) F))
    (x : Matrix (Fin 2) (Fin 2) F) : s.trace x = x.trace ∧ s.norm x = x.det := by
  have key : ∀ y, y * y + algebraMap F _ (s.norm y) = s.trace y • y := fun y => by
    have h := congrArg (y * ·) (s.add_conj y)
    simp only [mul_add, s.mul_conj] at h
    rw [h, Algebra.smul_def, Algebra.commutes]
  have t00 : s.trace !![1, 0; 0, 0] = 1 := by
    have a := congrFun (congrFun (key !![1, 0; 0, 0]) 0) 0
    have b := congrFun (congrFun (key !![1, 0; 0, 0]) 1) 1
    simp [Matrix.algebraMap_matrix_apply] at a b
    linear_combination b - a
  have t11 : s.trace !![0, 0; 0, 1] = 1 := by
    have a := congrFun (congrFun (key !![0, 0; 0, 1]) 1) 1
    have b := congrFun (congrFun (key !![0, 0; 0, 1]) 0) 0
    simp [Matrix.algebraMap_matrix_apply] at a b
    linear_combination b - a
  have t01 : s.trace !![0, 1; 0, 0] = 0 := by
    have a := congrFun (congrFun (key !![0, 1; 0, 0]) 0) 1
    simp [Matrix.algebraMap_matrix_apply] at a
    exact a.symm
  have t10 : s.trace !![0, 0; 1, 0] = 0 := by
    have a := congrFun (congrFun (key !![0, 0; 1, 0]) 1) 0
    simp [Matrix.algebraMap_matrix_apply] at a
    exact a.symm
  have hx : x = x 0 0 • !![1, 0; 0, 0] + x 0 1 • !![0, 1; 0, 0] + x 1 0 • !![0, 0; 1, 0] +
      x 1 1 • !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have ht : s.trace x = x.trace := by
    rw [Matrix.trace_fin_two]
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul, t00, t01, t10, t11]
    ring
  refine ⟨ht, ?_⟩
  have hc : s.conj x = algebraMap F _ (s.trace x) - x := eq_sub_of_add_eq' (s.add_conj x)
  have h := s.mul_conj x
  rw [hc, ht] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply, Matrix.trace_fin_two,
    mul_sub] at h00
  rw [Matrix.det_fin_two]
  linear_combination -h00

variable (F) in
/-- The standard involution of `M(2, F)`: `ι` the adjugate `x ↦ tr(x) - x`, `τ = tr`, `ν = det`
(case (iv) of Jacquet–Langlands §1).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1). -/
def matrix : StandardInvolution F (Matrix (Fin 2) (Fin 2) F) where
  conj := (Algebra.linearMap F _).comp (Matrix.traceLinearMap (Fin 2) F F) - LinearMap.id
  trace := Matrix.traceLinearMap (Fin 2) F F
  norm := Matrix.detMonoidHom
  conj_one := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.algebraMap_matrix_apply] <;> norm_num
  conj_mul := by
    intro x y; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
        Matrix.algebraMap_matrix_apply] <;> ring
  conj_conj := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply] <;> ring
  add_conj := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply, add_comm]
  mul_conj := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
        Matrix.algebraMap_matrix_apply] <;> ring
  conj_mul_self := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
        Matrix.algebraMap_matrix_apply] <;> ring

/-- The involution of `matrix F` is the adjugate. -/
theorem matrix_conj (x : Matrix (Fin 2) (Fin 2) F) : (matrix F).conj x = x.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrix, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply]

/-- Instance: `K = M(2, ℚ)` over `F = ℚ` (case (iv) of §1), `ι` the adjugate, `τ` the trace and
`ν` the determinant.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-reduced-trace-and-reduced-norm. -/
def matrixRat : StandardInvolution ℚ (Matrix (Fin 2) (Fin 2) ℚ) := matrix ℚ

end Algebra.StandardInvolution

namespace WeilRep

section General

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] [TopologicalSpace K] [MeasurableSpace K]

/-- Self-duality is the source's `Φ(0) = ∫ Φ'(x) dx` for the Fourier transform `Φ'`. -/
theorem isSelfDualFor_iff (ψ : AddChar F Circle) (τ : K →ₗ[F] F) (μ : Measure K) :
    μ.IsSelfDualFor ψ τ ↔ μ.IsAddHaarMeasure ∧ ∀ Φ : K → ℂ, Continuous Φ → Integrable Φ μ →
      Integrable (fourierTransform ψ τ μ Φ) μ → ∫ x, fourierTransform ψ τ μ Φ x ∂μ = Φ 0 := by
  have e : ∀ Φ, fourierTransform ψ τ μ Φ = fun x => ∫ y, (ψ (τ (x * y)) : ℂ) * Φ y ∂μ :=
    fun Φ => funext fun x => integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  simp only [e]
  rfl

/-- `selfDualMeasure ψ τ` is self-dual whenever some measure is. -/
theorem isSelfDualFor_selfDualMeasure (ψ : AddChar F Circle) (τ : K →ₗ[F] F)
    (h : ∃ μ : Measure K, μ.IsSelfDualFor ψ τ) : (selfDualMeasure ψ τ).IsSelfDualFor ψ τ := by
  rw [selfDualMeasure, dif_pos h]
  exact h.choose_spec

omit [TopologicalSpace K] in
/-- `Φ'` is Mathlib's Fourier integral `VectorFourier.fourierIntegral` for the character `ψ` and
the pairing `(y, x) ↦ τ(xy)`, evaluated at `-x` (Mathlib integrates against `ψ(-⟨y, x⟩)`). -/
theorem fourierTransform_eq_fourierIntegral (ψ : AddChar F Circle) (τ : K →ₗ[F] F)
    (μ : Measure K) (Φ : K → ℂ) (x : K) :
    fourierTransform ψ τ μ Φ x =
      VectorFourier.fourierIntegral ψ μ ((LinearMap.mul F K).flip.compr₂ τ) Φ (-x) := by
  simp only [fourierTransform, VectorFourier.fourierIntegral, LinearMap.compr₂_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', map_neg, neg_neg, Circle.smul_def,
    smul_eq_mul, mul_comm (Φ _)]
  rfl

end General

section Trivial

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalAddGroup K]

/-- For the trivial character no measure is self-dual, as soon as `K` has a compact open set
`U ∋ 0` and a translate `a + U ∌ 0` (the test function `1_U - 1_{a+U}` has `Φ' = 0`, `Φ(0) = 1`). -/
theorem not_isSelfDualFor_one (τ : K →ₗ[F] F) {U : Set K} (hU : IsClopen U)
    (hUc : IsCompact U) (h0 : (0 : K) ∈ U) {a : K} (ha : -a ∉ U) (μ : Measure K) :
    ¬ μ.IsSelfDualFor (1 : AddChar F Circle) τ := by
  rintro ⟨hH, h⟩
  set V : Set K := (fun x => -a + x) ⁻¹' U with hVdef
  have hV : IsClopen V := hU.preimage (continuous_const.add continuous_id)
  have hμV : μ V = μ U := measure_preimage_add μ (-a) U
  have hUf : μ U ≠ ∞ := hUc.measure_lt_top.ne
  set f : K → ℂ := U.indicator (fun _ => 1) - V.indicator (fun _ => 1) with hf
  have hfc : Continuous f :=
    (hU.continuous_indicator continuous_const).sub (hV.continuous_indicator continuous_const)
  have hfi : Integrable f μ :=
    ((integrable_indicator_iff hU.isOpen.measurableSet).2 (integrableOn_const hUf)).sub
      ((integrable_indicator_iff hV.isOpen.measurableSet).2 (integrableOn_const (hμV ▸ hUf)))
  have hint : ∫ y, f y ∂μ = 0 := by
    rw [hf]
    simp only [Pi.sub_apply]
    rw [integral_sub
      ((integrable_indicator_iff hU.isOpen.measurableSet).2 (integrableOn_const hUf))
      ((integrable_indicator_iff hV.isOpen.measurableSet).2 (integrableOn_const (hμV ▸ hUf))),
      integral_indicator_const _ hU.isOpen.measurableSet,
      integral_indicator_const _ hV.isOpen.measurableSet,
      Measure.real, Measure.real, hμV, sub_self]
  have hinner : (fun x => ∫ y, ((1 : AddChar F Circle) (τ (x * y)) : ℂ) * f y ∂μ) = 0 := by
    funext x
    simp only [AddChar.one_apply, Circle.coe_one, one_mul, hint, Pi.zero_apply]
  have key := h f hfc hfi (by rw [hinner]; exact integrable_zero _ _ _)
  rw [hinner] at key
  have h0V : (0 : K) ∉ V := by simpa [hVdef] using ha
  simp [hf, h0, h0V] at key

/-- Degenerate case: for the trivial character `selfDualMeasure` is the junk value `0`. -/
theorem selfDualMeasure_one (τ : K →ₗ[F] F) {U : Set K} (hU : IsClopen U) (hUc : IsCompact U)
    (h0 : (0 : K) ∈ U) {a : K} (ha : -a ∉ U) :
    selfDualMeasure (1 : AddChar F Circle) τ = 0 := by
  rw [selfDualMeasure, dif_neg]
  rintro ⟨μ, hμ⟩
  exact not_isSelfDualFor_one τ hU hUc h0 ha μ hμ

end Trivial

/-- On `ℝ` with `ψ(x) = e^{2πix}`, `τ = id` and Lebesgue measure, `Φ'` is Mathlib's `𝓕⁻ Φ`. -/
theorem fourierTransform_real (f : ℝ → ℂ) :
    fourierTransform Real.fourierChar (LinearMap.id : ℝ →ₗ[ℝ] ℝ) volume f = 𝓕⁻ f := by
  ext x
  rw [fourierTransform, Real.fourierInv_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.inner_apply]
  rw [mul_comm (f y), mul_comm y x]
  rfl

/-- Lebesgue measure on `ℝ` is self-dual for `ψ(x) = e^{2πix}`. -/
theorem volume_isSelfDualFor :
    (volume : Measure ℝ).IsSelfDualFor Real.fourierChar (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
  refine (isSelfDualFor_iff _ _ _).2 ⟨inferInstance, fun f hc hf hT => ?_⟩
  rw [fourierTransform_real] at hT ⊢
  have h𝓕 : Integrable (𝓕 f) := by
    have := hT.comp_neg
    convert this using 1
    ext w
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have := hf.fourier_fourierInv_eq h𝓕 hc.continuousAt (v := 0)
  rw [Real.fourier_eq] at this
  simpa using this

/-- The Gaussian `e^{-πx²}`, a test function. -/
private def gaussian : ℝ → ℂ := fun x => cexp (-π * x ^ 2)

private theorem fourier_gaussian : 𝓕 gaussian = gaussian := by
  have := fourier_gaussian_pi (b := 1) (by simp)
  simp only [mul_one, one_cpow, div_one, one_mul] at this
  exact this

private theorem fourierInv_gaussian : 𝓕⁻ gaussian = gaussian := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  convert fourier_gaussian using 2
  ext x
  simp [gaussian]

private theorem integrable_gaussian : Integrable gaussian :=
  integrable_cexp_neg_mul_sq (b := π) (by simp [Real.pi_pos])

/-- A scalar multiple `c · dx` of Lebesgue measure is self-dual for `e^{2πix}` only for `c = 1`. -/
private theorem eq_one_of_smul_volume (c : ℝ≥0)
    (h : (c • volume : Measure ℝ).IsSelfDualFor Real.fourierChar LinearMap.id) : c = 1 := by
  have hF : ∀ x, ∫ y, (Real.fourierChar ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x * y)) : ℂ) * gaussian y
      ∂(c • volume) = ((c : ℝ) : ℂ) * gaussian x := by
    intro x
    have := congrFun (fourierTransform_real gaussian) x
    rw [fourierInv_gaussian, fourierTransform] at this
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, ← this]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hint : ∫ x, gaussian x = 1 := by
    have := congrFun fourier_gaussian 0
    rw [Real.fourier_eq] at this
    simpa [gaussian] using this
  have key := h.2 gaussian (by unfold gaussian; fun_prop) integrable_gaussian.smul_measure_nnreal
    (by simp only [hF]; exact (integrable_gaussian.const_mul _).smul_measure_nnreal)
  simp only [hF] at key
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, integral_const_mul, hint]
    at key
  have key' : ((c : ℝ) * c : ℝ) = 1 := by
    have : gaussian 0 = 1 := by simp [gaussian]
    rw [this] at key
    exact_mod_cast (by simpa using key : ((c : ℝ) : ℂ) * (c : ℝ) = 1)
  have hc : (c : ℝ) = 1 := by nlinarith [c.coe_nonneg]
  exact_mod_cast hc

/-- The self-dual measure on `ℝ` for `ψ(x) = e^{2πix}` is Lebesgue measure (exists and unique). -/
theorem selfDualMeasure_real :
    selfDualMeasure Real.fourierChar (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = volume := by
  have hex : ∃ μ : Measure ℝ, μ.IsSelfDualFor Real.fourierChar LinearMap.id :=
    ⟨_, volume_isSelfDualFor⟩
  rw [selfDualMeasure, dif_pos hex]
  have hsd := hex.choose_spec
  have := hsd.1
  have hsm := Measure.isAddLeftInvariant_eq_smul hex.choose volume
  rw [hsm] at hsd ⊢
  rw [eq_one_of_smul_volume _ hsd, one_smul]

end WeilRep

namespace AutomorphicForm

section ZModTwo

local instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) (ZMod 2)) := ⊤

local instance : DiscreteTopology (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  inferInstanceAs (DiscreteTopology (Fin 2 → Fin 2 → ZMod 2))

local instance : BorelSpace (Matrix (Fin 2) (Fin 2) (ZMod 2)) := ⟨borel_eq_top_of_discrete.symm⟩

private abbrev M2z := Matrix (Fin 2) (Fin 2) (ZMod 2)

private theorem card_m2 : Fintype.card M2z = 16 := by
  change Fintype.card (Fin 2 → Fin 2 → ZMod 2) = 16
  simp [Fintype.card_pi, ZMod.card]

private theorem integral_smul_count (c : ℝ≥0∞) (g : M2z → ℂ) :
    ∫ x, g x ∂(c • Measure.count) = c.toReal * ∑ x, g x := by
  rw [integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [Measure.real, Finset.mul_sum, Complex.real_smul]

private theorem exists_trace_eq_one {y : M2z} (hy : y ≠ 0) : ∃ x : M2z, (x * y).trace = 1 := by
  revert y; decide

private theorem apply_one_ne_one {ψ : AddChar (ZMod 2) Circle} (hψ : ψ ≠ 1) : ψ 1 ≠ 1 := by
  intro h
  apply hψ
  refine DFunLike.ext _ _ fun t => ?_
  fin_cases t
  · exact (AddChar.map_zero_eq_one ψ).trans (AddChar.one_apply 0).symm
  · exact h.trans (AddChar.one_apply 1).symm

/-- The character `x ↦ ψ(tr(xy))` of `M(2, 𝔽₂)`, valued in `ℂ`. -/
private def pairChar (ψ : AddChar (ZMod 2) Circle) (y : M2z) : AddChar M2z ℂ where
  toFun x := (ψ ((x * y).trace) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [add_mul, Matrix.trace_add, AddChar.map_add_eq_mul]

private theorem sum_pairChar {ψ : AddChar (ZMod 2) Circle} (hψ : ψ ≠ 1) (y : M2z) :
    ∑ x, (ψ ((x * y).trace) : ℂ) = if y = 0 then 16 else 0 := by
  have e : ∑ x, (ψ ((x * y).trace) : ℂ) = ∑ x, pairChar ψ y x := rfl
  rw [e, AddChar.sum_eq_ite]
  by_cases hy : y = 0
  · subst hy
    have : pairChar ψ 0 = 0 := by ext x; simp [pairChar]
    simp [this, card_m2]
  · obtain ⟨x, hx⟩ := exists_trace_eq_one hy
    have : pairChar ψ y ≠ 0 := by
      rw [AddChar.ne_zero_iff]
      refine ⟨x, ?_⟩
      simp only [pairChar, AddChar.coe_mk, hx]
      exact fun h => apply_one_ne_one hψ (Circle.ext (by simpa using h))
    simp [this, hy]

private theorem isAddHaarMeasure_smul_count (c : ℝ≥0∞) (h0 : c ≠ 0) (hc : c ≠ ∞) :
    (c • Measure.count : Measure M2z).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
    (by simp) (by simp [h0]) (by simp [Measure.count_apply_finite _ Set.finite_univ, hc,
      ENNReal.mul_eq_top])

private theorem isSelfDualFor_quarter_count {ψ : AddChar (ZMod 2) Circle} (hψ : ψ ≠ 1) :
    ((1 / 4 : ℝ≥0∞) • Measure.count : Measure M2z).IsSelfDualFor ψ
      (Matrix.traceLinearMap (Fin 2) (ZMod 2) (ZMod 2)) := by
  refine ⟨isAddHaarMeasure_smul_count _ (by norm_num) (by norm_num), fun f _ _ _ => ?_⟩
  simp only [integral_smul_count, Finset.mul_sum,
    Matrix.traceLinearMap_apply]
  rw [Finset.sum_comm]
  have : ∀ y : M2z, ∑ x, ((1 / 4 : ℝ≥0∞).toReal : ℂ) * (((1 / 4 : ℝ≥0∞).toReal : ℂ) *
      ((ψ ((x * y).trace) : ℂ) * f y)) =
      ((1 / 16 : ℝ) : ℂ) * f y * ∑ x, (ψ ((x * y).trace) : ℂ) := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    push_cast
    ring
  simp only [this, sum_pairChar hψ]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

/-- Over `F = 𝔽₂` (discrete, σ-algebra `⊤`), for the non-trivial `ψ`, `dx` on `M(2, 𝔽₂)` is
`(1/4) · count` (`16 c² = 1`): a value, so `dx` is not the junk `0`. -/
theorem matrixMeasure_zmod_two {ψ : AddChar (ZMod 2) Circle} (hψ : ψ ≠ 1) :
    matrixMeasure (ZMod 2) ψ = (1 / 4 : ℝ≥0∞) • Measure.count := by
  have hex : ∃ μ : Measure M2z,
      μ.IsSelfDualFor ψ (Matrix.traceLinearMap (Fin 2) (ZMod 2) (ZMod 2)) :=
    ⟨_, isSelfDualFor_quarter_count hψ⟩
  rw [matrixMeasure, WeilRep.selfDualMeasure, dif_pos hex]
  set μ := hex.choose
  have hsd : μ.IsSelfDualFor ψ _ := hex.choose_spec
  have := hsd.1
  set c := μ {0}
  have hc : c ≠ ∞ := (isCompact_singleton.measure_lt_top).ne
  have hμ : μ = c • Measure.count := by
    refine Measure.ext_of_singleton fun x => ?_
    have := measure_preimage_add μ x {x}
    have hpre : (fun h => x + h) ⁻¹' ({x} : Set M2z) = {0} := by ext; simp
    rw [hpre] at this
    rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    exact this.symm
  have key := hsd.2 (fun y => if y = 0 then 1 else 0) continuous_of_discreteTopology
    Integrable.of_finite Integrable.of_finite
  rw [hμ] at key
  simp only [integral_smul_count, Matrix.traceLinearMap_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, Matrix.trace_zero, AddChar.map_zero_eq_one,
    Circle.coe_one, Finset.sum_const, Finset.card_univ, card_m2, if_pos] at key
  have hr : c.toReal = 1 / 4 := by
    have h1 : (c.toReal : ℂ) * (16 * c.toReal) = 1 := by simpa [nsmul_eq_mul] using key
    have h2 : c.toReal * (16 * c.toReal) = 1 := by exact_mod_cast h1
    nlinarith [ENNReal.toReal_nonneg (a := c)]
  rw [hμ]
  congr 1
  rw [← ENNReal.ofReal_toReal hc, hr, one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, one_div]
/-- Degenerate case: for the trivial character of `𝔽₂`, `dx` on `M(2, 𝔽₂)` is the junk `0`. -/
theorem matrixMeasure_zmod_two_one : matrixMeasure (ZMod 2) 1 = 0 :=
  WeilRep.selfDualMeasure_one _ (U := {0}) (isClopen_discrete _)
    (Set.finite_singleton _).isCompact rfl (a := 1) (by simp)

end ZModTwo

variable {F : Type*} [Field F] [TopologicalSpace F]

section Matrix

variable [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]

/-- `dx` on `M(2, F)` is self-dual for `ψ(tr(xy))` whenever some measure is. -/
theorem matrixMeasure_isSelfDualFor (ψ : AddChar F Circle)
    (h : ∃ μ : Measure (Matrix (Fin 2) (Fin 2) F),
      μ.IsSelfDualFor ψ (Matrix.traceLinearMap (Fin 2) F F)) :
    (matrixMeasure F ψ).IsSelfDualFor ψ (Matrix.traceLinearMap (Fin 2) F F) := by
  rw [matrixMeasure]
  exact WeilRep.isSelfDualFor_selfDualMeasure _ _ h

/-- `dx` on `M(2, F)` is `0` (the junk value) unless it is self-dual for `ψ(tr(xy))`. -/
theorem matrixMeasure_isSelfDualFor_of_ne_zero (ψ : AddChar F Circle)
    (h : matrixMeasure F ψ ≠ 0) :
    (matrixMeasure F ψ).IsSelfDualFor ψ (Matrix.traceLinearMap (Fin 2) F F) := by
  unfold matrixMeasure WeilRep.selfDualMeasure at h ⊢
  by_cases hex : ∃ μ : Measure (Matrix (Fin 2) (Fin 2) F),
      μ.IsSelfDualFor ψ (Matrix.traceLinearMap (Fin 2) F F)
  · rw [dif_pos hex]
    exact hex.choose_spec
  · rw [dif_neg hex] at h
    exact absurd rfl h

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- On a measurable set where `|det g|_F = c`, `ω = c⁻² dx`. -/
theorem gl2TamagawaMeasure_apply_of_absDet (ψ : AddChar F Circle) (c : ℝ≥0)
    {s : Set (GL (Fin 2) F)} (hs : MeasurableSet s)
    (hc : ∀ g ∈ s, IsNonarchimedeanLocalField.normalizedAbsValue F
      (g : Matrix (Fin 2) (Fin 2) F).det = c) :
    gl2TamagawaMeasure F ψ s = ((c : ℝ≥0∞) ^ 2)⁻¹ * (matrixMeasure F ψ).comap Units.val s := by
  rw [gl2TamagawaMeasure, withDensity_apply _ hs,
    setLIntegral_congr_fun hs (g := fun _ => ((c : ℝ≥0∞) ^ 2)⁻¹) fun g hg => by
      simp only [hc g hg], setLIntegral_const]

/-- Where `|det g|_F = 1` (e.g. on `GL(2, 𝒪_F)`), the Tamagawa measure is `dx`. -/
theorem gl2TamagawaMeasure_apply_of_absDet_eq_one (ψ : AddChar F Circle)
    {s : Set (GL (Fin 2) F)} (hs : MeasurableSet s)
    (hc : ∀ g ∈ s, IsNonarchimedeanLocalField.normalizedAbsValue F
      (g : Matrix (Fin 2) (Fin 2) F).det = 1) :
    gl2TamagawaMeasure F ψ s = (matrixMeasure F ψ).comap Units.val s := by
  simpa using gl2TamagawaMeasure_apply_of_absDet ψ 1 hs hc

end Matrix

section Nonarchimedean

open ValuativeRel

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

private theorem isClopen_integer : IsClopen ((𝒪[F] : Set F)) :=
  Valuation.isClopen_integer (v := valuation F)

private theorem isCompact_integer : IsCompact ((𝒪[F] : Set F)) :=
  IsNonarchimedeanLocalField.isCompact_closedBall F 1

private theorem exists_not_mem_integer : ∃ b : F, b ∉ 𝒪[F] := by
  obtain ⟨γ, h0, h1⟩ := IsNontrivial.exists_lt_one (R := F)
  obtain ⟨x, rfl⟩ := valuation_surjective γ
  refine ⟨x⁻¹, fun h => ?_⟩
  have hx : valuation F x ≠ 0 := h0.ne'
  have h2 : valuation F x⁻¹ ≤ 1 := h
  rw [map_inv₀] at h2
  exact absurd h1 (not_lt.2 ((inv_le_one₀ h0).1 h2))

/-- For the trivial character there is no self-dual measure on `F`: `dx = 0`. -/
theorem selfDualMeasure_one_self [MeasurableSpace F] [BorelSpace F] :
    WeilRep.selfDualMeasure (1 : AddChar F Circle) (LinearMap.id : F →ₗ[F] F) = 0 := by
  obtain ⟨b, hb⟩ := exists_not_mem_integer (F := F)
  exact WeilRep.selfDualMeasure_one _ isClopen_integer isCompact_integer (zero_mem _)
    (a := -b) (by simpa using hb)

/-- For the trivial character there is no self-dual measure on `M(2, F)`: `dx = 0`. -/
theorem matrixMeasure_one [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]
    [BorelSpace (Matrix (Fin 2) (Fin 2) F)] : matrixMeasure F 1 = 0 := by
  obtain ⟨b, hb⟩ := exists_not_mem_integer (F := F)
  set U : Set (Matrix (Fin 2) (Fin 2) F) := {x | ∀ i j, x i j ∈ 𝒪[F]}
  have hUpi : U = Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => (𝒪[F] : Set F) := by
    ext x; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  have hUc : IsCompact U := by
    rw [hUpi]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integer
  have hU : IsClopen U := by
    have : U = ⋂ i, ⋂ j, (fun x : Matrix (Fin 2) (Fin 2) F => x i j) ⁻¹' 𝒪[F] := by
      ext x; simp [U]
    rw [this]
    exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
      isClopen_integer.preimage ((continuous_apply j).comp (continuous_apply i))
  exact WeilRep.selfDualMeasure_one _ hU hUc (fun _ _ => zero_mem _)
    (a := -Matrix.of fun _ _ => b) (fun h => hb (by simpa using h 0 0))

private theorem normalizedAbsValue_le_one {a : F} (ha : a ∈ 𝒪[F]) :
    IsNonarchimedeanLocalField.normalizedAbsValue F a ≤ 1 := by
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[F] := by exact_mod_cast Finite.one_lt_card
  rw [Valuation.mem_integer_iff] at ha
  change WithZeroMulInt.toNNReal (ne_zero_of_lt hq)
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F a)) ≤ 1
  rw [WithZeroMulInt.toNNReal_le_one_iff hq,
    ← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F), map_le_map_iff]
  exact ha

/-- `Units.val` is a measurable embedding once the units form a measurable set. -/
private theorem measurableEmbedding_units_val {M : Type*} [Monoid M] [MeasurableSpace M]
    (h : MeasurableSet (Set.range (Units.val : Mˣ → M))) :
    MeasurableEmbedding (Units.val : Mˣ → M) where
  injective := Units.val_injective
  measurable := comap_measurable _
  measurableSet_image' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.image_preimage_eq_inter_range]
    exact ht.inter h

private theorem isOpen_ne_zero : IsOpen {a : F | a ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun a ha => ?_
  have hv : valuation F a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  filter_upwards [(valuation F).locally_const hv] with y hy
  intro h0
  rw [h0, map_zero] at hy
  exact hv hy.symm

section Borel

variable [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)] in
private theorem range_val_eq :
    Set.range (Units.val : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F) = {x | x.det ≠ 0} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun h => ⟨h.unit, rfl⟩⟩

omit [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)] in
private theorem isOpen_range_val :
    IsOpen (Set.range (Units.val : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F)) := by
  rw [range_val_eq]
  exact isOpen_ne_zero.preimage continuous_id.matrix_det

/-- With the Borel σ-algebra on `M(2, F)`, `GL(2, F)` is open, so the Tamagawa measure is not the
junk value: `ω = 0` exactly when `dx = 0`. -/
theorem gl2TamagawaMeasure_eq_zero_iff (ψ : AddChar F Circle) :
    gl2TamagawaMeasure F ψ = 0 ↔ matrixMeasure F ψ = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [gl2TamagawaMeasure, h]⟩
  by_contra hne
  have hsd := matrixMeasure_isSelfDualFor_of_ne_zero ψ hne
  have := hsd.1
  set W : Set (Matrix (Fin 2) (Fin 2) F) := {x | x.det ∈ 𝒪[F]}
  have hWo : IsOpen W := isClopen_integer.isOpen.preimage (continuous_id.matrix_det)
  have hme := measurableEmbedding_units_val (isOpen_range_val (F := F)).measurableSet
  set S : Set (GL (Fin 2) F) := Units.val ⁻¹' W
  have hS : MeasurableSet S := hme.measurable hWo.measurableSet
  have hpos : matrixMeasure F ψ (W ∩ Set.range Units.val) ≠ 0 :=
    ((hWo.inter isOpen_range_val).measure_pos _
      ⟨1, by simp [W, one_mem], 1, rfl⟩).ne'
  have h1 : gl2TamagawaMeasure F ψ S = 0 := by rw [h]; rfl
  rw [gl2TamagawaMeasure, withDensity_apply _ hS] at h1
  have h2 : ∫⁻ g in S, (1 : ℝ≥0∞) ∂(matrixMeasure F ψ).comap Units.val ≤ ∫⁻ g in S,
      ((IsNonarchimedeanLocalField.normalizedAbsValue F (g : Matrix (Fin 2) (Fin 2) F).det
        : ℝ≥0∞) ^ 2)⁻¹ ∂(matrixMeasure F ψ).comap Units.val := by
    refine setLIntegral_mono' hS fun g hg => ?_
    have hle := normalizedAbsValue_le_one hg
    refine ENNReal.one_le_inv.2 (pow_le_one₀ zero_le ?_)
    exact_mod_cast hle
  rw [h1, setLIntegral_const, one_mul, nonpos_iff_eq_zero, hme.comap_apply,
    Set.image_preimage_eq_inter_range] at h2
  exact hpos h2

/-- Degenerate case: for the trivial character `ω = 0` (as `dx = 0`). -/
theorem gl2TamagawaMeasure_one : gl2TamagawaMeasure F 1 = 0 := by
  simp [gl2TamagawaMeasure, matrixMeasure_one]

end Borel

end Nonarchimedean

omit [TopologicalSpace F] in
/-- `Z_F`, the scalars `F^×` in `GL(2, F)`, is the centre of `G_F = GL(2, F)`. -/
theorem scalars_eq_center :
    (Units.map (algebraMap F (Matrix (Fin 2) (Fin 2) F)).toMonoidHom).range =
      Subgroup.center (GL (Fin 2) F) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  congr 1

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]

/-- `|x|_F⁻¹ dx` on `F^×` is `µ_B` for `B_F = F^×` (`E = F`, `ν = id`). -/
theorem multiplicativeMeasure_eq_cartanMeasure (ψ : AddChar F Circle) :
    multiplicativeMeasure F ψ =
      cartanMeasure F (WeilRep.selfDualMeasure ψ (LinearMap.id : F →ₗ[F] F)) := by
  simp only [multiplicativeMeasure, cartanMeasure, Algebra.norm_self, MonoidHom.id_apply]

/-- On a measurable set where `|x|_F = c`, `|x|_F⁻¹ dx = c⁻¹ dx`. -/
theorem multiplicativeMeasure_apply_of_abs (ψ : AddChar F Circle) (c : ℝ≥0) {s : Set Fˣ}
    (hs : MeasurableSet s) (hc : ∀ x ∈ s, IsNonarchimedeanLocalField.normalizedAbsValue F x = c) :
    multiplicativeMeasure F ψ s = (c : ℝ≥0∞)⁻¹ *
      (WeilRep.selfDualMeasure ψ (LinearMap.id : F →ₗ[F] F)).comap Units.val s := by
  rw [multiplicativeMeasure, withDensity_apply _ hs,
    setLIntegral_congr_fun hs (g := fun _ => (c : ℝ≥0∞)⁻¹) fun x hx => by
      simp only [hc x hx], setLIntegral_const]

/-- For `A = F`, `µ_Z` is `|x|_F⁻¹ dx` on `Z_F = F^×` itself. -/
theorem centerMeasure_self (ψ : AddChar F Circle) {s : Set Fˣ} (hs : MeasurableSet s) :
    centerMeasure F F ψ (Subtype.val ⁻¹' s) = multiplicativeMeasure F ψ s := by
  have hm : Measurable (Units.map (algebraMap F F).toMonoidHom).rangeRestrict := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  rw [centerMeasure, Measure.map_apply hm (measurable_subtype_coe hs)]
  rfl

/-- `µ_B^0` satisfies the Fubini identity for `µ_B` and `µ_Z` whenever some measure does. -/
theorem cartanCenterQuotientMeasure_spec (ψ : AddChar F Circle) {E : Type*} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (μE : Measure E)
    (h : ∃ ω₀, (cartanMeasure F μE).IsQuotientMeasure (centerMeasure F E ψ) ω₀) :
    (cartanMeasure F μE).IsQuotientMeasure (centerMeasure F E ψ)
      (cartanCenterQuotientMeasure F ψ μE) := by
  rw [cartanCenterQuotientMeasure, Measure.quotientMeasure, dif_pos h]
  exact h.choose_spec

/-- `µ_B^0` is `0` (the junk value) unless it satisfies the Fubini identity for `µ_B` and `µ_Z`. -/
theorem cartanCenterQuotientMeasure_spec_of_ne_zero (ψ : AddChar F Circle) {E : Type*}
    [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (μE : Measure E)
    (h : cartanCenterQuotientMeasure F ψ μE ≠ 0) :
    (cartanMeasure F μE).IsQuotientMeasure (centerMeasure F E ψ)
      (cartanCenterQuotientMeasure F ψ μE) := by
  unfold cartanCenterQuotientMeasure Measure.quotientMeasure at h ⊢
  by_cases hex : ∃ ω₀, (cartanMeasure F μE).IsQuotientMeasure (centerMeasure F E ψ) ω₀
  · rw [dif_pos hex]
    exact hex.choose_spec
  · rw [dif_neg hex] at h
    exact absurd rfl h

/-- `ω^0` satisfies the Fubini identity for `ω` and `µ_Z` whenever some measure does. -/
theorem gl2CenterQuotientMeasure_spec [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle)
    (h : ∃ ω₀, (gl2TamagawaMeasure F ψ).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ) ω₀) :
    (gl2TamagawaMeasure F ψ).IsQuotientMeasure (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ)
      (gl2CenterQuotientMeasure F ψ) := by
  rw [gl2CenterQuotientMeasure, Measure.quotientMeasure, dif_pos h]
  exact h.choose_spec

/-- `ω^0` is `0` (the junk value) unless it satisfies the Fubini identity for `ω` and `µ_Z`. -/
theorem gl2CenterQuotientMeasure_spec_of_ne_zero [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle) (h : gl2CenterQuotientMeasure F ψ ≠ 0) :
    (gl2TamagawaMeasure F ψ).IsQuotientMeasure (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ)
      (gl2CenterQuotientMeasure F ψ) := by
  unfold gl2CenterQuotientMeasure Measure.quotientMeasure at h ⊢
  by_cases hex : ∃ ω₀, (gl2TamagawaMeasure F ψ).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ) ω₀
  · rw [dif_pos hex]
    exact hex.choose_spec
  · rw [dif_neg hex] at h
    exact absurd rfl h

omit [MeasurableSpace F] in
open ValuativeRel in
private theorem normalizedAbsValue_eq_one {a : F} (ha : valuation F a = 1) :
    IsNonarchimedeanLocalField.normalizedAbsValue F a = 1 := by
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[F] := by exact_mod_cast Finite.one_lt_card
  change WithZeroMulInt.toNNReal (ne_zero_of_lt hq)
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F a)) = 1
  rw [ha, map_one, map_one]

open ValuativeRel in
/-- A continuous compactly supported test function on `F^×` (the indicator of `𝒪_F^×`) with
non-zero integral against `µ_B = |x|_F⁻¹ dx` for any Haar `dx` on `F`. -/
private theorem exists_integral_cartanMeasure_ne_zero [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] :
    ∃ f : Fˣ → ℂ, Continuous f ∧ HasCompactSupport f ∧ ∫ x, f x ∂(cartanMeasure F μ) ≠ 0 := by
  set T : Set F := {x | valuation F x = 1}
  have hT : IsClopen T := by
    have := Valuation.isClopen_sphere (v := valuation F) (r := 1) one_ne_zero
    simpa [Valuation.restrict_eq_one_iff] using this
  have hTc : IsCompact T :=
    isCompact_integer.of_isClosed_subset hT.isClosed fun x hx => le_of_eq hx
  have hT0 : T ⊆ Set.range (Units.val : Fˣ → F) := fun x hx =>
    ⟨Units.mk0 x fun h => by simp [T, h] at hx, rfl⟩
  set S : Set Fˣ := Units.val ⁻¹' T
  have hS : IsClopen S := hT.preimage Units.continuous_val
  have hSc : IsCompact S := Units.isEmbedding_val₀.isInducing.isCompact_preimage' hTc hT0
  have hrange : Set.range (Units.val : Fˣ → F) = {a | a ≠ 0} :=
    Set.ext fun a => ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun h => ⟨Units.mk0 a h, rfl⟩⟩
  have hme := measurableEmbedding_units_val (M := F) (hrange ▸ isOpen_ne_zero.measurableSet)
  have hSm : MeasurableSet S := hme.measurable hT.isOpen.measurableSet
  refine ⟨S.indicator fun _ => 1, hS.continuous_indicator continuous_const,
    HasCompactSupport.intro' hSc hS.isClosed fun x hx => Set.indicator_of_notMem hx _, ?_⟩
  rw [integral_indicator_const _ hSm, Complex.real_smul, mul_one, Ne, Complex.ofReal_eq_zero,
    Measure.real, ENNReal.toReal_eq_zero_iff, not_or]
  have hval : cartanMeasure F μ S = μ T := by
    rw [cartanMeasure, withDensity_apply _ hSm,
      setLIntegral_congr_fun hSm (g := fun _ => 1) fun x hx => by
        simp [Algebra.norm_self, normalizedAbsValue_eq_one hx],
      setLIntegral_const, one_mul, hme.comap_apply, Set.image_preimage_eq_of_subset hT0]
  rw [hval]
  exact ⟨(hT.isOpen.measure_pos μ ⟨1, by simp [T]⟩).ne', hTc.measure_lt_top.ne⟩

/-- Degenerate case: for the trivial character `µ_Z = 0` (there is no self-dual `dx` on `F`). -/
theorem centerMeasure_one [BorelSpace F] (A : Type*) [Ring A] [Algebra F A] [MeasurableSpace A] :
    centerMeasure F A (1 : AddChar F Circle) = 0 := by
  simp only [centerMeasure, multiplicativeMeasure, selfDualMeasure_one_self, Measure.comap_zero,
    withDensity_zero_left, Measure.map_zero]

/-- Degenerate case (`E = F`): for the trivial character `µ_Z = 0` while `µ_B ≠ 0` for a Haar
`µ_E`, so no quotient exists and `µ_B^0` is the junk value `0`. -/
theorem cartanCenterQuotientMeasure_self_one [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] : cartanCenterQuotientMeasure F (1 : AddChar F Circle) μ = 0 := by
  rw [cartanCenterQuotientMeasure, Measure.quotientMeasure, dif_neg]
  rintro ⟨ω₀, h⟩
  obtain ⟨f, hc, hs, hne⟩ := exists_integral_cartanMeasure_ne_zero μ
  exact hne (by simpa [centerMeasure_one] using h f hc hs)

/-- For `E = F` and a Haar `µ_E`, `µ_B^0` is not the junk value once a quotient measure exists:
`0` fails the Fubini identity for the indicator of `𝒪_F^×`. -/
theorem cartanCenterQuotientMeasure_self_ne_zero [BorelSpace F] (ψ : AddChar F Circle)
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (h : ∃ ω₀, (cartanMeasure F μ).IsQuotientMeasure (centerMeasure F F ψ) ω₀) :
    cartanCenterQuotientMeasure F ψ μ ≠ 0 := by
  intro h0
  have hq := cartanCenterQuotientMeasure_spec ψ μ h
  rw [h0] at hq
  obtain ⟨f, hc, hs, hne⟩ := exists_integral_cartanMeasure_ne_zero μ
  exact hne (by simpa using hq f hc hs)

/-- Degenerate case: for the trivial character `ω = 0` and `µ_Z = 0`, so every measure on
`Z_F\G_F`, `ω^0` among them, satisfies the Fubini identity. -/
theorem gl2CenterQuotientMeasure_one [BorelSpace F] [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]
    [BorelSpace (Matrix (Fin 2) (Fin 2) F)]
    (ω₀ : Measure (Quotient (QuotientGroup.rightRel
      (Units.map (algebraMap F (Matrix (Fin 2) (Fin 2) F)).toMonoidHom).range))) :
    (gl2TamagawaMeasure F 1).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) 1) ω₀ := by
  intro f _ _
  rw [gl2TamagawaMeasure_one, centerMeasure_one]
  simp only [integral_zero_measure, integral_zero]

section IntegerMatrices

open ValuativeRel

omit [MeasurableSpace F] in
/-- `M(2, 𝒪_F)`, the matrices with entries in `𝒪_F`, as a submonoid of `M(2, F)`. -/
private def integerMatrices : Submonoid (Matrix (Fin 2) (Fin 2) F) where
  carrier := {x | ∀ i j, x i j ∈ 𝒪[F]}
  one_mem' i j := by
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  mul_mem' {x y} hx hy i j := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (hx i k) (hy k j)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] in
private theorem mem_integerMatrices {x : Matrix (Fin 2) (Fin 2) F} :
    x ∈ integerMatrices ↔ ∀ i j, x i j ∈ 𝒪[F] := Iff.rfl

omit [MeasurableSpace F] in
private theorem isCompact_integerMatrices :
    IsCompact (integerMatrices (F := F) : Set (Matrix (Fin 2) (Fin 2) F)) := by
  have : (integerMatrices (F := F) : Set (Matrix (Fin 2) (Fin 2) F)) =
      Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => (𝒪[F] : Set F) := by
    ext x; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integer

omit [MeasurableSpace F] in
private theorem isClopen_integerMatrices :
    IsClopen (integerMatrices (F := F) : Set (Matrix (Fin 2) (Fin 2) F)) := by
  have : (integerMatrices (F := F) : Set (Matrix (Fin 2) (Fin 2) F)) =
      ⋂ i, ⋂ j, (fun x : Matrix (Fin 2) (Fin 2) F => x i j) ⁻¹' 𝒪[F] := by
    ext x; simp only [SetLike.mem_coe, mem_integerMatrices, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    isClopen_integer.preimage ((continuous_apply j).comp (continuous_apply i))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] in
private theorem det_mem_integer {x : Matrix (Fin 2) (Fin 2) F} (hx : x ∈ integerMatrices) :
    x.det ∈ 𝒪[F] := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem (hx 0 0) (hx 1 1)) (mul_mem (hx 0 1) (hx 1 0))

omit [MeasurableSpace F] in
/-- `F` is Hausdorff (so `M(2, F)` is). -/
private theorem t2Space_self : T2Space F :=
  (IsTopologicalAddGroup.t2Space_iff_zero_closed (G := F)).2 (isOpen_compl_iff.1 isOpen_ne_zero)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] in
/-- `GL(2, 𝒪_F)` is the set of `g ∈ GL(2, F)` with entries in `𝒪_F` and `v(det g) = 1`. -/
private theorem coe_units_integerMatrices :
    ((integerMatrices (F := F)).units : Set (GL (Fin 2) F)) =
      Units.val ⁻¹' {x | x ∈ integerMatrices ∧ valuation F x.det = 1} := by
  ext g
  simp only [SetLike.mem_coe, Submonoid.mem_units_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  have hmul : (g : Matrix (Fin 2) (Fin 2) F).det *
      ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hd0 : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
      (g : Matrix (Fin 2) (Fin 2) F).det⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have h0 : 0 < valuation F (g : Matrix (Fin 2) (Fin 2) F).det :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hd0)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, le_antisymm (det_mem_integer h1) ?_⟩
    have h3 : valuation F (g : Matrix (Fin 2) (Fin 2) F).det⁻¹ ≤ 1 :=
      hinv ▸ det_mem_integer h2
    rw [map_inv₀] at h3
    exact (inv_le_one₀ h0).1 h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j => ?_⟩
    have hdi : (g : Matrix (Fin 2) (Fin 2) F).det⁻¹ ∈ 𝒪[F] := by
      rw [Valuation.mem_integer_iff, map_inv₀, h2, inv_one]
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul]
    refine mul_mem hdi ?_
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [neg_mem_iff, h1 _ _]

omit [MeasurableSpace F] in
/-- The indicator of `GL(2, 𝒪_F)` is a continuous compactly supported test function on `GL(2, F)`
with non-zero integral against `ω`, once `dx ≠ 0` (Borel σ-algebra on `M(2, F)`). -/
private theorem exists_integral_gl2TamagawaMeasure_ne_zero
    [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle) (hψ : matrixMeasure F ψ ≠ 0) :
    ∃ f : GL (Fin 2) F → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ∫ g, f g ∂(gl2TamagawaMeasure F ψ) ≠ 0 := by
  have hsd := matrixMeasure_isSelfDualFor_of_ne_zero ψ hψ
  have := hsd.1
  have := t2Space_self (F := F)
  set S := ((integerMatrices (F := F)).units : Set (GL (Fin 2) F))
  set T : Set (Matrix (Fin 2) (Fin 2) F) := {x | x ∈ integerMatrices ∧ valuation F x.det = 1}
  have hST : S = Units.val ⁻¹' T := coe_units_integerMatrices
  have hsph : IsClopen {a : F | valuation F a = 1} := by
    have := Valuation.isClopen_sphere (v := valuation F) (r := 1) one_ne_zero
    simpa [Valuation.restrict_eq_one_iff] using this
  have hT : IsClopen T := isClopen_integerMatrices.inter (hsph.preimage continuous_id.matrix_det)
  have hS : IsClopen S := by rw [hST]; exact hT.preimage Units.continuous_val
  have hSc : IsCompact S := Submonoid.units_isCompact isCompact_integerMatrices
  have hT0 : T ⊆ Set.range (Units.val : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F) := by
    intro x hx
    rw [range_val_eq]
    intro h0
    have h1 := hx.2
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hme := measurableEmbedding_units_val (isOpen_range_val (F := F)).measurableSet
  have hSm : MeasurableSet S := by rw [hST]; exact hme.measurable hT.isOpen.measurableSet
  have habs : ∀ g ∈ S, IsNonarchimedeanLocalField.normalizedAbsValue F
      (g : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    intro g hg
    rw [hST] at hg
    exact normalizedAbsValue_eq_one hg.2
  refine ⟨S.indicator fun _ => 1, hS.continuous_indicator continuous_const,
    HasCompactSupport.intro' hSc hS.isClosed fun x hx => Set.indicator_of_notMem hx _, ?_⟩
  rw [integral_indicator_const _ hSm, Complex.real_smul, mul_one, Ne, Complex.ofReal_eq_zero,
    Measure.real, ENNReal.toReal_eq_zero_iff, not_or]
  have hval : gl2TamagawaMeasure F ψ S = matrixMeasure F ψ T := by
    rw [gl2TamagawaMeasure_apply_of_absDet_eq_one ψ hSm habs, hme.comap_apply, hST,
      Set.image_preimage_eq_of_subset hT0]
  rw [hval]
  exact ⟨(hT.isOpen.measure_pos _ ⟨1, one_mem _, by simp⟩).ne',
    ((measure_mono fun x hx => hx.1).trans_lt isCompact_integerMatrices.measure_lt_top).ne⟩

end IntegerMatrices

/-- With Borel σ-algebras and `dx ≠ 0`, `ω^0` is not the junk value `0` once a quotient of `ω` by
`µ_Z` exists: `0` fails the Fubini identity for the indicator of `GL(2, 𝒪_F)`. -/
theorem gl2CenterQuotientMeasure_ne_zero [BorelSpace F]
    [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle) (hψ : matrixMeasure F ψ ≠ 0)
    (h : ∃ ω₀, (gl2TamagawaMeasure F ψ).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ) ω₀) :
    gl2CenterQuotientMeasure F ψ ≠ 0 := by
  intro h0
  have hq := gl2CenterQuotientMeasure_spec ψ h
  rw [h0] at hq
  obtain ⟨f, hc, hs, hne⟩ := exists_integral_gl2TamagawaMeasure_ne_zero ψ hψ
  have h1 := hq f hc hs
  rw [integral_zero_measure] at h1
  exact hne h1

/-- With Borel σ-algebras and `dx ≠ 0`, the Fubini identity pins the scale of a quotient of `ω` by
`µ_Z`: if `ω₀` and `c • ω₀` are both quotients, then `c = 1` (test function `1_{GL(2, 𝒪_F)}`). -/
theorem eq_one_of_isQuotientMeasure_gl2TamagawaMeasure_smul [BorelSpace F]
    [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle) (hψ : matrixMeasure F ψ ≠ 0)
    {ω₀ : Measure (Quotient (QuotientGroup.rightRel
      (Units.map (algebraMap F (Matrix (Fin 2) (Fin 2) F)).toMonoidHom).range))}
    (h₀ : (gl2TamagawaMeasure F ψ).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ) ω₀) {c : ℝ≥0∞}
    (hc : (gl2TamagawaMeasure F ψ).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ) (c • ω₀)) : c = 1 := by
  obtain ⟨f, hfc, hfs, hne⟩ := exists_integral_gl2TamagawaMeasure_ne_zero ψ hψ
  have h2 := hc f hfc hfs
  rw [integral_smul_measure, ← h₀ f hfc hfs, Complex.real_smul] at h2
  have h3 : ((c.toReal : ℝ) : ℂ) = 1 := mul_right_cancel₀ hne (h2.symm.trans (one_mul _).symm)
  exact (ENNReal.toReal_eq_one_iff c).1 (by exact_mod_cast h3)

/-- With Borel σ-algebras and `dx ≠ 0`, once a quotient of `ω` by `µ_Z` exists, `c • ω^0` is one
exactly when `c = 1`: `ω^0` has the source's scale. -/
theorem isQuotientMeasure_smul_gl2CenterQuotientMeasure_iff [BorelSpace F]
    [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] [BorelSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle) (hψ : matrixMeasure F ψ ≠ 0)
    (h : ∃ ω₀, (gl2TamagawaMeasure F ψ).IsQuotientMeasure
      (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ) ω₀) (c : ℝ≥0∞) :
    (gl2TamagawaMeasure F ψ).IsQuotientMeasure (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ)
      (c • gl2CenterQuotientMeasure F ψ) ↔ c = 1 := by
  have hq := gl2CenterQuotientMeasure_spec ψ h
  refine ⟨fun hc => eq_one_of_isQuotientMeasure_gl2TamagawaMeasure_smul ψ hψ hq hc, ?_⟩
  rintro rfl
  rwa [one_smul]

end AutomorphicForm
