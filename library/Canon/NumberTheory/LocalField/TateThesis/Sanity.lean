import Canon.NumberTheory.LocalField.TateThesis
import Canon.NumberTheory.Automorphic.LocalLanglands.Sanity
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilRepresentation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Topology.Instances.ZMod

noncomputable section
open MeasureTheory ValuativeRel IsNonarchimedeanLocalField Complex

namespace TateThesisSanity

instance : MeasurableAdd (ZMod 3) := ⟨fun _ => measurable_from_top, fun _ => measurable_from_top⟩

instance : (Measure.count : Measure (ZMod 3)).IsAddHaarMeasure where
  open_pos _ _ hU := Measure.count_ne_zero_iff.2 hU

theorem mem_compactlySupportedLocallyConstant_zmod (f : ZMod 3 → ℂ) :
    f ∈ compactlySupportedLocallyConstant (ZMod 3) ℂ :=
  show IsLocallyConstant f ∧ HasCompactSupport f from ⟨IsLocallyConstant.of_discrete f,
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport f) (Set.subset_univ _)⟩

theorem isClopen_integer (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsClopen (𝒪[K] : Set K) :=
  Valuation.isClopen_integer

theorem indicator_integer_mem (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (𝒪[K] : Set K).indicator (1 : K → ℂ) ∈ compactlySupportedLocallyConstant K ℂ := by
  have hU := isClopen_integer K
  refine ⟨?_, HasCompactSupport.intro
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace 𝒪[K]))
    fun x hx => Set.indicator_of_notMem hx _⟩
  rw [← LocallyConstant.coe_charFn ℂ hU]
  exact (LocallyConstant.charFn ℂ hU).isLocallyConstant

/-- On the prime field `𝔽_p` the trace is the identity, so the standard character is Mathlib's
`ZMod.stdAddChar`. Catches a sign flip `exp(-2πi Tr(a)/p)`.
Catalogue: nt-def-standard-additive-character. -/
theorem standardAddChar_zmod (p : ℕ) [Fact p.Prime] :
    FiniteField.standardAddChar p (ZMod p) = ZMod.stdAddChar := by
  ext a
  simp only [FiniteField.standardAddChar, Algebra.trace_self, AddChar.compAddMonoidHom_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq]

/-- `ψ(1) = e^{2πi/3}` on `𝔽₃`. Catches a sign flip and the trivial character.
Catalogue: nt-def-standard-additive-character. -/
theorem standardAddChar_zmod_three_one :
    FiniteField.standardAddChar 3 (ZMod 3) 1 = Complex.exp (2 * Real.pi * I / 3) := by
  rw [standardAddChar_zmod]
  have h := ZMod.stdAddChar_coe (N := 3) 1
  simpa using h

/-- The standard character of every finite field is nontrivial (the trace is onto `𝔽_p`).
Catches a character that forgets the trace (e.g. through the zero map).
Catalogue: nt-def-standard-additive-character. -/
theorem standardAddChar_ne_one (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] : FiniteField.standardAddChar p F ≠ 1 := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  obtain rfl : ringChar F = p := ringChar.eq F p
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  intro h
  apply ha
  apply ZMod.injective_stdAddChar
  have := DFunLike.congr_fun h a
  simpa [FiniteField.standardAddChar] using this

/-- Agreement with Mathlib, in full generality: `f̂` is `VectorFourier.fourierIntegral` for the
pairing `-B.flip` (Mathlib's transform has `ψ(-L(Z, Y))`). Catches the sign `ψ(-B(Y, Z))`, which
is Mathlib's transform for `B.flip`.
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_eq_fourierIntegral {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] [MeasurableSpace V] (ψ : AddChar R Circle)
    (μ : Measure V) (B : W →ₗ[R] V →ₗ[R] R) (f : V → ℂ) :
    VectorFourier.pairingFourier ψ μ B f = VectorFourier.fourierIntegral ψ μ (-B.flip) f := by
  funext Y
  simp [VectorFourier.pairingFourier, VectorFourier.fourierIntegral]

/-- `f̂(Y) = ∫ ψ(B(Y, Z)) f(Z) dZ`, the source's formula (8.2.3). Catches the sign `ψ(-B(Y, Z))`.
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_apply {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [MeasurableSpace V] (ψ : AddChar R Circle) (μ : Measure V)
    (B : W →ₗ[R] V →ₗ[R] R) (f : V → ℂ) (Y : W) :
    VectorFourier.pairingFourier ψ μ B f Y = ∫ Z, ψ (B Y Z) • f Z ∂μ := by
  simp [pairingFourier_eq_fourierIntegral, VectorFourier.fourierIntegral]

/-- On `ZMod N` with the counting measure and `B(Y, Z) = YZ`, `f̂(Y) = ∑_Z f(Z) ψ(YZ)` is
Mathlib's `ZMod.dft f (-Y)` (Mathlib's transform has `ψ(-YZ)`). Catches the sign `ψ(-B(Y, Z))`.
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_zmod_eq_dft {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (Y : ZMod N) :
    VectorFourier.pairingFourier ZMod.toCircle Measure.count (LinearMap.mul (ZMod N) (ZMod N))
      f Y = ZMod.dft f (-Y) := by
  rw [ZMod.dft_apply, pairingFourier_apply, integral_count]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [LinearMap.mul_apply', Circle.smul_def, ZMod.stdAddChar_apply, mul_neg, neg_neg, mul_comm Y Z]

/-- The inverse transform `fˇ` (`ψ⁻¹`) on `ZMod N` is Mathlib's `ZMod.dft`.
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_inv_zmod_eq_dft {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (Y : ZMod N) :
    VectorFourier.pairingFourier ZMod.toCircle⁻¹ Measure.count (LinearMap.mul (ZMod N) (ZMod N))
      f Y = ZMod.dft f Y := by
  rw [ZMod.dft_apply, pairingFourier_apply, integral_count]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [LinearMap.mul_apply', AddChar.inv_apply, Circle.smul_def, ZMod.stdAddChar_apply,
    mul_comm Y Z]

/-- The transform of the point mass at `1 ∈ 𝔽₃` is `Y ↦ ψ(Y)`, so `δ̂₁(1) = e^{2πi/3}`.
Catches the sign `ψ(-B(Y, Z))` (which gives `e^{-2πi/3}`).
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_zmod_three_single :
    VectorFourier.pairingFourier ZMod.toCircle Measure.count (LinearMap.mul (ZMod 3) (ZMod 3))
      (Pi.single 1 1) 1 = Complex.exp (2 * Real.pi * I / 3) := by
  rw [pairingFourier_apply, integral_count, Finset.sum_eq_single (1 : ZMod 3)
    (fun b _ hb => by rw [Pi.single_eq_of_ne hb, smul_zero])
    (by simp only [Finset.mem_univ, not_true_eq_false, LinearMap.mul_apply_apply, mul_one,
      Pi.single_eq_same, IsEmpty.forall_iff])]
  rw [Pi.single_eq_same, LinearMap.mul_apply', mul_one, Circle.smul_def, smul_eq_mul, mul_one,
    ← ZMod.stdAddChar_apply]
  simpa using ZMod.stdAddChar_coe (N := 3) 1

/-- Scaling `dZ` by `c` scales `f̂` by `c`.
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_smul_measure {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [MeasurableSpace V] (ψ : AddChar R Circle) (μ : Measure V)
    (B : W →ₗ[R] V →ₗ[R] R) (c : ENNReal) (f : V → ℂ) :
    VectorFourier.pairingFourier ψ (c • μ) B f = c.toReal • VectorFourier.pairingFourier ψ μ B f :=
  funext fun _ => integral_smul_measure _ c

/-- `3^{-1/2}` times counting measure is self-dual on `𝔽₃` for `ψ(YZ)`: `(f̂)ˇ = f`.
Catches `fˇ` taken with `ψ` instead of `ψ⁻¹` (which gives `f(-Y)`).
Catalogue: nt-def-fourier-transform. -/
theorem isSelfDualMeasure_zmod_three : VectorFourier.IsSelfDualMeasure ZMod.toCircle
    (ENNReal.ofReal (Real.sqrt 3)⁻¹ • Measure.count) (LinearMap.mul (ZMod 3) (ZMod 3)) := by
  refine ⟨fun f _ => funext fun Y => ?_,
    Measure.IsAddHaarMeasure.smul Measure.count
      (ENNReal.ofReal_pos.2 (inv_pos.2 (Real.sqrt_pos.2 (by norm_num)))).ne' ENNReal.ofReal_ne_top⟩
  have hc : (ENNReal.ofReal (Real.sqrt 3)⁻¹).toReal = (Real.sqrt 3)⁻¹ :=
    ENNReal.toReal_ofReal (by positivity)
  have h3 : ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ * 3 : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3' := congrArg Complex.ofReal h3
  rw [pairingFourier_smul_measure, pairingFourier_smul_measure, hc,
    funext (pairingFourier_zmod_eq_dft f), Pi.smul_apply, pairingFourier_inv_zmod_eq_dft,
    ← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower, LinearEquiv.coe_coe, Pi.smul_apply,
    ZMod.dft_comp_neg, ZMod.dft_dft]
  simp only [neg_neg, Complex.real_smul, smul_eq_mul, Nat.cast_ofNat]
  push_cast at h3' ⊢
  linear_combination (f Y) * h3'

/-- Counting measure on `𝔽₃` is not self-dual: `(f̂)ˇ = 3f`. Catches a self-duality that
ignores the normalisation of `dZ`.
Catalogue: nt-def-fourier-transform. -/
theorem not_isSelfDualMeasure_count : ¬ VectorFourier.IsSelfDualMeasure ZMod.toCircle
    (Measure.count : Measure (ZMod 3)) (LinearMap.mul (ZMod 3) (ZMod 3)) := by
  intro h
  have := congrFun (h.1 (Pi.single 0 1) (mem_compactlySupportedLocallyConstant_zmod _)) 0
  rw [funext (pairingFourier_zmod_eq_dft (Pi.single 0 1)), pairingFourier_inv_zmod_eq_dft,
    ZMod.dft_comp_neg, ZMod.dft_dft] at this
  norm_num at this

/-- On `G = Multiplicative 𝔽₃`, `exp = ofAdd`, `f = δ₁`, `x = 1`, `μ = ofAdd 1`:
`h(Y) = ψ(-Y)`, so `h(1) = ψ(2)`. Catches a kernel that drops `μ` (giving `h(1) = 1`).
Catalogue: nt-def-the-schwartz-bruhat-function-h-x. -/
theorem unipotentFourierKernel_zmod_three :
    VectorFourier.unipotentFourierKernel ZMod.toCircle Measure.count
      (LinearMap.mul (ZMod 3) (ZMod 3)) Multiplicative.ofAdd (Pi.single 1 1) 1
      (Multiplicative.ofAdd 1) 1 = (ZMod.toCircle (2 : ZMod 3) : ℂ) := by
  have h2 : ((1 : Multiplicative (ZMod 3))⁻¹ * Multiplicative.ofAdd 1 * Multiplicative.ofAdd 2 *
      1 : Multiplicative (ZMod 3)) = 1 := by decide
  rw [VectorFourier.unipotentFourierKernel, pairingFourier_apply, integral_count,
    Finset.sum_eq_single (2 : ZMod 3) (fun b _ hb => by
      rw [Pi.single_eq_of_ne (by revert b; decide), smul_zero])
      (by simp only [Finset.mem_univ, not_true_eq_false, LinearMap.mul_apply_apply, one_mul,
        inv_one, mul_one, IsEmpty.forall_iff]), h2,
    Pi.single_eq_same, LinearMap.mul_apply', one_mul, Circle.smul_def, smul_eq_mul, mul_one]

/-- For commutative `G` and `μ = 1` the conjugation by `x` drops out: `h_{x,1} = (f ∘ exp)^`.
Catches a conjugation `x m exp(X) x` without the inverse.
Catalogue: nt-def-the-schwartz-bruhat-function-h-x. -/
theorem unipotentFourierKernel_comm_one {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [MeasurableSpace V] (ψ : AddChar R Circle) (μ : Measure V) (B : V →ₗ[R] V →ₗ[R] R)
    (f : Multiplicative V → ℂ) (x : Multiplicative V) :
    VectorFourier.unipotentFourierKernel ψ μ B Multiplicative.ofAdd f x 1 =
      VectorFourier.pairingFourier ψ μ B (f ∘ Multiplicative.ofAdd) := by
  rw [VectorFourier.unipotentFourierKernel]
  congr 1
  funext X
  rw [Function.comp_apply, mul_one, mul_comm x⁻¹, inv_mul_cancel_right]

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Against `d^×α = δ_ϖ` (`ϖ` a uniformiser, `|ϖ| = q⁻¹` for the module `|·|` of `K`)
and `φ = 1`, Tate's `Z(ωα^s, φ) = ω(ϖ) q^{-s}`, on its carrier `WeilRep.tateZeta`. Catches
`|α|^{s-1}` (the additive-measure integrand), `|α|^{-s}` and `ω⁻¹`.
Catalogue: nt-def-tate-local-zeta-integral-2. -/
theorem tateZeta_dirac_uniformiser [MeasurableSpace Kˣ] [MeasurableSingletonClass Kˣ]
    (ω : ContinuousMonoidHom Kˣ ℂˣ) (ϖ : Kˣ)
    (hϖ : distribHaarChar K ϖ = (Nat.card 𝓀[K] : NNReal)⁻¹) (s : ℂ) :
    WeilRep.tateZeta (Measure.dirac ϖ) ω.toMonoidHom s 1 = ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s) := by
  rw [WeilRep.tateZeta, integral_dirac, hϖ, Pi.one_apply, one_mul, NNReal.coe_inv,
    NNReal.coe_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), Complex.cpow_neg]
  rfl

/-- Against `δ_u`, `u` a unit (`|u| = 1`), `Z(ωα^s, φ) = φ(u) ω(u)`, independent of `s`.
Catches an unnormalised absolute value.
Catalogue: nt-def-tate-local-zeta-integral-2. -/
theorem tateZeta_dirac_unit [MeasurableSpace Kˣ] [MeasurableSingletonClass Kˣ]
    (ω : ContinuousMonoidHom Kˣ ℂˣ) (u : Kˣ) (hu : distribHaarChar K u = 1) (s : ℂ)
    (φ : K → ℂ) : WeilRep.tateZeta (Measure.dirac u) ω.toMonoidHom s φ = φ u * ω u := by
  rw [WeilRep.tateZeta, integral_dirac, hu, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
    mul_one]
  rfl

/-- Test (Tate's `L(s, ω)`, realised by `quasiCharacterLFactor`): for unramified `ω` the
`L`-factor has its pole (Lean's `0`) exactly where `ω(ϖ)|ϖ|^s = 1`; for ramified `ω` it is `1`,
no pole.
Catalogue: nt-def-local-l-function-gl-1-non-archimedean. -/
theorem quasiCharacterLFactor_eq_zero_iff (ω : ContinuousMonoidHom Kˣ ℂˣ) (ϖ : Kˣ)
    (hϖ : normalizedAbsValue K ϖ = (Nat.card 𝓀[K] : NNReal)⁻¹) (s : ℂ) :
    ((∀ u : Kˣ, normalizedAbsValue K u = 1 → ω u = 1) →
      (quasiCharacterLFactor K ω.toMonoidHom s = 0 ↔ (Nat.card 𝓀[K] : ℂ) ^ (-s) * ω ϖ = 1)) ∧
    (∀ u : Kˣ, normalizedAbsValue K u = 1 → ω u ≠ 1 →
      quasiCharacterLFactor K ω.toMonoidHom s = 1) :=
  ⟨fun hω => by
    rw [LocalLanglandsSanity.quasiCharacterLFactor_of_unramified K _ hω ϖ hϖ, inv_eq_zero,
      sub_eq_zero, eq_comm]; rfl,
   fun u hu hωu => LocalLanglandsSanity.quasiCharacterLFactor_of_ramified K _ u hu hωu s⟩

variable [MeasurableSpace K] [BorelSpace K]

/-- Characterisation: a solution `E` of JL's functional equation whose right side is somewhere
nondegenerate is the root number. Catches `ε` taken for `ψ⁻¹`, `ω⁻¹` or at `1 - s`.
Catalogue: nt-def-local-epsilon-factor-root-number. -/
theorem rootNumber_eq_of_isLocalEpsilonFactor (ψ : AddChar K Circle) (μ : Measure K)
    (hμ : VectorFourier.IsSelfDualMeasure ψ μ (LinearMap.mul K K))
    (ω : ContinuousMonoidHom Kˣ ℂˣ) (E : ℂ → ℂ) (hE : IsLocalEpsilonFactor K μ ψ ω.toMonoidHom E)
    (s₀ : ℂ) (hU : ∀ᶠ s in nhds s₀, ∃ f ∈ compactlySupportedLocallyConstant K ℂ,
      Integrable (tateIntegrand K ω.toMonoidHom s f) μ ∧
      Integrable (tateIntegrand K ω.toMonoidHom⁻¹ (1 - s)
        fun y => Fourier.fourierIntegral ψ μ f (-y)) μ ∧
      (∫ x, tateIntegrand K ω.toMonoidHom s f x ∂μ) / quasiCharacterLFactor K ω.toMonoidHom s ≠ 0) :
    rootNumber K ψ μ hμ ω = E :=
  funext fun s => congrFun (LocalLanglandsSanity.localEpsilonFactor_eq_of_isLocalEpsilonFactor K μ
    ψ ω.toMonoidHom E hE s₀ hU) s

/-- For `ψ` of conductor `𝒪_K` (`ψ(y𝒪) = 1 ↔ y ∈ 𝒪`) and a Haar `μ`, `1̂_𝒪 = μ(𝒪) 1_𝒪`.
Catches the transform of `1_𝒪` taken without the character (it would be `μ(𝒪)` everywhere).
Catalogue: nt-def-fourier-transform. -/
theorem pairingFourier_indicator_integer (ψ : AddChar K Circle) (μ : Measure K)
    [μ.IsAddHaarMeasure] (hψ : ∀ y : K, (∀ x ∈ 𝒪[K], ψ (y * x) = 1) ↔ y ∈ 𝒪[K]) :
    VectorFourier.pairingFourier ψ μ (LinearMap.mul K K) ((𝒪[K] : Set K).indicator 1) =
      (μ 𝒪[K]).toReal • (𝒪[K] : Set K).indicator 1 := by
  funext y
  simp only [pairingFourier_apply, LinearMap.mul_apply', Pi.smul_apply]
  by_cases hy : y ∈ 𝒪[K]
  · have h : (fun x => ψ (y * x) • (𝒪[K] : Set K).indicator (1 : K → ℂ) x) =
        (𝒪[K] : Set K).indicator 1 := by
      funext x
      by_cases hx : x ∈ 𝒪[K]
      · rw [Set.indicator_of_mem hx, (hψ y).2 hy x hx, one_smul]
      · rw [Set.indicator_of_notMem hx, smul_zero]
    rw [h, integral_indicator (isClopen_integer K).isOpen.measurableSet]
    simp only [Pi.one_apply, setIntegral_const, Set.indicator_of_mem hy, mul_one,
      Complex.real_smul, measureReal_def]
  · obtain ⟨x₀, hx₀, hne⟩ : ∃ x₀ ∈ 𝒪[K], ψ (y * x₀) ≠ 1 := by
      by_contra h
      push Not at h
      exact hy ((hψ y).1 h)
    have hI : ∫ x, ψ (y * x) • (𝒪[K] : Set K).indicator (1 : K → ℂ) x ∂μ =
        (ψ (y * x₀) : ℂ) * ∫ x, ψ (y * x) • (𝒪[K] : Set K).indicator (1 : K → ℂ) x ∂μ := by
      conv_lhs => rw [← integral_add_left_eq_self _ x₀]
      rw [← integral_const_mul]
      congr 1
      funext x
      have hx : x₀ + x ∈ 𝒪[K] ↔ x ∈ 𝒪[K] :=
        ⟨fun h => by simpa using sub_mem h hx₀, fun h => add_mem hx₀ h⟩
      have hind : (𝒪[K] : Set K).indicator (1 : K → ℂ) (x₀ + x) =
          (𝒪[K] : Set K).indicator 1 x := by
        by_cases h : x ∈ 𝒪[K]
        · rw [Set.indicator_of_mem (hx.2 h), Set.indicator_of_mem h, Pi.one_apply, Pi.one_apply]
        · rw [Set.indicator_of_notMem (mt hx.1 h), Set.indicator_of_notMem h]
      simp only [mul_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul, smul_eq_mul,
        hind]
      ring
    have h0 : ∫ x, ψ (y * x) • (𝒪[K] : Set K).indicator (1 : K → ℂ) x ∂μ = 0 := by
      have h1 : ((ψ (y * x₀) : ℂ) - 1) *
          ∫ x, ψ (y * x) • (𝒪[K] : Set K).indicator (1 : K → ℂ) x ∂μ = 0 := by
        rw [sub_mul, ← hI, one_mul, sub_self]
      refine (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun h => hne ?_)
      exact Subtype.ext (by simpa using h)
    rw [h0, Set.indicator_of_notMem hy, smul_zero]

/-- A measure self-dual for `ψ` of conductor `𝒪_K` gives `𝒪_K` volume `1` (`(1̂_𝒪)ˇ = μ(𝒪)² 1_𝒪`).
Catches a self-duality without the normalisation of `dZ` (any `c • μ` would pass).
Catalogue: nt-def-fourier-transform. -/
theorem measure_integer_eq_one (ψ : AddChar K Circle) (μ : Measure K)
    (hμ : VectorFourier.IsSelfDualMeasure ψ μ (LinearMap.mul K K))
    (hψ : ∀ y : K, (∀ x ∈ 𝒪[K], ψ (y * x) = 1) ↔ y ∈ 𝒪[K]) : (μ 𝒪[K]).toReal = 1 := by
  have := hμ.2
  have hψ' : ∀ y : K, (∀ x ∈ 𝒪[K], ψ⁻¹ (y * x) = 1) ↔ y ∈ 𝒪[K] := fun y => by
    simpa only [AddChar.inv_apply', inv_eq_one] using hψ y
  have h := congrFun (hμ.1 _ (indicator_integer_mem K)) 0
  have hlin : VectorFourier.pairingFourier ψ⁻¹ μ (LinearMap.mul K K)
      ((μ 𝒪[K]).toReal • (𝒪[K] : Set K).indicator 1) =
      (μ 𝒪[K]).toReal • VectorFourier.pairingFourier ψ⁻¹ μ (LinearMap.mul K K)
        ((𝒪[K] : Set K).indicator 1) := by
    funext y
    simp only [pairingFourier_apply, Pi.smul_apply, smul_comm _ ((μ 𝒪[K]).toReal)]
    exact integral_smul _ _
  rw [pairingFourier_indicator_integer K ψ μ hψ, hlin,
    pairingFourier_indicator_integer K ψ⁻¹ μ hψ'] at h
  simp only [Pi.smul_apply, Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply,
    Complex.real_smul, mul_one] at h
  have h' : (μ 𝒪[K]).toReal * (μ 𝒪[K]).toReal = 1 := by exact_mod_cast h
  nlinarith [ENNReal.toReal_nonneg (a := μ 𝒪[K])]

/-- Test (JL): `ε(s, ω, ψ) = 1` for `ψ` of conductor `𝒪_K` and a self-dual `μ`, given Tate's
functional equation (`∃ E, IsLocalEpsilonFactor …`) and Tate's computation for `φ = 1_𝒪` near
some `s₀`: both normalised zeta integrals `Z(ωα^s, 1_𝒪)/L(s, ω)` and
`Z(ω⁻¹α^{1-s}, 1_𝒪)/L(1-s, ω⁻¹)` converge and equal one constant `c ≠ 0` (`c = vol(𝒪ˣ)` for
unramified `ω`; for ramified `ω` they vanish, so `hZ` says `ω` is unramified). Proved from
`1̂_𝒪 = 1_𝒪` (`μ(𝒪) = 1`), Tate's uniqueness and the identity theorem. The value `1` is not the
fallback `0`; catches `ε` taken at `c • dx` (value `c`), and a mis-normalised transform.
Catalogue: nt-def-local-epsilon-factor-root-number. -/
theorem rootNumber_eq_one_unramified (ψ : AddChar K Circle) (μ : Measure K)
    (hμ : VectorFourier.IsSelfDualMeasure ψ μ (LinearMap.mul K K)) (ω : ContinuousMonoidHom Kˣ ℂˣ)
    (hψ : ∀ y : K, (∀ x ∈ 𝒪[K], ψ (y * x) = 1) ↔ y ∈ 𝒪[K])
    (hE : ∃ E, IsLocalEpsilonFactor K μ ψ ω.toMonoidHom E) (s₀ c : ℂ) (hc : c ≠ 0)
    (hZ : ∀ᶠ s in nhds s₀,
      Integrable (tateIntegrand K ω.toMonoidHom s ((𝒪[K] : Set K).indicator 1)) μ ∧
      Integrable (tateIntegrand K ω.toMonoidHom⁻¹ (1 - s) ((𝒪[K] : Set K).indicator 1)) μ ∧
      (∫ x, tateIntegrand K ω.toMonoidHom s ((𝒪[K] : Set K).indicator 1) x ∂μ) /
        quasiCharacterLFactor K ω.toMonoidHom s = c ∧
      (∫ x, tateIntegrand K ω.toMonoidHom⁻¹ (1 - s) ((𝒪[K] : Set K).indicator 1) x ∂μ) /
        quasiCharacterLFactor K ω.toMonoidHom⁻¹ (1 - s) = c) :
    rootNumber K ψ μ hμ ω = 1 := by
  obtain ⟨E, hE⟩ := hE
  have := hμ.2
  have hF : (fun y => Fourier.fourierIntegral ψ μ ((𝒪[K] : Set K).indicator (1 : K → ℂ)) (-y)) =
      (𝒪[K] : Set K).indicator 1 := by
    funext y
    have h := congrFun (pairingFourier_indicator_integer K ψ μ hψ) y
    rw [measure_integer_eq_one K ψ μ hμ hψ, one_smul] at h
    rw [← h, Fourier.fourierIntegral_def, pairingFourier_apply]
    simp only [mul_neg, neg_neg, LinearMap.mul_apply', mul_comm]
  have hmem := indicator_integer_mem K
  have hεE := LocalLanglandsSanity.localEpsilonFactor_eq_of_isLocalEpsilonFactor K μ ψ
    ω.toMonoidHom E hE s₀
    (hZ.mono fun s h => ⟨_, hmem, h.1, by rw [hF]; exact h.2.1, by rw [h.2.2.1]; exact hc⟩)
  have hloc : E =ᶠ[nhds s₀] fun _ => 1 := hZ.mono fun s h => by
    have e := hE.2 s _ hmem h.1 (by rw [hF]; exact h.2.1)
    rw [hF, h.2.2.1, h.2.2.2] at e
    exact (mul_eq_right₀ hc).1 e.symm
  have hE1 : E = 1 := AnalyticOnNhd.eq_of_eventuallyEq
    (hE.1.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const hloc
  funext s
  rw [rootNumber, hεE, hE1]

variable (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

omit [MeasurableSpace K] [BorelSpace K] in
/-- `L(s, 1) = (1 - q^{-s})⁻¹` for the trivial representation of `W_K`. Catches the sign
of the exponent and `q` the residue characteristic.
Catalogue: nt-def-local-l-function-and-epsilon-factor. -/
theorem weilLFactor_trivial (s : ℂ) :
    weilLFactor K Ks (Representation.trivial ℂ (WeilGroup K Ks) ℂ) s =
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ :=
  LocalLanglandsSanity.localLFunction_trivial K Ks (MonoidHom.fst _ _) s

omit [MeasurableSpace K] [BorelSpace K] in
/-- A character of `W_K` nontrivial on an inertia element has `L(s, χ) = 1`. Catches invariants
taken without inertia.
Catalogue: nt-def-local-l-function-and-epsilon-factor. -/
theorem weilLFactor_ramified (χ : WeilGroup K Ks →* ℂˣ) (i : weilGroup K Ks)
    (hi : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks, (i : Ks ≃ₐ[K] Ks) x = x)
    (hχ : χ (i : WeilGroup K Ks) ≠ 1) (s : ℂ) :
    weilLFactor K Ks (LocalLanglandsSanity.scalarRep.comp χ) s = 1 :=
  LocalLanglandsSanity.localLFunction_ramified K Ks (χ.comp (MonoidHom.fst _ _)) i hi hχ s

/-- On `ℚ_[p]` the valuative order is the order of norms. -/
theorem padic_valuation_lt_iff {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    valuation ℚ_[p] a < valuation ℚ_[p] b ↔ ‖a‖ < ‖b‖ := by
  rw [← (valuation ℚ_[p]).vlt_iff_lt, (Padic.mulValuation (p := p)).vlt_iff_lt]
  have h1p : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  by_cases hb : b = 0
  · simp only [Padic.mulValuation_toFun, WithZero.exp_neg, hb, ↓reduceIte, not_lt_zero,
      norm_zero, false_iff, not_lt, norm_nonneg]
  by_cases ha : a = 0
  · simp only [ha, Padic.mulValuation_toFun, ↓reduceIte, hb, WithZero.exp_neg, inv_pos,
      WithZero.exp_pos, norm_zero, norm_pos_iff, ne_eq, not_false_eq_true]
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    zpow_lt_zpow_iff_right₀ h1p]
  simp only [Padic.mulValuation, ha, hb, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, if_false]
  exact WithZero.exp_lt_exp

/-- The metric topology of `ℚ_[p]` is the valuative one. -/
instance padic_isValuativeTopology {p : ℕ} [Fact p.Prime] : IsValuativeTopology ℚ_[p] where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      have hy : ((p : ℚ_[p]) ^ n) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨Units.mk0 (valuation ℚ_[p] ((p : ℚ_[p]) ^ n)) (by simpa using hy), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((padic_valuation_lt_iff z _).1 hz).trans (by rwa [norm_pow])
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero ℚ_[p])
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      show valuation ℚ_[p] (w - x) < γ
      rw [← hy, padic_valuation_lt_iff, ← dist_eq_norm]
      exact hw

/-- `ℚ_[p]` is a nonarchimedean local field. -/
instance padic_isNonarchimedeanLocalField {p : ℕ} [Fact p.Prime] :
    IsNonarchimedeanLocalField ℚ_[p] where

section Degenerate

/-- The trivial σ-algebra `{∅, ℚ₃}` on `ℚ₃` (a non-Borel parameter). -/
abbrev botMeasurableSpace : MeasurableSpace ℚ_[3] := ⊥

attribute [local instance] botMeasurableSpace

/-- Under the trivial σ-algebra every compactly supported `g : ℚ₃ → ℂ` integrates to `0`: an
a.e.-strongly measurable `g` is constant (null sets are empty unless `μ = 0`), and a nonzero
constant is not compactly supported on the noncompact `ℚ₃`. -/
theorem integral_bot_eq_zero (μ : Measure ℚ_[3]) (g : ℚ_[3] → ℂ) (hg : HasCompactSupport g) :
    ∫ x, g x ∂μ = 0 := by
  by_cases hμ : μ = 0
  · rw [hμ, integral_zero_measure]
  by_cases hm : AEStronglyMeasurable g μ
  swap
  · exact integral_non_aestronglyMeasurable hm
  obtain ⟨h, hh, hgh⟩ := hm
  have hc : ∀ x, h x = h 0 := by
    intro x
    rcases MeasurableSpace.measurableSet_bot_iff.1
      (hh.measurable (measurableSet_singleton (h 0))) with h' | h'
    · exact absurd (show (0 : ℚ_[3]) ∈ h ⁻¹' {h 0} from rfl) (by rw [h']; exact id)
    · exact (show x ∈ h ⁻¹' {h 0} by rw [h']; trivial)
  have hnull : ∀ s : Set ℚ_[3], μ s = 0 → s = ∅ := by
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.1 (measurableSet_toMeasurable μ s) with h' | h'
    · exact Set.subset_eq_empty (subset_toMeasurable μ s) h'
    · rw [← measure_toMeasurable, h'] at hs
      exact absurd (Measure.measure_univ_eq_zero.1 hs) hμ
  have hg' : ∀ x, g x = h 0 := by
    intro x
    rw [← hc x]
    by_contra hne
    have h0 := hnull _ (ae_iff.1 hgh)
    exact (h0 ▸ (show x ∈ {a | ¬ g a = h a} from hne) : x ∈ (∅ : Set ℚ_[3]))
  by_cases hc0 : h 0 = 0
  · simp only [hg', hc0, integral_zero]
  have ht : tsupport g = Set.univ :=
    Set.eq_univ_of_forall fun x => subset_tsupport g
      (by simp only [Function.mem_support, hg', ne_eq, hc0, not_false_eq_true])
  exact absurd (ht ▸ hg.isCompact) (noncompact_univ ℚ_[3])

/-- Under the trivial σ-algebra no measure on `ℚ₃` is self-dual for any `ψ`: every Fourier
transform of a compactly supported function vanishes, so `(f̂)ˇ = 0 ≠ 1_{ℤ₃}`. -/
theorem not_isSelfDualMeasure_bot (ψ : AddChar ℚ_[3] Circle) (μ : Measure ℚ_[3]) :
    ¬ VectorFourier.IsSelfDualMeasure ψ μ (LinearMap.mul ℚ_[3] ℚ_[3]) := by
  rintro ⟨h, -⟩
  have hU : IsClopen (Metric.closedBall (0 : ℚ_[3]) 1) :=
    IsUltrametricDist.isClopen_closedBall 0 one_ne_zero
  have hf : Set.indicator (Metric.closedBall (0 : ℚ_[3]) 1) (1 : ℚ_[3] → ℂ) ∈
      compactlySupportedLocallyConstant ℚ_[3] ℂ := by
    refine ⟨?_, HasCompactSupport.intro (isCompact_closedBall 0 1)
      fun x hx => Set.indicator_of_notMem hx _⟩
    rw [← LocallyConstant.coe_charFn ℂ hU]
    exact (LocallyConstant.charFn ℂ hU).isLocallyConstant
  have hz : ∀ (φ : AddChar ℚ_[3] Circle) (g : ℚ_[3] → ℂ), HasCompactSupport g →
      VectorFourier.pairingFourier φ μ (LinearMap.mul ℚ_[3] ℚ_[3]) g = 0 := fun φ g hg =>
    funext fun Y => (pairingFourier_apply φ μ _ g Y).trans (integral_bot_eq_zero μ _
      (hg.smul_left (f := fun Z => φ (LinearMap.mul ℚ_[3] ℚ_[3] Y Z))))
  have h0 := congrFun (h _ hf) 0
  rw [hz ψ _ hf.2, hz ψ⁻¹ 0 HasCompactSupport.zero] at h0
  simp only [Pi.zero_apply, Metric.mem_closedBall, dist_self, zero_le_one, Set.indicator_of_mem,
    Pi.one_apply, zero_ne_one] at h0

end Degenerate

end TateThesisSanity
