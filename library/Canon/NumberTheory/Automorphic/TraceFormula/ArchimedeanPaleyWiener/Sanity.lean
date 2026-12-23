import Canon.NumberTheory.Automorphic.TraceFormula.ArchimedeanPaleyWiener
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section

open TopologicalSpace TraceFormula AutomorphicRepresentation MeasureTheory
open scoped ContDiff Topology Distributions SchwartzMap Manifold

namespace ArchimedeanPaleyWienerSanity

instance chartedSpaceMultiplicative (E : Type*) [TopologicalSpace E] :
    ChartedSpace E (Multiplicative E) :=
  inferInstanceAs (ChartedSpace E E)

/-- The trivial group, as `G(F_∞)` for `G = 1`. -/
abbrev Pt : Type := Multiplicative (Fin 0 → ℝ)

instance : Subsingleton Pt := inferInstanceAs (Subsingleton (Fin 0 → ℝ))

instance : Finite Pt := Finite.of_subsingleton

/-- `W = {±1}` acting on `ℝ`. -/
def signGroup : Subgroup (ℝ ≃ₗᵢ[ℝ] ℝ) := Subgroup.zpowers (LinearIsometryEquiv.neg ℝ)

theorem neg_mem_signGroup : LinearIsometryEquiv.neg ℝ ∈ signGroup := Subgroup.mem_zpowers _

theorem finite_signGroup : (signGroup : Set (ℝ ≃ₗᵢ[ℝ] ℝ)).Finite :=
  finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨2, two_pos, LinearIsometryEquiv.ext fun x => by simp [pow_two]⟩)

/-- The complex Dirac distribution at `a`. -/
def deltaC (a : ℝ) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.delta a)

theorem deltaC_apply (a : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : deltaC a φ = (φ a : ℂ) := by
  simp [deltaC, Distribution.delta_apply]

theorem deltaC_vanishing (a : ℝ) : Distribution.IsVanishingOn ⇑(deltaC a) {a}ᶜ := fun u hu => by
  rw [deltaC_apply, image_eq_zero_of_notMem_tsupport (fun h => hu h rfl), Complex.ofReal_zero]

/-- Lebesgue measure as a complex distribution on `ℝ`: `φ ↦ ∫ φ`. -/
def lebesgueC : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    volume (fun _ => (1 : ℂ)) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] ℂ)

theorem lebesgueC_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : lebesgueC φ = ∫ x, (φ x : ℂ) := by
  have h : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_const 1).locallyIntegrableOn _
  change TestFunction.integralAgainstBilinCLM _ _ _ φ = _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral h]
  simp

theorem lebesgueC_invariant (w : ℝ ≃ₗᵢ[ℝ] ℝ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (h : ∀ x, ψ x = φ (w x)) : lebesgueC ψ = lebesgueC φ := by
  rw [lebesgueC_apply, lebesgueC_apply]
  simp_rw [h]
  exact w.measurePreserving.integral_comp' (f := w.toMeasurableEquiv) (fun x => (φ x : ℂ))

/-- The bump centred at `1` with radii `1 < 2`. -/
def bump1 : ContDiffBump (1 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `bump1` as a test function. -/
def chi : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun := bump1
  contDiff' := bump1.contDiff
  hasCompactSupport' := bump1.hasCompactSupport
  tsupport_subset' := Set.subset_univ _

/-- `x ↦ bump1 (-x)` as a test function. -/
def chiNeg : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun x := bump1 (-x)
  contDiff' := bump1.contDiff.comp contDiff_neg
  hasCompactSupport' :=
    bump1.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding
  tsupport_subset' := Set.subset_univ _

theorem chi_eqOn : Set.EqOn (⇑chi) 1 (Metric.ball 1 1) := fun _ hx =>
  bump1.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

theorem chi_one : chi 1 = 1 := chi_eqOn (Metric.mem_ball_self one_pos)

theorem chiNeg_one : chiNeg 1 = 0 :=
  bump1.zero_of_le_dist (by simp [bump1, Real.dist_eq]; norm_num)

/-- `chi`, a cutoff for `deltaC 1`: `1` on the neighbourhood `ball 1 1` of `{1}`. -/
def chiCut : {χ : 𝓓((⊤ : Opens ℝ), ℝ) // ∃ C, IsCompact C ∧
    Distribution.IsVanishingOn ⇑(deltaC 1) Cᶜ ∧ ∃ U ∈ 𝓝ˢ C, Set.EqOn (⇑χ) 1 U} :=
  ⟨chi, {1}, isCompact_singleton, deltaC_vanishing 1, Metric.ball 1 1,
    by rw [nhdsSet_singleton]; exact Metric.ball_mem_nhds 1 one_pos, chi_eqOn⟩

theorem chiNeg_zero : chiNeg 0 = 1 :=
  bump1.one_of_mem_closedBall (by simp [bump1, Real.dist_eq])

/-- The bump centred at `a` with radii `1 < 2`. -/
def bumpAt (a : ℝ) : ContDiffBump a := ⟨1, 2, one_pos, one_lt_two⟩

/-- `bumpAt a` as a test function. -/
def chiAt (a : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun := bumpAt a
  contDiff' := (bumpAt a).contDiff
  hasCompactSupport' := (bumpAt a).hasCompactSupport
  tsupport_subset' := Set.subset_univ _

theorem chiAt_eqOn (a : ℝ) : Set.EqOn (⇑(chiAt a)) 1 (Metric.ball a 1) := fun _ hx =>
  (bumpAt a).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

/-- `chiAt a`, a cutoff for `deltaC a`: `1` on the neighbourhood `ball a 1` of `{a}`. -/
def cutAt (a : ℝ) : {χ : 𝓓((⊤ : Opens ℝ), ℝ) // ∃ C, IsCompact C ∧
    Distribution.IsVanishingOn ⇑(deltaC a) Cᶜ ∧ ∃ U ∈ 𝓝ˢ C, Set.EqOn (⇑χ) 1 U} :=
  ⟨chiAt a, {a}, isCompact_singleton, deltaC_vanishing a, Metric.ball a 1,
    by rw [nhdsSet_singleton]; exact Metric.ball_mem_nhds a one_pos, chiAt_eqOn a⟩

/-- `x ↦ chiAt a x * φ (b + x)` as a test function. -/
def cutTranslate (a b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun x := chiAt a x * φ (b + x)
  contDiff' := (chiAt a).contDiff.mul (φ.contDiff.comp (contDiff_const.add contDiff_id))
  hasCompactSupport' := (chiAt a).hasCompactSupport.mul_right
  tsupport_subset' := Set.subset_univ _

theorem riesz_im (z : ℂ) :
    (InnerProductSpace.toDual ℝ ℝ).symm (Complex.imCLM.comp (z • Complex.ofRealCLM)) = z.im := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := 1)
    (y := Complex.imCLM.comp (z • Complex.ofRealCLM))
  simpa [RCLike.inner_apply] using h

theorem parts_bot (z : ℂ) :
    (infinitesimalCharacterParts (⊥ : Submodule ℝ ℝ) (z • Complex.ofRealCLM)).2 = z.im := by
  simp only [infinitesimalCharacterParts, riesz_im]
  exact Submodule.starProjection_eq_self_iff.2 (by rw [Submodule.bot_orthogonal_eq_top]; trivial)

theorem parts_top (ν : ℝ →L[ℝ] ℂ) :
    (infinitesimalCharacterParts (⊤ : Submodule ℝ ℝ) ν).2 = 0 := by
  have hb : ∀ y ∈ (⊤ : Submodule ℝ ℝ)ᗮ, y = 0 := fun y hy => by
    rw [Submodule.top_orthogonal_eq_bot] at hy; exact hy
  exact hb _ (Submodule.starProjection_apply_mem _ _)

/-- `𝔥 = 𝔞_0 = ℝ`, `W = {±1}`, one parabolic with `𝔞_P = ℝ`, `G = Multiplicative ℝ`,
`exp = id`, `‖x‖ = e^{|x|}`, so `log ‖exp H‖ = |H|`. -/
def cartanLine : ArchimedeanCartan ℝ (Multiplicative ℝ)
    (fun x => Real.exp |Multiplicative.toAdd x|) Unit where
  weyl := signGroup
  finite_weyl := finite_signGroup
  a0 := ⊤
  aP _ := ⊤
  aP_le _ := le_rfl
  proj _ := LinearMap.codRestrict ⊤ LinearMap.id fun _ => trivial
  proj_coe _ _ := rfl
  exp := AddMonoidHom.toMultiplicative (⊤ : Submodule ℝ ℝ).subtype.toAddMonoidHom
  norm_le_log_height H := by simp [Real.log_exp]

/-- On the trivial group every function is in `H(G(F_∞))`. -/
theorem archimedeanHeckeAlgebra_point : archimedeanHeckeAlgebra 𝓘(ℝ, Fin 0 → ℝ) Pt ⊤ = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  show (_ ∧ _) ∧ _
  refine ⟨⟨?_, Set.subsingleton_of_subsingleton.isCompact⟩,
    FiniteDimensional.finiteDimensional_submodule _⟩
  have : f = fun _ => f 1 := funext fun x => congrArg f (Subsingleton.elim x 1)
  rw [this]; exact contMDiff_const

/-- The constant `1` on the non-compact line is not in `H(G(F_∞))` (not compactly supported). -/
theorem one_not_mem_archimedeanHeckeAlgebra :
    (fun _ => 1 : Multiplicative ℝ → ℂ) ∉ archimedeanHeckeAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) ⊥ := by
  intro h
  have hc : HasCompactSupport (fun _ => 1 : Multiplicative ℝ → ℂ) := h.1.2
  rw [HasCompactSupport, tsupport, Function.support_const one_ne_zero, closure_univ] at hc
  exact noncompact_univ ℝ hc

/-- With `‖1‖ = 1`, `H_0` of the trivial group is everything (`log 1 = 0 ≤ 0`). -/
theorem archimedeanHeckeAlgebraOfHeight_point_zero :
    archimedeanHeckeAlgebraOfHeight 𝓘(ℝ, Fin 0 → ℝ) Pt ⊤ (fun _ => 1) 0 = ⊤ := by
  rw [archimedeanHeckeAlgebraOfHeight, archimedeanHeckeAlgebra_point, top_inf_eq, eq_top_iff]
  intro f _
  rw [LinearMap.mem_ker]
  funext x
  exact absurd x.2 (by simp)

/-- With `‖1‖ = 1`, `H_{-1}` of the trivial group is zero (`log 1 = 0 > -1`). -/
theorem archimedeanHeckeAlgebraOfHeight_point_neg :
    archimedeanHeckeAlgebraOfHeight 𝓘(ℝ, Fin 0 → ℝ) Pt ⊤ (fun _ => 1) (-1) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have h0 := congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hf).2) ⟨1, by simp⟩
  funext x
  rw [Subsingleton.elim x 1]
  exact h0

/-- For `H ≠ 0` in `𝔞_0`, `|‖exp H‖| > 1`: the norm is dominated by the LOGARITHM of the height. -/
theorem one_lt_abs_height {𝔥 G ι : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥] [Group G]
    {ht : G → ℝ} (C : ArchimedeanCartan 𝔥 G ht ι) (H : C.a0) (hH : H ≠ 0) :
    1 < |ht (C.exp (Multiplicative.ofAdd H))| := by
  have h1 := C.norm_le_log_height H
  have h2 : 0 < ‖(H : 𝔥)‖ := norm_pos_iff.2 (by simpa using hH)
  by_contra h3
  have h4 := Real.log_nonpos (abs_nonneg _) (not_lt.1 h3)
  rw [Real.log_abs] at h4
  linarith

/-- The transpose `𝔞_P^* → 𝔥^*` of the projection `𝔥 → 𝔞_P` is injective. -/
theorem dualMap_proj_injective {𝔥 G ι : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥]
    [Group G] {ht : G → ℝ} (C : ArchimedeanCartan 𝔥 G ht ι) (P : ι) :
    Function.Injective fun l : Module.Dual ℝ (C.aP P) => l ∘ₗ C.proj P := by
  intro l l' h
  ext H
  simpa [C.proj_coe] using LinearMap.congr_fun h (H : 𝔥)

/-- Degenerate height `ht ≡ 1`: `‖H‖ ≤ log 1 = 0` forces `𝔞_0 = 0`. -/
theorem a0_eq_bot_of_height_one {𝔥 G ι : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥]
    [Group G] (C : ArchimedeanCartan 𝔥 G (fun _ => 1) ι) : C.a0 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h := C.norm_le_log_height ⟨x, hx⟩
  rw [Real.log_one, norm_le_zero_iff] at h
  exact (Submodule.mem_bot ℝ).2 h

/-- `δ_0 ∈ ℰ(ℝ)^{±1}`. -/
theorem deltaC_zero_mem : deltaC 0 ∈ invariantCompactDistributions signGroup := by
  refine ⟨⟨{0}, isCompact_singleton, deltaC_vanishing 0⟩, fun w _ φ ψ h => ?_⟩
  rw [deltaC_apply, deltaC_apply, h, map_zero]

/-- `δ_1 ∉ ℰ(ℝ)^{±1}`: it is compactly supported but not `W`-invariant. -/
theorem deltaC_one_not_mem : deltaC 1 ∉ invariantCompactDistributions signGroup := by
  rintro ⟨-, hW⟩
  have h := hW _ neg_mem_signGroup chi chiNeg fun _ => rfl
  rw [deltaC_apply, deltaC_apply, chiNeg_one, chi_one] at h
  norm_num at h

/-- `φ ↦ ∫ φ` is `{±1}`-invariant but not in `ℰ(ℝ)^{±1}`: it vanishes off no compact set. -/
theorem lebesgueC_not_mem :
    (∀ w ∈ signGroup, ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ), (∀ x, ψ x = φ (w x)) →
      lebesgueC ψ = lebesgueC φ) ∧ lebesgueC ∉ invariantCompactDistributions signGroup := by
  refine ⟨fun w _ => lebesgueC_invariant w, ?_⟩
  rintro ⟨⟨C, hC, hT⟩, -⟩
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  let f : ContDiffBump (R + 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    { toFun := f, contDiff' := f.contDiff, hasCompactSupport' := f.hasCompactSupport,
      tsupport_subset' := Set.subset_univ _ }
  have hsub : tsupport φ ⊆ Cᶜ := by
    intro x hx hxC
    have hx' : x ∈ Metric.closedBall (R + 2) 1 := by
      rw [show tsupport φ = tsupport f from rfl, f.tsupport_eq] at hx; exact hx
    have h0 := hR hxC
    rw [Metric.mem_closedBall, Real.dist_eq] at hx' h0
    rw [sub_zero] at h0
    have := abs_le.1 hx'
    have := abs_le.1 h0
    linarith
  have h := hT φ hsub
  rw [lebesgueC_apply, integral_complex_ofReal (f := fun x => φ x)] at h
  have hpos : 0 < ∫ x, f x := f.integral_pos
  exact hpos.ne' (Complex.ofReal_eq_zero.1 h)

/-- Degenerate `W = 1`: every compactly supported distribution is invariant, so `δ_1 ∈ ℰ(ℝ)^1`. -/
theorem deltaC_one_mem_bot : deltaC 1 ∈ invariantCompactDistributions ⊥ := by
  refine ⟨⟨{1}, isCompact_singleton, deltaC_vanishing 1⟩, fun w hw φ ψ h => ?_⟩
  rw [Subgroup.mem_bot] at hw
  subst hw
  rw [deltaC_apply, deltaC_apply, h]
  rfl

/-- `δ̂_1(ν) = e^{ν(1)}`; for `ν = (1 + i)x`, `e^{1+i}`. -/
theorem adjointFourierTransform_deltaC_one :
    adjointFourierTransform (deltaC 1) chiCut ((1 + Complex.I) • Complex.ofRealCLM) =
      Complex.exp (1 + Complex.I) := by
  simp only [adjointFourierTransform, deltaC_apply, TestFunction.coe_mk, chiCut, chi_one,
    one_mul, smul_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
    smul_eq_mul, mul_one, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm]; exact Complex.re_add_im _

/-- `δ̂_1(2x) = e^2` (the sign of the exponent: not `e^{-2}`). -/
theorem adjointFourierTransform_deltaC_two :
    adjointFourierTransform (deltaC 1) chiCut ((2 : ℂ) • Complex.ofRealCLM) = Complex.exp 2 := by
  simp only [adjointFourierTransform, deltaC_apply, TestFunction.coe_mk, chiCut, chi_one,
    one_mul, smul_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
    smul_eq_mul, mul_one, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm]; exact Complex.re_add_im _

/-- `δ_a * δ_b = δ_{a+b}` on `ℝ`: `γ(φ) = φ(a + b)`, the translate `φ(· + x)`, not `φ(· - x)`. -/
theorem isConvolution_deltaC (a b : ℝ) :
    IsConvolution (deltaC a) (deltaC b) (deltaC (a + b)) := by
  intro φ
  refine ⟨cutAt a, cutTranslate a b φ, 0, fun x => ?_, fun x => ?_, ?_⟩
  · simp only [deltaC_apply, Complex.ofReal_re]
    rfl
  · simp [cutAt, deltaC_apply]
  · have h1 : chiAt a a = 1 := chiAt_eqOn a (Metric.mem_ball_self one_pos)
    simp [cutTranslate, deltaC_apply, h1, add_comm]

/-- `δ_1 * δ_2 = δ_3` on `ℝ`. -/
theorem isConvolution_deltaC_one_two : IsConvolution (deltaC 1) (deltaC 2) (deltaC 3) := by
  have h := isConvolution_deltaC 1 2
  norm_num at h
  exact h

/-- `δ_0 * δ_1 = δ_1 ≠ δ_0`: on `φ(x) = bump(-x)`, `δ_0(φ) = 1` but `(δ_0 * δ_1)(φ) = φ(1) = 0`. -/
theorem not_isConvolution_deltaC_zero_one : ¬ IsConvolution (deltaC 0) (deltaC 1) (deltaC 0) := by
  intro h
  obtain ⟨χ, ψre, ψim, hre, him, hγ⟩ := h chiNeg
  rw [deltaC_apply, deltaC_apply, deltaC_apply, hre, him] at hγ
  simp [deltaC_apply, chiNeg_zero, chiNeg_one] at hγ

/-- For `𝔞_G = 𝔥` the quotient is a point, and the constant `1` is a Schwartz function on it. -/
theorem one_mem_invariantSchwartzQuotient_top :
    (fun _ => 1 : ℝ → ℂ) ∈ invariantSchwartzQuotient signGroup ⊤ := by
  have hb : ∀ y ∈ (⊤ : Submodule ℝ ℝ)ᗮ, y = 0 := fun y hy => by
    rw [Submodule.top_orthogonal_eq_bot] at hy; exact hy
  have : Subsingleton ((⊤ : Submodule ℝ ℝ)ᗮ) :=
    ⟨fun a b => Subtype.ext ((hb _ a.2).trans (hb _ b.2).symm)⟩
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    HasCompactSupport.toSchwartzMap (f := fun _ => (1 : ℂ))
      Set.subsingleton_of_subsingleton.isCompact contDiff_const, fun _ => rfl⟩

/-- For `𝔞_G = 0` the constant `1` on `ℝ` is not Schwartz. -/
theorem one_not_mem_invariantSchwartzQuotient_bot :
    (fun _ => 1 : ℝ → ℂ) ∉ invariantSchwartzQuotient signGroup ⊥ := by
  rintro ⟨-, -, s, hs⟩
  obtain ⟨C, hC0, hC⟩ := s.decay 1 0
  have hmem : (C + 1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ)ᗮ := by
    rw [Submodule.bot_orthogonal_eq_top]; trivial
  have h1 := hC ⟨C + 1, hmem⟩
  have h3 : s ⟨C + 1, hmem⟩ = 1 := (hs _).symm
  rw [norm_iteratedFDeriv_zero, h3, pow_one, norm_one, mul_one] at h1
  change ‖(C + 1 : ℝ)‖ ≤ C at h1
  rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
  linarith

/-- `ν = (2 + 3i)x` on `𝔥 = ℝ`, `𝔞 = 0`: `Y_π = 3`, so `B_π(0) = B(3)`. -/
theorem shiftByInfinitesimalCharacter_test :
    shiftByInfinitesimalCharacter (fun x : ℝ => (x : ℂ)) ⊥
      ((2 + 3 * Complex.I) • Complex.ofRealCLM) 0 = 3 := by
  simp only [shiftByInfinitesimalCharacter, parts_bot]
  simp

/-- `𝔞 = 𝔥 = ℝ`: `Y_π = 0`, so `B_π(λ) = B(λ)`. -/
theorem shiftByInfinitesimalCharacter_top :
    shiftByInfinitesimalCharacter (fun x : ℝ => (x : ℂ)) ⊤
      ((2 + 3 * Complex.I) • Complex.ofRealCLM) ⟨5, trivial⟩ = 5 := by
  simp only [shiftByInfinitesimalCharacter, parts_top]
  simp

/-- `B^2(3) = B(6)`. -/
theorem dilate_test : dilate (fun x : ℝ => (x : ℂ)) 2 3 = 6 := by
  simp only [dilate, smul_eq_mul]; push_cast; norm_num

/-- `B^{1/2}(4) = B(2)`. -/
theorem dilate_half : dilate (fun x : ℝ => (x : ℂ)) (1 / 2) 4 = 2 := by
  simp only [dilate, smul_eq_mul]; push_cast; norm_num

/-- `ν_π = (2 + 3i)x`, `𝔞_M = 0`: `‖Y_π‖ = 3`. -/
theorem mem_imaginaryNormLevel_three :
    (2 + 3 * Complex.I) ∈ imaginaryNormLevel (⊥ : Submodule ℝ ℝ)
      (fun z : ℂ => z • Complex.ofRealCLM) 3 := by
  show ‖(infinitesimalCharacterParts _ _).2‖ = _
  rw [parts_bot]; simp

/-- `‖Y_π‖ = 3 ≠ 2 = ‖X_π‖`: the level reads the imaginary part. -/
theorem not_mem_imaginaryNormLevel_two :
    (2 + 3 * Complex.I) ∉ imaginaryNormLevel (⊥ : Submodule ℝ ℝ)
      (fun z : ℂ => z • Complex.ofRealCLM) 2 := by
  intro h
  change ‖(infinitesimalCharacterParts _ _).2‖ = _ at h
  rw [parts_bot] at h; norm_num at h

/-- Degenerate `𝔞_M = 𝔥 = ℝ`: every `Y_π = 0`, so `Π_{0,unit}` is everything. -/
theorem imaginaryNormLevel_top_zero {P : Type*} (ν : P → ℝ →L[ℝ] ℂ) :
    imaginaryNormLevel (⊤ : Submodule ℝ ℝ) ν 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  show ‖(infinitesimalCharacterParts _ _).2‖ = _
  rw [parts_top, norm_zero, NNReal.coe_zero]

end ArchimedeanPaleyWienerSanity

