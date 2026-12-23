import Canon.NumberTheory.Automorphic.TraceFormula.Kernel
import Canon.NumberTheory.PAdicHodge.Representation
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory
open scoped ContDiff Manifold ENNReal FourierTransform

noncomputable section

namespace TraceFormulaKernelSanity

/-- `ℤ`, written multiplicatively (discrete topology). -/
abbrev Zm := Multiplicative ℤ

/-- The indicator of `1 ∈ ℤ`. -/
def delta1 : Zm → ℂ := fun g => if g = 1 then 1 else 0

/-- `ℂ` with the indiscrete topology. -/
def IndiscreteC : Type := ℂ

instance : AddCommGroup IndiscreteC := inferInstanceAs (AddCommGroup ℂ)
instance : Module ℂ IndiscreteC := inferInstanceAs (Module ℂ ℂ)
instance : TopologicalSpace IndiscreteC := ⊤

/-- The identity `ℂ_indiscrete → ℂ`. -/
def indiscreteId : IndiscreteC →ₗ[ℂ] ℂ where
  toFun z := (z : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The symmetric group `S₃`. -/
abbrev P3 := Equiv.Perm (Fin 3)

instance : MeasurableSpace P3 := ⊤
instance : DiscreteMeasurableSpace P3 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The step `C(S₃) → ⊤`. -/
def topStep : (P3 → ℂ) →ₗ[ℂ] (⊤ : Submodule ℂ (P3 → ℂ)) :=
  LinearMap.codRestrict ⊤ LinearMap.id fun _ => trivial

/-- Evaluation at `a`, the orbital integral over the point `{a}`. -/
def evalAt (a : P3) : Module.Dual ℂ (⊤ : Submodule ℂ (P3 → ℂ)) :=
  (LinearMap.proj a).comp (Submodule.subtype ⊤)

/-- The orbital integral `f ↦ ∑_{g ∈ S₃} f(g (0 1) g⁻¹)` over the class of `(0 1)`. -/
def orbitalSwap : Module.Dual ℂ (⊤ : Submodule ℂ (P3 → ℂ)) where
  toFun f := ∑ g : P3, (f : P3 → ℂ) (g * Equiv.swap 0 1 * g⁻¹)
  map_add' f f' := by simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, RingHom.id_apply]

/-- The zero space `ℝ⁰`. -/
abbrev A0 := Fin 0 → ℝ

instance : MeasurableSpace (Module.Dual ℝ A0) := ⊤
instance : DiscreteMeasurableSpace (Module.Dual ℝ A0) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `ℤ/2`, written multiplicatively. -/
abbrev G2 := Multiplicative (ZMod 2)

instance : MeasurableSpace G2 := ⊤

/-- The coset space `⊥\ℤ/2`. -/
abbrev Q2 := Quotient (QuotientGroup.rightRel (⊥ : Subgroup G2))

instance : DiscreteMeasurableSpace Q2 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The indicator of the coset `⊥ · 1`. -/
def delta1Q : Q2 → ℂ := Set.indicator {Quotient.mk'' 1} fun _ => 1

/-- The unipotent representation `n ↦ [[1, n], [0, 1]]` of `ℤ` on `ℂ²`. -/
def jordanRep : Representation ℂ (Multiplicative ℤ) (ℂ × ℂ) where
  toFun n :=
    { toFun := fun v => (v.1 + (n.toAdd : ℂ) * v.2, v.2)
      map_add' := fun v w => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (by simp only [Prod.snd_add])
      map_smul' := fun c v => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]) }
  map_one' := LinearMap.ext fun v => Prod.ext
    (by simp only [Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, toAdd_one,
      Int.cast_zero, zero_mul, add_zero]) rfl
  map_mul' m n := LinearMap.ext fun v => Prod.ext
    (by simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, toAdd_mul,
      Int.cast_add]; ring) rfl

/-- `Module.Dual ℝ ℝ ≃ₗ ℝ`, `μ ↦ μ(1)`. -/
abbrev dualEval : Module.Dual ℝ ℝ ≃ₗ[ℝ] ℝ := LinearMap.ringLmapEquivSelf ℝ ℝ ℝ

/-- `Module.Dual ℝ ℝ` with the Borel structure of `ℝ` through `μ ↦ μ(1)`. -/
instance : MeasurableSpace (Module.Dual ℝ ℝ) := MeasurableSpace.comap dualEval inferInstance

/-- `μ ↦ μ(1)` as a measurable equivalence `Module.Dual ℝ ℝ ≃ᵐ ℝ`. -/
def dualEvalMeas : Module.Dual ℝ ℝ ≃ᵐ ℝ where
  toEquiv := dualEval.toEquiv
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    change Measurable (dualEval.symm : ℝ → Module.Dual ℝ ℝ)
    rintro s ⟨t, ht, rfl⟩
    rw [← Set.preimage_comp]
    convert ht
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, LinearEquiv.apply_symm_apply]

/-- `dλ = (2π)⁻¹ dμ`: `(2π)⁻¹` times Lebesgue measure in `μ = μ(1)`, `λ = iμ`. -/
def dualLebesgue : Measure (Module.Dual ℝ ℝ) :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ).map dualEvalMeas.symm

/-- A two-point `Λ = Bool` for one class: `I(true)` is the twist of the trivial representation
of `ℝ` (multiplicatively) by `x ↦ e^x`, `I(false)` the trivial representation. -/
def boolFamily : Unit → Bool → Representation ℂ (Multiplicative ℝ) ℂ := fun _ b =>
  if b then Representation.expCharTwist (Representation.trivial ℂ _ ℂ) (MonoidHom.id _)
    Complex.ofRealCLM.toLinearMap else Representation.trivial ℂ _ ℂ

/-- The character `x ↦ e^{ν(H_G(x))}` as a `G →* ℂˣ`. -/
def expChar {G 𝔞 : Type*} [Group G] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (HG : G →* Multiplicative 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) : G →* ℂˣ :=
  MonoidHom.toHomUnits (Complex.expMonoidHom.comp
    ((AddMonoidHom.toMultiplicative ν.toAddMonoidHom).comp HG))

/-- `δ_{⊥·1} ∈ L²(⊥\ℤ/2)`. -/
theorem memLp_delta1Q : MemLp delta1Q 2 (Measure.count : Measure Q2) :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => by
      unfold delta1Q; by_cases hq : q ∈ ({Quotient.mk'' 1} : Set Q2) <;> simp [hq])

/-- The inner integral at `μ = t · id` is the Fourier transform `𝓕 h (t / 2π)`. -/
theorem integral_exp_dualEval_symm (h : ℝ → ℂ) (t : ℝ) :
    ∫ H, h H * Complex.exp (-((dualEval.symm t H : ℂ) * Complex.I)) =
      𝓕 h (t / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  simp only [smul_eq_mul, mul_comm (h H)]
  congr 2
  simp only [LinearMap.ringLmapEquivSelf_symm_apply, LinearMap.smulRight_apply, smul_eq_mul,
    Module.End.one_apply]
  push_cast
  field_simp

/-- Degenerate: with `G(ℚ) = G`, every `φ ∈ C^r(G(ℚ)\G/K₀)` is constant. -/
theorem contMDiffFunctionsLevel_top_const {G E H Ginf Gfin : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H)
    [TopologicalSpace Ginf] [ChartedSpace H Ginf] (ι : Ginf → G) [Group Gfin]
    [TopologicalSpace Gfin] (j : Gfin →* G) (r : ℕ∞) (K₀ : Subgroup Gfin) {φ : G → ℂ}
    (hφ : φ ∈ AutomorphicForm.contMDiffFunctionsLevel ⊤ 𝓜 ι j r K₀) (x : G) : φ x = φ 1 := by
  obtain ⟨hΓ, -, -⟩ := hφ
  simpa using hΓ x trivial 1

/-- `δ₁ ∈ C^∞(⊥\ℤ/⊥)`: not right invariant under `ℤ`, but under the open compact `⊥`. -/
theorem delta1_mem_level : delta1 ∈ AutomorphicForm.contMDiffFunctionsLevel (⊥ : Subgroup Zm)
    𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : Zm)) (MonoidHom.id Zm) ⊤ ⊥ := by
  refine ⟨fun γ hγ x => ?_, fun k hk x => ?_, fun x => contMDiff_const⟩
  · rw [Subgroup.mem_bot.1 hγ, one_mul]
  · rw [Subgroup.mem_bot.1 hk, map_one, mul_one]

/-- `δ₁ ∈ C^∞(⊥\ℤ)`, the direct limit over open compact `K₀`, reached at `K₀ = ⊥`. -/
theorem delta1_mem_contMDiffFunctions : delta1 ∈ AutomorphicForm.contMDiffFunctions
    (⊥ : Subgroup Zm) 𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : Zm)) (MonoidHom.id Zm) ⊤ :=
  Submodule.mem_iSup_of_mem ⟨⊥, isOpen_discrete _, by
    rw [Subgroup.coe_bot]; exact (Set.finite_singleton 1).isCompact⟩ delta1_mem_level

/-- Agreement: with the usual topology on the step `ℂ`, the identity is a distribution. -/
theorem id_mem_distributions_standard : (LinearMap.id : Module.Dual ℂ ℂ) ∈
    TraceFormula.distributions (fun _ : Unit => ℂ) (fun _ => LinearMap.id) :=
  fun _ => continuous_id

/-- Non-instance: with the indiscrete topology on the step, the identity is not continuous, so
not a distribution. -/
theorem id_not_mem_distributions_indiscrete : (LinearMap.id : Module.Dual ℂ ℂ) ∉
    TraceFormula.distributions (fun _ : Unit => IndiscreteC) (fun _ => indiscreteId) := by
  intro h
  have ho : IsOpen ((indiscreteId : IndiscreteC → ℂ) ⁻¹' Metric.ball 0 1) :=
    Metric.isOpen_ball.preimage (h ())
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h0
  · have h1 : (show IndiscreteC from (0 : ℂ)) ∈
        (indiscreteId : IndiscreteC → ℂ) ⁻¹' Metric.ball 0 1 := by
      show dist (0 : ℂ) 0 < 1
      simp
    rw [h0] at h1
    exact h1
  · have h2 : (show IndiscreteC from (2 : ℂ)) ∈
        (indiscreteId : IndiscreteC → ℂ) ⁻¹' Metric.ball 0 1 := by
      rw [h0]; trivial
    have h2' : dist (2 : ℂ) 0 < 1 := h2
    rw [Complex.dist_eq] at h2'
    norm_num at h2'

/-- In `S₃`, `f^y(x) = f(y x y⁻¹)`: for `y = (0 1 2)`, `δ_{(0 1)}^y((2 0)) = 1`. -/
theorem conjTestFunction_perm : TraceFormula.conjTestFunction (finRotate 3)
    (fun g : P3 => if g = Equiv.swap 0 1 then 1 else 0) (Equiv.swap 2 0) = (1 : ℕ) := by
  unfold TraceFormula.conjTestFunction
  decide

/-- Evaluation at the central `1` (the trace-like `f ↦ f(1)`) is invariant. -/
theorem evalAt_one_mem : evalAt 1 ∈
    TraceFormula.invariantDistributions (fun _ : Unit => P3 → ℂ) (fun _ => topStep) := by
  refine ⟨fun _ => continuous_apply 1, fun y f f' h => ?_⟩
  show (f' : P3 → ℂ) 1 = (f : P3 → ℂ) 1
  rw [h]
  simp [TraceFormula.conjTestFunction]

/-- Non-instance: point evaluation `f ↦ f((0 1))` at the non-central element `(0 1)` is not
invariant. -/
theorem evalAt_swap_not_mem : evalAt (Equiv.swap 0 1) ∉
    TraceFormula.invariantDistributions (fun _ : Unit => P3 → ℂ) (fun _ => topStep) := by
  rintro ⟨-, hinv⟩
  have := hinv (finRotate 3) ⟨fun g => if g = Equiv.swap 0 1 then 1 else 0, trivial⟩
    ⟨TraceFormula.conjTestFunction (finRotate 3) fun g => if g = Equiv.swap 0 1 then 1 else 0,
      trivial⟩ rfl
  have key : (if (finRotate 3 : P3) * Equiv.swap 0 1 * (finRotate 3)⁻¹ = Equiv.swap 0 1 then
      (1 : ℂ) else 0) = if (Equiv.swap 0 1 : P3) = Equiv.swap 0 1 then 1 else 0 := this
  rw [if_neg (by decide), if_pos rfl] at key
  exact zero_ne_one key

/-- Characterisation: the orbital integral `f ↦ ∑_g f(g (0 1) g⁻¹)` over the non-central class
of `(0 1)` is invariant (conjugation permutes the class), unlike point evaluation at `(0 1)`. -/
theorem orbitalSwap_mem : orbitalSwap ∈
    TraceFormula.invariantDistributions (fun _ : Unit => P3 → ℂ) (fun _ => topStep) := by
  refine ⟨fun _ => ?_, fun y f f' h => ?_⟩
  · show Continuous fun φ : P3 → ℂ => ∑ g : P3, φ (g * Equiv.swap 0 1 * g⁻¹)
    exact continuous_finsetSum _ fun g _ => continuous_apply _
  · show ∑ g : P3, (f' : P3 → ℂ) (g * Equiv.swap 0 1 * g⁻¹) =
      ∑ g : P3, (f : P3 → ℂ) (g * Equiv.swap 0 1 * g⁻¹)
    rw [h]
    simp only [TraceFormula.conjTestFunction]
    exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun g => by
      simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc]

/-- Characterisation: `(f^y)^z = f^{yz}` (for `f(y x y⁻¹)`; `f(y⁻¹ x y)` gives `f^{zy}`). -/
theorem conjTestFunction_conjTestFunction {G V : Type*} [Group G] (y z : G) (f : G → V) :
    TraceFormula.conjTestFunction z (TraceFormula.conjTestFunction y f) =
      TraceFormula.conjTestFunction (y * z) f :=
  funext fun x => congrArg f (by simp only [mul_inv_rev, mul_assoc])

/-- Degenerate: `f^1 = f`. -/
theorem conjTestFunction_one {G V : Type*} [Group G] (f : G → V) :
    TraceFormula.conjTestFunction 1 f = f :=
  funext fun x => congrArg f (by simp only [one_mul, inv_one, mul_one])

/-- Degenerate (`𝔞_P = 0`): the dual of `dH = 2 δ₀` is `dλ = 2⁻¹ δ₀`. -/
theorem isFourierDual_two_inv :
    ((2 : ℝ≥0∞) • Measure.dirac (0 : A0)).IsFourierDual
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Module.Dual ℝ A0)) := by
  refine ⟨fun h _ _ => ?_, ⟨fun g => ?_⟩⟩
  · simp only [integral_smul_measure, integral_dirac, LinearMap.zero_apply, Complex.ofReal_zero,
      zero_mul, neg_zero, Complex.exp_zero, mul_one, smul_smul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  · have hg : (g + ·) = (id : Module.Dual ℝ A0 → Module.Dual ℝ A0) :=
      funext fun μ => LinearMap.ext fun x => by
        simp only [id, Subsingleton.elim x 0, map_zero]
    rw [hg, Measure.map_id]

/-- Non-instance: `2 δ₀` is not dual to `2 δ₀` (the constant `h = 1` gives `4 ≠ 1`). -/
theorem not_isFourierDual_two_two :
    ¬ ((2 : ℝ≥0∞) • Measure.dirac (0 : A0)).IsFourierDual
      ((2 : ℝ≥0∞) • Measure.dirac (0 : Module.Dual ℝ A0)) := by
  rintro ⟨h, -⟩
  have := h (fun _ => 1) contDiff_const
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  simp only [integral_smul_measure, integral_dirac, LinearMap.zero_apply, Complex.ofReal_zero,
    zero_mul, neg_zero, Complex.exp_zero, mul_one, ENNReal.toReal_ofNat] at this
  norm_num at this

/-- Characterisation (`𝔞 = ℝ`): the dual of Lebesgue `dH` is `(2π)⁻¹` times Lebesgue measure in
`μ`, `λ = iμ` (Fourier inversion; the kernel `e^{-2πiμ(H)}` would need Lebesgue measure). -/
theorem isFourierDual_volume_real : (volume : Measure ℝ).IsFourierDual dualLebesgue := by
  refine ⟨fun h hs hc => ?_, ⟨fun g => ?_⟩⟩
  · set S := hc.toSchwartzMap hs
    have hint : Integrable (𝓕 h) := (𝓕 S).integrable
    have hinv : 𝓕⁻ (𝓕 h) 0 = h 0 :=
      S.integrable.fourierInv_fourier_eq hint S.continuous.continuousAt
    rw [dualLebesgue, integral_smul_measure,
      dualEvalMeas.symm.measurableEmbedding.integral_map]
    have hφ : ∀ t, dualEvalMeas.symm t = dualEval.symm t := fun _ => rfl
    simp only [hφ, integral_exp_dualEval_symm]
    rw [Measure.integral_comp_div (fun s => 𝓕 h s)]
    have h0 : ∫ y, 𝓕 h y = 𝓕⁻ (𝓕 h) 0 := by
      simp only [Real.fourierInv_eq, inner_zero_right, AddChar.map_zero_eq_one, one_smul]
    rw [h0, hinv, abs_of_pos Real.two_pi_pos, ENNReal.toReal_ofReal (by positivity), smul_smul,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  · have hφ : ∀ t, dualEvalMeas.symm t = dualEval.symm t := fun _ => rfl
    have hg : (fun x => g + x) = dualEvalMeas.symm ∘ (fun t => dualEval g + t) ∘ dualEvalMeas :=
      funext fun x => by
        simp only [Function.comp_apply, hφ, map_add, LinearEquiv.symm_apply_apply]
        exact congrArg (g + ·) (dualEval.symm_apply_apply x).symm
    have hgm : Measurable fun x => g + x := by
      rw [hg]
      exact dualEvalMeas.symm.measurable.comp
        ((measurable_const_add _).comp dualEvalMeas.measurable)
    rw [dualLebesgue, Measure.map_smul, Measure.map_map hgm dualEvalMeas.symm.measurable]
    congr 1
    have hc : (fun x => g + x) ∘ dualEvalMeas.symm =
        dualEvalMeas.symm ∘ fun t => dualEval g + t := by
      rw [hg]
      funext t
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    rw [hc, ← Measure.map_map dualEvalMeas.symm.measurable (measurable_const_add _),
      map_add_left_eq_self]

/-- Agreement: `rightCosetTranslate` is `Quotient.map'` of `x ↦ xy`: `Hx ↦ Hxy`. -/
theorem rightCosetTranslate_mk {G : Type*} [Group G] (H : Subgroup G) (x y : G) :
    H.rightCosetTranslate y (Quotient.mk'' x) = Quotient.mk'' (x * y) := rfl

/-- Right translation preserves the counting measure on `⊥\ℤ/2`. -/
theorem translate_measurePreserving (y : G2) : MeasurePreserving
    ((⊥ : Subgroup G2).rightCosetTranslate y) (Measure.count : Measure Q2) Measure.count := by
  have hm : Measurable ((⊥ : Subgroup G2).rightCosetTranslate y) := Measurable.of_discrete
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.count_apply (hm hs), Measure.count_apply hs]
  refine congrArg _ (Set.encard_preimage_of_bijective ⟨fun a b hab => ?_, fun q => ?_⟩ s)
  · have := congrArg ((⊥ : Subgroup G2).rightCosetTranslate y⁻¹) hab
    induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    simpa [rightCosetTranslate_mk, mul_assoc] using this
  · induction q using Quotient.inductionOn' with
    | h x => exact ⟨Quotient.mk'' (x * y⁻¹), by simp [rightCosetTranslate_mk]⟩

/-- `R(y) ≠ 1` on `L²(⊥\ℤ/2)` for `y` the generator: `R(y)δ_{⊥·1} = δ_{⊥·y}`. -/
theorem quotientRegularRep_ne_one : TraceFormula.quotientRegularRep (⊥ : Subgroup G2)
    Measure.count translate_measurePreserving (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  set g : G2 := Multiplicative.ofAdd 1
  set Φ := memLp_delta1Q.toLp delta1Q
  have h1 : TraceFormula.quotientRegularRep (⊥ : Subgroup G2) Measure.count
      translate_measurePreserving g Φ = Φ := by rw [h]; rfl
  have e1 : ∀ᵐ q ∂(Measure.count : Measure Q2), (TraceFormula.quotientRegularRep
      (⊥ : Subgroup G2) Measure.count translate_measurePreserving g Φ) q =
      Φ ((⊥ : Subgroup G2).rightCosetTranslate g q) :=
    Lp.coeFn_compMeasurePreserving Φ _
  rw [h1] at e1
  have e2 : ∀ q, Φ q = delta1Q q := Measure.ae_count_iff.1 memLp_delta1Q.coeFn_toLp
  have key := Measure.ae_count_iff.1 e1 (Quotient.mk'' g)
  have hg : g * g = 1 := by decide
  have hne : (Quotient.mk'' g : Q2) ≠ Quotient.mk'' 1 := by
    intro h'
    have := QuotientGroup.rightRel_apply.1 (Quotient.eq''.1 h')
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)
  rw [e2, e2, rightCosetTranslate_mk, hg] at key
  simp [delta1Q, hne] at key

/-- `G = ℝ` (multiplicatively), `H_P = id`, `ρ_P = id`, `λ = 0`:
`I_P(0, 1)1 = e^{ρ_P(1)} = e`. -/
theorem normalizedInducedRep_const : TraceFormula.normalizedInducedRep (G := Multiplicative ℝ)
    Multiplicative.toAdd LinearMap.id 0 (Multiplicative.ofAdd 1) (fun _ => 1) 1 =
    Complex.exp 1 := by
  simp [TraceFormula.normalizedInducedRep]

/-- Characterisation (unitarity, pointwise): for `λ ∈ i𝔞_P^*` the modulus of `I_P(λ,y)φ` does not
depend on `λ`. -/
theorem norm_normalizedInducedRep_imag {G 𝔞 : Type*} [Group G] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (HP : G → 𝔞) (ρP : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) (hν : ∀ H, (ν H).re = 0) (y : G)
    (φ : G → ℂ) (x : G) : ‖TraceFormula.normalizedInducedRep HP ρP ν y φ x‖ =
    ‖TraceFormula.normalizedInducedRep HP ρP 0 y φ x‖ := by
  simp [TraceFormula.normalizedInducedRep, Complex.norm_exp, hν]

/-- `ℂ` is an irreducible subspace of `ℂˣ` acting on `ℂ`. -/
theorem isIrreducibleClosedSubspace_top_units :
    Representation.IsIrreducibleClosedSubspace (Representation.ofDistribMulAction ℂ ℂˣ ℂ) ⊤ :=
  ⟨by rw [Submodule.top_coe]; exact isClosed_univ, top_ne_bot, fun _ _ _ => trivial,
    fun W' _ _ _ => (Ideal.eq_bot_or_top W').imp id id⟩

/-- `1 ∈ H^0` for `ℂˣ` on `ℂ`, `K = ℂˣ`: `K`-finite but not `K`-fixed. -/
theorem one_mem_kFiniteIrreducibleVectors_units : (1 : ℂ) ∈
    Representation.kFiniteIrreducibleVectors (Representation.ofDistribMulAction ℂ ℂˣ ℂ) ⊤ :=
  ⟨inferInstance, {⊤}, Set.finite_singleton _,
    fun W hW => (Set.mem_singleton_iff.1 hW) ▸ isIrreducibleClosedSubspace_top_units, by simp⟩

/-- Non-instance: for `n ↦ [[1, n], [0, 1]]` on `ℂ²`, `e₂` is `K`-finite but in no finite sum of
irreducible subspaces (the only one is `ℂ e₁`). -/
theorem e2_not_mem_kFiniteIrreducibleVectors :
    ((0 : ℂ), (1 : ℂ)) ∉ Representation.kFiniteIrreducibleVectors jordanRep ⊤ := by
  rintro ⟨-, Ws, -, hirr, hmem⟩
  set L : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} with hL
  have hLinv : ∀ g, L ≤ L.comap (jordanRep g) := by
    intro g v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact Submodule.mem_span_singleton.2 ⟨a, by ext <;> simp [jordanRep]⟩
  have hLne : L ≠ ⊥ := by simp [hL]
  have hW : ∀ W ∈ Ws, W ≤ L := by
    intro W hW
    obtain ⟨-, hne, hinv, hmin⟩ := hirr W hW
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have he1 : ((1 : ℂ), (0 : ℂ)) ∈ W := by
      by_cases h2 : w.2 = 0
      · have h1 : w.1 ≠ 0 := fun h1 => hw0 (Prod.ext h1 h2)
        convert W.smul_mem (w.1)⁻¹ hw using 1
        ext <;> simp [h1, h2]
      · convert W.smul_mem (w.2)⁻¹ (W.sub_mem (hinv (Multiplicative.ofAdd 1) hw) hw) using 1
        ext <;> simp [jordanRep, h2]
    rcases hmin L (Submodule.closed_of_finiteDimensional L) hLinv
      ((Submodule.span_singleton_le_iff_mem _ _).2 he1) with h | h
    · exact absurd h hLne
    · exact h ▸ le_rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (sSup_le hW hmem)
  simpa using congrArg Prod.snd ha

/-- `N = M_P(ℚ) = 1` in `S₃`, `f = δ_a`: `K(x,y) = f(x⁻¹y) = 1` for `a = x⁻¹y`,
`x = (0 1 2)`, `y = (0 1)`. -/
theorem parabolicKernel_bot : TraceFormula.parabolicKernel (⊥ : Subgroup P3) ⊥ (Measure.dirac 1)
    (fun g => if g = (finRotate 3)⁻¹ * Equiv.swap 0 1 then 1 else 0) (finRotate 3)
    (Equiv.swap 0 1) = 1 := by
  unfold TraceFormula.parabolicKernel
  rw [integral_dirac, tsum_eq_single 1 fun b hb => (hb (Subsingleton.elim b 1)).elim]
  simp

/-- Characterisation: `K(γx, y) = K(x, y)` for `γ ∈ Γ` (left `M_P(ℚ)`-invariance in `x`). -/
theorem parabolicKernel_mul_left {G : Type*} [Group G] [MeasurableSpace G] (N Γ : Subgroup G)
    (dn : Measure N) (f : G → ℂ) (γ : Γ) (x y : G) :
    TraceFormula.parabolicKernel N Γ dn f (γ * x) y =
      TraceFormula.parabolicKernel N Γ dn f x y := by
  unfold TraceFormula.parabolicKernel
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← (Equiv.mulLeft γ).tsum_eq]
  refine tsum_congr fun δ => congrArg f ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- `G = ℝ` (multiplicatively), `H_G = id`, `λ = id`, trivial `ρ`:
`‖R_{disc,λ}(1) 1‖ = e`. -/
theorem norm_twist_real :
    ‖Representation.expCharTwist (Representation.trivial ℂ (Multiplicative ℝ) ℂ) (MonoidHom.id _)
      Complex.ofRealCLM.toLinearMap (Multiplicative.ofAdd 1) 1‖ = Real.exp 1 := by
  simp [Representation.expCharTwist, Complex.norm_exp]

/-- Test (unitarity): for `λ = i · id ∈ i𝔞_G^*` the twist of a unitary `ρ` is unitary. -/
theorem norm_twist_imag (x : Multiplicative ℝ) (v : ℂ) :
    ‖Representation.expCharTwist (Representation.trivial ℂ (Multiplicative ℝ) ℂ) (MonoidHom.id _)
      (Complex.I • Complex.ofRealCLM.toLinearMap) x v‖ = ‖v‖ := by
  simp [Representation.expCharTwist, Complex.norm_exp]

/-- One class, `i𝔞_P^* = pt`, `I_P = R_{disc,λ}` as above: `[R̂(1)1](λ) = e`. -/
theorem familyInducedRep_twist : TraceFormula.familyInducedRep (G := Multiplicative ℝ)
    (Λ := fun _ : Unit => Unit) (V := fun _ => ℂ)
    (fun _ _ => Representation.expCharTwist (Representation.trivial ℂ _ ℂ) (MonoidHom.id _)
      Complex.ofRealCLM.toLinearMap) (Multiplicative.ofAdd 1) (fun _ _ => 1) () () =
    Complex.exp 1 := by
  simp [TraceFormula.familyInducedRep, Representation.expCharTwist]

/-- `Λ = Bool`, `I(true) = R_{disc,id}`, `I(false) = 1`: `R̂(e¹)` acts by `e` at
`λ = true` and by `1` at `λ = false`, each coordinate through its own `I_P(λ)`. -/
theorem familyInducedRep_bool :
    TraceFormula.familyInducedRep (Λ := fun _ => Bool) (V := fun _ => ℂ) boolFamily
      (Multiplicative.ofAdd 1) (fun _ _ => 1) () true = Complex.exp 1 ∧
    TraceFormula.familyInducedRep (Λ := fun _ => Bool) (V := fun _ => ℂ) boolFamily
      (Multiplicative.ofAdd 1) (fun _ _ => 1) () false = 1 := by
  simp [TraceFormula.familyInducedRep, boolFamily, Representation.expCharTwist]

/-- Agreement: `R_{G,disc,λ}` is the library's `Representation.twist` of `ρ` by the character
`x ↦ e^{ν(H_G(x))}`. -/
theorem expCharTwist_eq_twist {G V 𝔞 : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup 𝔞] [Module ℝ 𝔞] (ρ : Representation ℂ G V) (HG : G →* Multiplicative 𝔞)
    (ν : 𝔞 →ₗ[ℝ] ℂ) :
    Representation.expCharTwist ρ HG ν = Representation.twist ρ (expChar HG ν) := by
  ext x v
  simp [Representation.expCharTwist, Representation.twist, expChar]

end TraceFormulaKernelSanity
