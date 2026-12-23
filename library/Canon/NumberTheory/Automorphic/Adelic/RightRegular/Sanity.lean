import Canon.NumberTheory.Automorphic.Adelic.RightRegular
import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory NumberField Filter Topology
open scoped ContDiff Manifold InnerProductSpace NumberField.AdeleRing

noncomputable section

namespace AdelicRightRegularSanity

/-- `ℤ`, written multiplicatively. -/
abbrev Zm := Multiplicative ℤ

/-- The indicator of `ofAdd 1 ∈ ℤ`. -/
def deltaOne : Zm → ℂ := fun g => if g = Multiplicative.ofAdd 1 then 1 else 0

/-- The point `ℝ⁰ = Fin 0 → ℝ`, a manifold of dimension `0`. -/
abbrev R0 := Fin 0 → ℝ

/-- The coset space `ℤˣ\ℤˣ`, a point. -/
abbrev QU := Quotient (QuotientGroup.rightRel (⊤ : Subgroup ℤˣ))

/-- The sign character `ε ↦ ε` of `ℤˣ = {±1}` on `ℂ`. -/
def signRep : Representation ℂ ℤˣ ℂ where
  toFun g := ((g : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

instance : MeasurableSingletonClass ℤˣ :=
  ⟨fun x => ⟨{(x : ℤ)}, measurableSet_singleton _, Set.ext fun _ => Units.val_inj⟩⟩

/-- Right translation on the point `⊤\G` is the identity. -/
theorem top_rightCosetTranslate {G : Type*} [Group G] (y : G) :
    (⊤ : Subgroup G).rightCosetTranslate y = id :=
  funext fun q => Quotient.inductionOn' q fun _ =>
    Quotient.sound' (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))

/-- Every measure on the point `⊤\G` is right invariant. -/
theorem top_measurePreserving {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure (Quotient (QuotientGroup.rightRel (⊤ : Subgroup G)))) (y : G) :
    MeasurePreserving ((⊤ : Subgroup G).rightCosetTranslate y) μ μ := by
  rw [top_rightCosetTranslate]; exact MeasurePreserving.id μ

/-- The unit vector `1` of `L²(δ_pt)` on the point `ℤˣ\ℤˣ`. -/
def unitVec : Lp ℂ 2 (Measure.dirac (Quotient.mk'' 1 : QU)) :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) 1

theorem norm_unitVec : ‖unitVec‖ = 1 := by
  rw [unitVec, norm_indicatorConstLp (by norm_num) (by norm_num)]; simp

/-- `c ↦ c · 1`, an isometry `ℂ → L²(δ_pt)`. -/
def unitIso : ℂ →ₗᵢ[ℂ] Lp ℂ 2 (Measure.dirac (Quotient.mk'' 1 : QU)) where
  toLinearMap := LinearMap.toSpanSingleton ℂ _ unitVec
  norm_map' c := by simp [norm_smul, norm_unitVec]

/-- The Borel structure on `ℝ`, written multiplicatively. -/
instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- `Γ = ℤ ≤ ℝ`, written multiplicatively. -/
abbrev Zin : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd 1)

/-- The coset space `ℤ\ℝ`. -/
abbrev ZR := Quotient (QuotientGroup.rightRel Zin)

/-- `t ↦ ℤt`. -/
def circleProj (t : ℝ) : ZR := Quotient.mk _ (Multiplicative.ofAdd t)

/-- The quotient measure on `ℤ\ℝ`: Lebesgue measure on `[0,1)` pushed forward. -/
def muCircle : Measure ZR := (volume.restrict (Set.Ico (0 : ℝ) 1)).map circleProj

instance : IsFiniteMeasure muCircle := by unfold muCircle; infer_instance

theorem measurable_circleProj : Measurable circleProj :=
  measurable_quotient_mk''.comp measurable_id

/-- The cosets of `ℤ` in `ℝ`, multiplicatively and additively. -/
theorem rightRel_zin_iff (a b : Multiplicative ℝ) :
    QuotientGroup.rightRel Zin a b ↔ (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)))
      (Multiplicative.toAdd a) (Multiplicative.toAdd b) := by
  rw [QuotientGroup.rightRel_apply, QuotientAddGroup.leftRel_apply, Subgroup.mem_zpowers_iff,
    AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [← ofAdd_zsmul, ← Multiplicative.toAdd.injective.eq_iff]
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv]
  constructor <;> intro h <;> linarith

/-- `ℤ\ℝ ≃ AddCircle 1`, `ℤx ↦ x + ℤ`. -/
def circleEquiv : ZR ≃ᵐ AddCircle (1 : ℝ) where
  toEquiv := Quotient.congr Multiplicative.toAdd rightRel_zin_iff
  measurable_toFun := measurable_from_quotient.2 (measurable_quotient_mk''.comp measurable_id)
  measurable_invFun := measurable_from_quotient.2 (measurable_quotient_mk''.comp measurable_id)

theorem circleEquiv_rightCosetTranslate (y : Multiplicative ℝ) (q : ZR) :
    circleEquiv (Zin.rightCosetTranslate y q) =
      circleEquiv q + ((Multiplicative.toAdd y : ℝ) : AddCircle (1 : ℝ)) :=
  Quotient.inductionOn' q fun _ => rfl

theorem measurePreserving_circleEquiv :
    MeasurePreserving circleEquiv muCircle AddCircle.haarAddCircle := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add, ← restrict_Ico_eq_restrict_Ioc] at h
  have hv : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [hv] at h
  refine ⟨circleEquiv.measurable, ?_⟩
  rw [muCircle, Measure.map_map circleEquiv.measurable measurable_circleProj]
  exact h.map_eq

/-- `muCircle` is right invariant: `R` on `L²(ℤ\ℝ, muCircle)` is defined. -/
theorem muCircle_rightInvariant (y : Multiplicative ℝ) :
    MeasurePreserving (Zin.rightCosetTranslate y) muCircle muCircle := by
  have h : Zin.rightCosetTranslate y = circleEquiv.symm ∘
      (· + ((Multiplicative.toAdd y : ℝ) : AddCircle (1 : ℝ))) ∘ circleEquiv := by
    funext q
    rw [Function.comp_apply, Function.comp_apply, ← circleEquiv_rightCosetTranslate,
      MeasurableEquiv.symm_apply_apply]
  rw [h]
  exact measurePreserving_circleEquiv.symm.comp
    ((measurePreserving_add_right _ _).comp measurePreserving_circleEquiv)

/-- `Γx ↦ e^{2πinx}` on `ℤ\ℝ`. -/
def fourierChar (n : ℤ) : ZR → ℂ :=
  Quotient.lift (fun x => Complex.exp (2 * Real.pi * Complex.I * n * Multiplicative.toAdd x))
    fun a b hab => by
      have h := congrArg (fun q => fourier (T := 1) n (circleEquiv q))
        (Quotient.sound hab : (Quotient.mk _ a : ZR) = Quotient.mk _ b)
      rwa [show circleEquiv (Quotient.mk _ a) = ((Multiplicative.toAdd a : ℝ) : AddCircle (1 : ℝ))
          from rfl, show circleEquiv (Quotient.mk _ b) = ((Multiplicative.toAdd b : ℝ) :
          AddCircle (1 : ℝ)) from rfl, fourier_coe_apply, fourier_coe_apply, Complex.ofReal_one,
        div_one, div_one] at h

theorem fourierChar_eq (n : ℤ) (q : ZR) : fourierChar n q = fourier n (circleEquiv q) :=
  Quotient.inductionOn' q fun x => by
    rw [show circleEquiv (Quotient.mk'' x) = ((Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ))
      from rfl, fourier_coe_apply, Complex.ofReal_one, div_one]
    rfl

theorem memLp_fourierChar (n : ℤ) : MemLp (fourierChar n) 2 muCircle := by
  have hm : Measurable (fourierChar n) := by
    rw [funext (fourierChar_eq n)]
    exact (fourier n).continuous.measurable.comp circleEquiv.measurable
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
  simp [fourierChar_eq, Circle.norm_coe]

/-- `e_n ∈ L²(ℤ\ℝ)`, the class of `Γx ↦ e^{2πinx}`. -/
def fourierClass (n : ℤ) : Lp ℂ 2 muCircle := (memLp_fourierChar n).toLp _

theorem fourierChar_rightCosetTranslate (n : ℤ) (y : Multiplicative ℝ) (q : ZR) :
    fourierChar n (Zin.rightCosetTranslate y q) =
      Complex.exp (2 * Real.pi * Complex.I * n * Multiplicative.toAdd y) * fourierChar n q := by
  have hadd : ∀ a b : AddCircle (1 : ℝ), fourier n (a + b) = fourier n a * fourier n b :=
    fun a b => by simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rw [fourierChar_eq, fourierChar_eq, circleEquiv_rightCosetTranslate, add_comm, hadd,
    fourier_coe_apply, Complex.ofReal_one, div_one]

/-- `L²(AddCircle (1 : ℝ)) ≅ L²(ℤ\ℝ)`, composition with `circleEquiv`. -/
def circleLp : Lp ℂ 2 (@AddCircle.haarAddCircle 1 _) ≃ₗᵢ[ℂ] Lp ℂ 2 muCircle where
  __ := Lp.compMeasurePreservingₗᵢ ℂ circleEquiv measurePreserving_circleEquiv
  invFun := Lp.compMeasurePreservingₗᵢ ℂ circleEquiv.symm measurePreserving_circleEquiv.symm
  left_inv f := by
    change Lp.compMeasurePreserving circleEquiv.symm _
      (Lp.compMeasurePreserving circleEquiv _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have key : ∀ t (ht : MeasurePreserving t AddCircle.haarAddCircle AddCircle.haarAddCircle),
        t = id → Lp.compMeasurePreserving t ht f = f := by
      rintro t ht rfl; exact Lp.compMeasurePreserving_id_apply f
    exact key _ _ (funext circleEquiv.apply_symm_apply)
  right_inv φ := by
    change Lp.compMeasurePreserving circleEquiv _
      (Lp.compMeasurePreserving circleEquiv.symm _ φ) = φ
    rw [← Lp.compMeasurePreserving_comp_apply]
    have key : ∀ t (ht : MeasurePreserving t muCircle muCircle),
        t = id → Lp.compMeasurePreserving t ht φ = φ := by
      rintro t ht rfl; exact Lp.compMeasurePreserving_id_apply φ
    exact key _ _ (funext circleEquiv.symm_apply_apply)

/-- The Hilbert basis of `L²(ℤ\ℝ)` carried over from Mathlib's `fourierBasis`. -/
def circleBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 muCircle) :=
  HilbertBasis.ofRepr (circleLp.symm.trans fourierBasis.repr)

theorem circleBasis_apply (n : ℤ) : circleBasis n = fourierClass n := by
  have h1 : circleBasis n = circleLp (fourierBasis n) := rfl
  rw [h1, coe_fourierBasis]
  refine Lp.ext ?_
  have h2 := Lp.coeFn_compMeasurePreserving (fourierLp (T := 1) 2 n) measurePreserving_circleEquiv
  have h3 := measurePreserving_circleEquiv.quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourierLp (T := 1) 2 n)
  refine h2.trans (h3.trans ((memLp_fourierChar n).coeFn_toLp.trans ?_).symm)
  exact ae_of_all _ fun q => fourierChar_eq n q

/-- A locally constant compactly supported `h` on a topological group is right invariant under a
neighbourhood of `1`. -/
theorem smoothCompactSupport_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {h : G → ℂ} (hh : h ∈ smoothCompactSupport G) :
    ∃ U ∈ 𝓝 (1 : G), ∀ y, ∀ u ∈ U, h (y * u) = h y := by
  have hK : ∀ᶠ u in 𝓝 (1 : G), ∀ z ∈ tsupport h, h (z * u) = h z := by
    refine hh.2.isCompact.eventually_forall_of_forall_eventually fun z _ => ?_
    have h1 : ∀ᶠ v in 𝓝 z, h v = h z := hh.1.eventually_eq z
    have hc : Tendsto (fun p : G × G => p.2 * p.1) (𝓝 (1, z)) (𝓝 z) :=
      (continuous_snd.mul continuous_fst : Continuous fun p : G × G => p.2 * p.1).tendsto'
        _ _ (mul_one z)
    have hs : Tendsto (fun p : G × G => p.2) (𝓝 (1, z)) (𝓝 z) := continuous_snd.tendsto _
    filter_upwards [hc.eventually h1, hs.eventually h1] with p hp1 hp2
    rw [hp1, hp2]
  have hinv : Tendsto (fun u : G => u⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : G)
  refine ⟨_, hK.and (hinv.eventually hK), fun y u hu => ?_⟩
  by_cases hy : y ∈ tsupport h
  · exact hu.1 y hy
  by_cases hyu : y * u ∈ tsupport h
  · simpa using (hu.2 (y * u) hyu).symm
  · rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hyu]

/-- Agreement (`F ⊗_ℚ ℝ = ℝ` for `F = ℚ`): the archimedean component of `q ∈ ℚ ⊆ 𝔸_ℚ`,
read in `ℚ_∞ ≅ ℝ`, is `q`. -/
theorem adeleRing_rat_infinitePlace (q : ℚ) :
    InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
      ((algebraMap ℚ 𝔸[ℚ] q).1 Rat.infinitePlace) = q := by
  rw [AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, eq_ratCast]
  simp

/-- Characterisation: `(R(y)φ)(x) = φ(xy)` for almost every `x ∈ Γ\G`. -/
theorem quotientRegularRep_ae {G : Type*} [Group G] [MeasurableSpace G] (Γ : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel Γ)))
    (hμ : ∀ y, MeasurePreserving (Γ.rightCosetTranslate y) μ μ) (y : G) (φ : Lp ℂ 2 μ) :
    ⇑(TraceFormula.quotientRegularRep Γ μ hμ y φ) =ᵐ[μ] ⇑φ ∘ Γ.rightCosetTranslate y :=
  Lp.coeFn_compMeasurePreserving φ (hμ y)

/-- Degenerate: on `L²(G\G)` (a point) `R` is trivial. -/
theorem quotientRegularRep_top_apply {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure (Quotient (QuotientGroup.rightRel (⊤ : Subgroup G)))) (y : G) (u : Lp ℂ 2 μ) :
    TraceFormula.quotientRegularRep ⊤ μ (top_measurePreserving μ) y u = u := by
  have key : ∀ t (ht : MeasurePreserving t μ μ), t = id →
      Lp.compMeasurePreservingₗ ℂ t ht u = u := by
    rintro t ht rfl; exact Lp.compMeasurePreserving_id_apply u
  exact key _ _ (top_rightCosetTranslate y)

/-- Test (`H = ℝ`, `Γ = ℤ`), eigenvector half: the class `e_n` of `Γx ↦ e^{2πinx}` in
`L²(ℤ\ℝ)` is nonzero and `R(y)e_n = e^{2πiny} e_n` (not `e^{-2πiny}`, which `R(y⁻¹)` and left
translation give). -/
theorem quotientRegularRep_fourierClass (n : ℤ) (y : Multiplicative ℝ) :
    fourierClass n ≠ 0 ∧
      TraceFormula.quotientRegularRep Zin muCircle muCircle_rightInvariant y (fourierClass n) =
        Complex.exp (2 * Real.pi * Complex.I * n * Multiplicative.toAdd y) • fourierClass n := by
  refine ⟨fun h => by
    have h1 := circleBasis.orthonormal.1 n
    rw [circleBasis_apply, h, norm_zero] at h1
    exact zero_ne_one h1, ?_⟩
  refine Lp.ext ?_
  have h1 := quotientRegularRep_ae Zin muCircle muCircle_rightInvariant y (fourierClass n)
  have h2 := (muCircle_rightInvariant y).quasiMeasurePreserving.ae_eq_comp
    (memLp_fourierChar n).coeFn_toLp
  have h3 := Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * n * Multiplicative.toAdd y))
    (fourierClass n)
  refine h1.trans (h2.trans (h3.trans ?_).symm)
  filter_upwards [(memLp_fourierChar n).coeFn_toLp] with q hq
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, fourierClass, hq,
    fourierChar_rightCosetTranslate]

/-- Test (`H = ℝ`, `Γ = ℤ`), Hilbert-basis half: `R` on `L²(ℤ\ℝ)` is diagonalised by a Hilbert
basis `(e_n)_{n ∈ ℤ}`, `R(y)e_n = e^{2πiny} e_n` (Fourier series; Mathlib's `fourierBasis`). -/
theorem quotientRegularRep_fourier :
    ∃ b : HilbertBasis ℤ ℂ (Lp ℂ 2 muCircle), ∀ n y, b n = fourierClass n ∧
      TraceFormula.quotientRegularRep Zin muCircle muCircle_rightInvariant y (b n) =
        Complex.exp (2 * Real.pi * Complex.I * n * Multiplicative.toAdd y) • b n :=
  ⟨circleBasis, fun n y => ⟨circleBasis_apply n, by
    rw [circleBasis_apply]; exact (quotientRegularRep_fourierClass n y).2⟩⟩

/-- Test (`Γ = 1`: `K(x,y) = f(x⁻¹y)`): `K(1, ofAdd 1) = δ(ofAdd 1) = 1`; the transposed kernel
`f(y⁻¹γx)` gives `δ(ofAdd (-1)) = 0`. -/
theorem automorphicKernel_bot_deltaOne :
    TraceFormula.automorphicKernel (⊥ : Subgroup Zm) deltaOne 1 (Multiplicative.ofAdd 1) = 1 := by
  rw [TraceFormula.automorphicKernel,
    tsum_eq_single (1 : (⊥ : Subgroup Zm)) fun b hb => absurd (Subtype.ext
      (Subgroup.mem_bot.1 b.2)) hb]
  simp [deltaOne]

/-- `Γ = ℤ`: `K(1,1) = Σ_{γ∈ℤ} δ(γ) = 1`, a sum over all of `Γ` (not `|Γ| f(x⁻¹y)`). -/
theorem automorphicKernel_top_deltaOne :
    TraceFormula.automorphicKernel (⊤ : Subgroup Zm) deltaOne 1 1 = 1 := by
  rw [TraceFormula.automorphicKernel,
    tsum_eq_single ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩ fun b hb => ?_]
  · simp [deltaOne]
  · simp only [deltaOne, inv_one, one_mul, mul_one]
    exact if_neg fun h => hb (Subtype.ext h)

/-- Characterisation: against a point mass `δ_g`, `R(f) = f(g) R(g)` (not `R(g⁻¹)`). -/
theorem integratedQuotientRegularRep_dirac {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (Γ : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel Γ)))
    (hμ : ∀ y, MeasurePreserving (Γ.rightCosetTranslate y) μ μ) (f : G → ℂ) (g : G)
    (φ : Lp ℂ 2 μ) :
    TraceFormula.integratedQuotientRegularRep Γ μ hμ (Measure.dirac g) f φ =
      f g • TraceFormula.quotientRegularRep Γ μ hμ g φ :=
  integral_dirac _ g

/-- On `L²(ℤˣ\ℤˣ)`, with `dy = δ_{-1}` and `f(ε) = ε`, `R(f)φ = -φ`. -/
theorem integratedQuotientRegularRep_units (μ : Measure QU) (φ : Lp ℂ 2 μ) :
    TraceFormula.integratedQuotientRegularRep ⊤ μ (top_measurePreserving μ) (Measure.dirac (-1))
      (fun g : ℤˣ => ((g : ℤ) : ℂ)) φ = -φ := by
  rw [integratedQuotientRegularRep_dirac, quotientRegularRep_top_apply]
  simp

/-- A bump function on `ℝ` is in `C_c^∞(ℝ)`. -/
theorem bump_mem_contMDiffCompactSupport (b : ContDiffBump (0 : ℝ)) :
    (fun x => ((b x : ℝ) : ℂ)) ∈ contMDiffCompactSupport 𝓘(ℝ, ℝ) ℝ :=
  ⟨contMDiff_iff_contDiff.2 (Complex.ofRealCLM.contDiff.comp b.contDiff),
    b.hasCompactSupport.comp_left Complex.ofReal_zero⟩

/-- Non-instance: the constant `1` on `ℝ` is smooth but not compactly supported. -/
theorem one_not_mem_contMDiffCompactSupport :
    (fun _ => 1 : ℝ → ℂ) ∉ contMDiffCompactSupport 𝓘(ℝ, ℝ) ℝ := by
  rintro ⟨-, h⟩
  have hu := h.isCompact
  rw [tsupport, Function.support_const one_ne_zero, closure_univ] at hu
  exact noncompact_univ ℝ hu

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Gfin : Type*} [TopologicalSpace Gfin]

/-- Characterisation (`C_c^∞(G(𝔸)) ⊆ C_c(G(𝔸))`): every element is compactly supported. -/
theorem hasCompactSupport_of_mem_adelicTensor {F : M × Gfin → ℂ}
    (hF : F ∈ adelicTensorSmoothCompactSupport 𝓜 M Gfin) : HasCompactSupport F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, h, hh, rfl⟩ := hx
    refine HasCompactSupport.intro' (hf.2.isCompact.prod hh.2.isCompact)
      ((isClosed_tsupport _).prod (isClosed_tsupport _)) fun p hp => ?_
    rcases not_and_or.1 (Set.mem_prod.not.1 hp) with hp | hp
    · simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  | zero => exact HasCompactSupport.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul_left

/-- Characterisation: every element is locally constant in the finite-adelic variable. -/
theorem isLocallyConstant_of_mem_adelicTensor {F : M × Gfin → ℂ}
    (hF : F ∈ adelicTensorSmoothCompactSupport 𝓜 M Gfin) (x : M) :
    IsLocallyConstant fun y => F (x, y) := by
  induction hF using Submodule.span_induction with
  | mem F hx =>
    obtain ⟨f, -, h, hh, rfl⟩ := hx
    exact hh.1.comp (f x * ·)
  | zero => exact IsLocallyConstant.const 0
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul a _ _ hx => exact hx.comp (a • ·)

/-- Agreement with `Submodule.span`: on the point `ℝ⁰ × 1`, `C_c^∞` is spanned by
the constant `1`. -/
theorem adelicTensor_point : adelicTensorSmoothCompactSupport 𝓘(ℝ, R0) R0 Unit =
    Submodule.span ℂ {fun _ => 1} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨f, -, h, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨f 0 * h (), funext fun p => by rw [Subsingleton.elim p (0, ())]; simp⟩
  · rw [Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨fun _ => 1, ⟨contMDiff_const, HasCompactSupport.of_compactSpace _⟩,
      fun _ => 1, ⟨IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩,
      funext fun _ => mul_one 1⟩

/-- Non-instance: `1` on `ℝ × 1` is smooth and locally constant, not compactly supported. -/
theorem one_not_mem_adelicTensor :
    (fun _ => 1 : ℝ × Unit → ℂ) ∉ adelicTensorSmoothCompactSupport 𝓘(ℝ, ℝ) ℝ Unit := by
  intro h
  have hu := (hasCompactSupport_of_mem_adelicTensor h).isCompact
  rw [tsupport, Function.support_const one_ne_zero, closure_univ] at hu
  exact noncompact_univ ℝ (by simpa using hu.image continuous_fst)

/-- Non-instance: a bump function of the finite variable `y ∈ ℝ` on `ℝ⁰ × ℝ` (continuous,
compactly supported, not locally constant) is not in `C_c^∞`. -/
theorem bump_fin_not_mem_adelicTensor (b : ContDiffBump (0 : ℝ)) :
    (fun p : R0 × ℝ => ((b p.2 : ℝ) : ℂ)) ∉ adelicTensorSmoothCompactSupport 𝓘(ℝ, R0) R0 ℝ := by
  intro h
  have := (isLocallyConstant_of_mem_adelicTensor h 0).apply_eq_of_preconnectedSpace 0 b.rOut
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
    b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos b.rOut_pos])] at this
  norm_num at this

/-- Agreement with `adelicSmoothCompactSupport` (§16, `…TraceFormula.Setup`): for a topological
group `G(𝔸_fin)` the §2 tensor space lies in the §16 space. -/
theorem adelicTensor_le_adelicSmoothCompactSupport {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    adelicTensorSmoothCompactSupport 𝓜 M G ≤ adelicSmoothCompactSupport 𝓜 M G := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, h, hh, rfl⟩
  obtain ⟨U, hU, hUh⟩ := smoothCompactSupport_mul_right hh
  refine ⟨hasCompactSupport_of_mem_adelicTensor (Submodule.subset_span ⟨f, hf, h, hh, rfl⟩),
    fun y => (contMDiff_iff_contDiff.2 (contDiff_id.mul (contDiff_const (c := h y)))).comp hf.1,
    U, hU, fun x y u hu => ?_⟩
  simp only [hUh y u hu]

/-- Degenerate: a representation on the zero space is not automorphic (irreducible means
nonzero). -/
theorem not_isAutomorphic_of_subsingleton {G V : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Subsingleton V] (Γ : Subgroup G) (μ : Measure (Quotient (QuotientGroup.rightRel Γ)))
    (hμ : ∀ y, MeasurePreserving (Γ.rightCosetTranslate y) μ μ) (π : Representation ℂ G V) :
    ¬ π.IsAutomorphic Γ μ hμ :=
  fun h => h.2.2.1.2.1 Submodule.eq_bot_of_subsingleton

/-- Characterisation (discrete spectrum): an irreducible unitary `π` embedded isometrically and
`G`-equivariantly in `L²(Γ\G)` is automorphic. -/
theorem isAutomorphic_of_isometry {G V : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (Γ : Subgroup G) (μ : Measure (Quotient (QuotientGroup.rightRel Γ)))
    (hμ : ∀ y, MeasurePreserving (Γ.rightCosetTranslate y) μ μ) (π : Representation ℂ G V)
    (T : V →ₗᵢ[ℂ] Lp ℂ 2 μ) (hT : ∀ g v, T (π g v) = TraceFormula.quotientRegularRep Γ μ hμ g (T v))
    (hu : ∀ g v, ‖π g v‖ = ‖v‖) (hc : ∀ v, Continuous fun g => π g v)
    (hi : π.IsIrreducibleClosedSubspace ⊤) : π.IsAutomorphic Γ μ hμ :=
  ⟨hu, hc, hi, fun v _ _ ε hε => ⟨1, fun _ => T v, fun g _ => by
    rw [Fin.sum_univ_one, ← hT, LinearIsometry.inner_map_map, sub_self, norm_zero]; exact hε⟩⟩

/-- Test (holds): the trivial character of `ℤˣ` occurs in `L²(ℤˣ\ℤˣ)`. -/
theorem trivial_isAutomorphic :
    (Representation.trivial ℂ ℤˣ ℂ).IsAutomorphic ⊤ (Measure.dirac (Quotient.mk'' 1 : QU))
      (top_measurePreserving _) :=
  isAutomorphic_of_isometry ⊤ _ _ _ unitIso
    (fun g v => by rw [quotientRegularRep_top_apply]; rfl) (fun _ _ => rfl)
    (fun _ => continuous_const)
    ⟨by rw [Submodule.top_coe]; exact isClosed_univ, top_ne_bot, fun _ _ _ => trivial,
      fun W' _ _ _ => (Ideal.eq_bot_or_top W').imp id id⟩

/-- Test (fails): the sign character of `ℤˣ` is irreducible and unitary, but not weakly
contained in the trivial `R` on `L²(ℤˣ\ℤˣ)`: `⟨π(-1)1, 1⟩ = -1` while `Σ ⟨wᵢ, wᵢ⟩ ≥ 0`. -/
theorem signRep_not_isAutomorphic (μ : Measure QU) :
    ¬ signRep.IsAutomorphic ⊤ μ (top_measurePreserving μ) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨n, w, hw⟩ := h 1 {-1} isCompact_singleton 1 one_pos
  have key := hw (-1) rfl
  simp only [quotientRegularRep_top_apply] at key
  have hs : ⟪signRep (-1) 1, (1 : ℂ)⟫_ℂ = -1 := by simp [signRep, RCLike.inner_apply]
  have h0 : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ∀ s : ℝ, 0 ≤ s → ‖(-1 : ℂ) - (s : ℂ)‖ = 1 + s := fun s hs => by
    rw [show (-1 : ℂ) - (s : ℂ) = ((-1 - s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hc : ∑ i, ⟪w i, w i⟫_ℂ = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq_to_K (w i)
  rw [hs, hc, hn _ h0] at key
  linarith

end AdelicRightRegularSanity

