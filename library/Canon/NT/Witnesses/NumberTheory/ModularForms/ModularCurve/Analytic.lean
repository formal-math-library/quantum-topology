import Canon.NumberTheory.ModularForms.ModularCurve.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.NumberTheory.Modular

open Complex Filter Topology ModularGroup
open scoped MatrixGroups UpperHalfPlane Manifold ContDiff Real

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Analytic

open _root_.ModularCurve

/-- A complex structure on a quotient `M` of `ℍ` from a single chart `e : M → ℂ`: an open
embedding with `e ∘ p` smooth, such that near every `w ∈ e(M)` there is a holomorphic
`s : ℂ → ℍ` with `e (p (s w')) = w'`. -/
def ofIsOpenEmbedding {M : Type*} [TopologicalSpace M] [Nonempty M] (p : ℍ → M) (e : M → ℂ)
    (he : Topology.IsOpenEmbedding e) (hep : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (e ∘ p))
    (hs : ∀ m : M, ∃ s : ℂ → ℍ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (e m) ∧
      ∀ᶠ w in 𝓝 (e m), e (p (s w)) = w) :
    QuotientComplexStructure M p :=
  letI : ChartedSpace ℂ M := he.singletonChartedSpace
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p :=
    (ContMDiff.of_comp_isOpenEmbedding he hep).mdifferentiable one_ne_zero
  have heM : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e :=
    (contMDiff_isOpenEmbedding (n := 1) (I := 𝓘(ℂ)) he).mdifferentiable one_ne_zero
  { toChartedSpace := he.singletonChartedSpace
    isManifold := he.isManifold_singleton
    mdifferentiableOn_iff := fun U hU f => by
      refine ⟨fun hf => ⟨hf.continuousOn, hf.comp hp.mdifferentiableOn fun _ h => h⟩,
        fun ⟨_, hf⟩ m hm => ?_⟩
      obtain ⟨s, hsd, hse⟩ := hs m
      have hpm : p (s (e m)) = m := he.injective hse.self_of_nhds
      have hev : (f ∘ p) ∘ s ∘ e =ᶠ[𝓝 m] f := by
        filter_upwards [he.continuous.continuousAt.preimage_mem_nhds hse] with m' hm'
        simp only [Function.comp_apply]
        rw [he.injective hm']
      have hopen : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
      have hfp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ p) (s (e m)) :=
        hf.mdifferentiableAt (hopen.mem_nhds (by simpa [Set.mem_preimage, hpm] using hm))
      exact ((hfp.comp m (hsd.comp m (heM m))).congr_of_eventuallyEq hev.symm)
        |>.mdifferentiableWithinAt }

/-- The subgroup `Γ_T = ⟨T⟩` of translations `z ↦ z + n`. -/
abbrev gammaT : Subgroup SL(2, ℤ) := Subgroup.zpowers T

/-- `q(z) = e^{2πiz}`. -/
def qMap (z : ℂ) : ℂ := exp (2 * π * I * z)

lemma qMap_T_zpow_smul (n : ℤ) (z : ℍ) : qMap ((T ^ n • z : ℍ) : ℂ) = qMap z := by
  rw [qMap, qMap, coe_T_zpow_smul_eq, exp_eq_exp_iff_exists_int]
  exact ⟨n, by ring⟩

/-- The coordinate `q : Γ_T \ ℍ → ℂ`, `[z] ↦ e^{2πiz}`. -/
def qCoord : YOf gammaT → ℂ :=
  Quotient.lift (fun z : ℍ => qMap z) <| by
    rintro _ z ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact qMap_T_zpow_smul n z

lemma qCoord_mk (z : ℍ) : qCoord (Quotient.mk _ z) = qMap z := rfl

lemma continuous_qMap : Continuous qMap := by unfold qMap; fun_prop

lemma isOpenEmbedding_qCoord : Topology.IsOpenEmbedding qCoord := by
  refine .of_continuous_injective_isOpenMap
    ((continuous_qMap.comp UpperHalfPlane.continuous_coe).quotient_lift _) ?_ ?_
  · rintro ⟨z⟩ ⟨w⟩ h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (h : qMap z = qMap w)
    refine Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨T ^ n, Subgroup.zpow_mem_zpowers T n⟩, ?_⟩))
    show T ^ n • w = z
    apply UpperHalfPlane.ext
    rw [coe_T_zpow_smul_eq]
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    apply mul_left_cancel₀ h2
    linear_combination -hn
  · intro V hV
    have hq : IsOpenMap (fun z : ℍ => qMap z) := by
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      exact isOpenMap_exp.comp ((Homeomorph.mulLeft₀ _ h2).isOpenMap.comp
        UpperHalfPlane.isOpenEmbedding_coe.isOpenMap)
    have : qCoord '' V = (fun z : ℍ => qMap z) '' (Quotient.mk _ ⁻¹' V) := by
      ext w
      constructor
      · rintro ⟨⟨z⟩, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨Quotient.mk _ z, hz, rfl⟩
    rw [this]
    exact hq _ (hV.preimage continuous_quotient_mk')

/-- The local inverse `w ↦ z₀ + log(w / q(z₀)) / 2πi` of `q` near `q(z₀)`. -/
def logBranch (z₀ : ℂ) (w : ℂ) : ℂ := z₀ + log (w / qMap z₀) / (2 * π * I)

lemma qMap_ne_zero (z : ℂ) : qMap z ≠ 0 := exp_ne_zero _

lemma logBranch_self (z₀ : ℂ) : logBranch z₀ (qMap z₀) = z₀ := by
  simp [logBranch, div_self (qMap_ne_zero z₀)]

lemma differentiableAt_logBranch (z₀ : ℂ) :
    DifferentiableAt ℂ (logBranch z₀) (qMap z₀) := by
  unfold logBranch
  have h1 : qMap z₀ / qMap z₀ ∈ slitPlane := by
    rw [div_self (qMap_ne_zero z₀)]; exact one_mem_slitPlane
  have hd : DifferentiableAt ℂ (fun w : ℂ => w / qMap z₀) (qMap z₀) :=
    differentiableAt_id.div_const _
  exact (differentiableAt_const _).add ((hd.clog h1).div_const _)

lemma qMap_logBranch (z₀ w : ℂ) (hw : w ≠ 0) : qMap (logBranch z₀ w) = w := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [qMap, logBranch, mul_add, mul_div_cancel₀ _ h2, exp_add, exp_log
    (div_ne_zero hw (qMap_ne_zero z₀))]
  rw [← qMap]
  field_simp [qMap_ne_zero z₀]

instance : Nonempty (YOf gammaT) := ⟨Quotient.mk _ UpperHalfPlane.I⟩

/-- The complex structure on the cusp neighbourhood `Γ_T \ ℍ`, `Γ_T = ⟨T⟩`, with the single
chart `q = e^{2πiz}` onto the punctured unit disc (Milne, *Modular Functions and Modular Forms*,
p. 37: the chart at the cusp `∞` of width `h = 1`). This is `YOf.ComplexStructure gammaT`,
stated with the structure `QuotientComplexStructure` at its head. -/
def gammaTComplexStructure :
    QuotientComplexStructure (YOf gammaT) (Quotient.mk _ : ℍ → YOf gammaT) :=
  ofIsOpenEmbedding _ qCoord isOpenEmbedding_qCoord
    (by
      have : qCoord ∘ Quotient.mk _ = qMap ∘ ((↑) : ℍ → ℂ) := rfl
      rw [this]
      refine ContDiff.comp_contMDiff ?_ UpperHalfPlane.contMDiff_coe
      unfold qMap; fun_prop)
    (by
      rintro ⟨z₀⟩
      refine ⟨UpperHalfPlane.ofComplex ∘ logBranch z₀, ?_, ?_⟩
      · have hz : 0 < (logBranch z₀ (qMap z₀)).im := by
          rw [logBranch_self]; exact z₀.im_pos
        exact (UpperHalfPlane.mdifferentiableAt_ofComplex hz).comp _
          (differentiableAt_logBranch z₀).mdifferentiableAt
      · have hcont : ContinuousAt (fun w => (logBranch z₀ w).im) (qMap z₀) :=
          continuous_im.continuousAt.comp (differentiableAt_logBranch z₀).continuousAt
        have hpos : ∀ᶠ w in 𝓝 (qMap z₀), 0 < (logBranch z₀ w).im := by
          refine hcont.eventually (lt_mem_nhds ?_)
          show 0 < (logBranch z₀ (qMap z₀)).im
          rw [logBranch_self]; exact z₀.im_pos
        have hne : ∀ᶠ w in 𝓝 (qMap z₀), w ≠ 0 :=
          isOpen_compl_singleton.mem_nhds (qMap_ne_zero z₀)
        filter_upwards [hpos, hne] with w hw hw0
        show qMap (UpperHalfPlane.ofComplex (logBranch z₀ w) : ℂ) = w
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
        exact qMap_logBranch z₀ w hw0)

end NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Analytic
