/-
A section of the fourth power of the tangent lines squeezed in discs.
-/
import Canon.Lemmas.FloerAnalysis.BP.GraphVelocity
import Canon.Lemmas.FloerAnalysis.IND.SectionUnit
import Canon.Lemmas.Sutured.NotTaut.StripSqueeze

/-!
# Squeezed sections

In a disc a section of the fourth power of the tangent lines is a function times the fourth power
of the image of the upward direction.  Reparametrising this function by the squeeze of the disc
gives a section with finitely many zeros, none of them in the core, which agrees with the old one
off the discs and along every vertical takes the values of the old function there.

## Main definitions

* `Sutured.discFrame`: the fourth power of the image of the upward direction.
* `Sutured.discCoefficient`: the function.

## Main results

* `Sutured.continuousOn_discSlope`: directions against the upward one.
* `Sutured.exists_squeezed_section`: the squeezed section.
-/

noncomputable section

namespace Sutured

open Set Filter Topology Function HeegaardFloer FloerAnalysis
open FloerAnalysis.BP (IsDisc discDeriv)
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The fourth power of the image of the upward direction in a disc. -/
def discFrame (Φ : ℂ → S) (z : ℂ) : ℂ :=
  discDeriv Φ z Complex.I ^ 4

/-- A section in terms of the frame of a disc. -/
def discCoefficient (σ : S → ℂ) (Φ : ℂ → S) (z : ℂ) : ℂ :=
  σ (Φ z) / discFrame Φ z

variable {Φ : ℂ → S} {O : Set ℂ}

omit [RiemannSurface S] in
/-- The frame has no zero. -/
theorem discFrame_ne_zero (hΦ : IsDisc Φ O) {z : ℂ} (hz : z ∈ O) : discFrame Φ z ≠ 0 := by
  refine pow_ne_zero 4 fun h => Complex.I_ne_zero ?_
  have hd : (discDeriv Φ z).det ≠ 0 := (hΦ.det_pos z hz).ne'
  exact (FloerAnalysis.BP.bijective_of_det_ne_zero hd).1 (h.trans (map_zero _).symm)

/-- The derivative of a disc in a chart. -/
theorem deriv_mul_discDeriv (hΦ : IsDisc Φ O) {z : ℂ} (hz : z ∈ O)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hzφ : Φ z ∈ φ.source) (v : ℂ) :
    deriv (φ ∘ (chartAt ℂ (Φ z)).symm) (chartAt ℂ (Φ z) (Φ z)) * discDeriv Φ z v =
      fderiv ℝ (φ ∘ Φ) z v := by
  set c := chartAt ℂ (Φ z)
  have h1 : HasFDerivAt (c ∘ Φ) (discDeriv Φ z) z := by
    have hd := hΦ.mdifferentiableAt hz
    have h2 : DifferentiableAt ℝ (c ∘ Φ) z := by
      have := ((mdifferentiableAt_iff _ _).1 hd).2
      simpa [writtenInExtChartAt, differentiableWithinAt_univ, chartAt_self_eq, c,
        Function.comp_def] using this
    have e : discDeriv Φ z = fderiv ℝ (c ∘ Φ) z := by
      rw [discDeriv, hd.mfderiv]
      simp [writtenInExtChartAt, fderivWithin_univ, chartAt_self_eq, c, Function.comp_def]
    exact e ▸ h2.hasFDerivAt
  have h3 := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas (Φ z)) hφ
    (mem_chart_source ℂ (Φ z)) hzφ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h4 := (h3.comp z h1).congr_of_eventuallyEq (f₁ := φ ∘ Φ) ?_
  · rw [h4.fderiv, mul_comm]
    simp [c]
  · filter_upwards [(hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen.mem_nhds hz))
      (c.open_source.mem_nhds (mem_chart_source ℂ (Φ z)))] with w hw
    exact congrArg φ (c.left_inv hw).symm

/-- The frame in a chart. -/
theorem deriv_pow_mul_discFrame (hΦ : IsDisc Φ O) {z : ℂ} (hz : z ∈ O)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hzφ : Φ z ∈ φ.source) :
    deriv (φ ∘ (chartAt ℂ (Φ z)).symm) (chartAt ℂ (Φ z) (Φ z)) ^ 4 * discFrame Φ z =
      fderiv ℝ (φ ∘ Φ) z Complex.I ^ 4 := by
  rw [discFrame, ← mul_pow, deriv_mul_discDeriv hΦ hz hφ hzφ]

/-- In a chart the derivative of a disc is continuous. -/
theorem continuousAt_fderiv_disc (hΦ : IsDisc Φ O) {z : ℂ} (hz : z ∈ O)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hzφ : Φ z ∈ φ.source) :
    ContinuousAt (fderiv ℝ (φ ∘ Φ)) z := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set c := chartAt ℂ (Φ z)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M := S) (Φ z)
  set V := O ∩ Φ ⁻¹' (c.source ∩ φ.source)
  have hV : IsOpen V := hΦ.contMDiffOn.continuousOn.isOpen_inter_preimage hΦ.isOpen
    (c.open_source.inter φ.open_source)
  have h1 : ContDiffOn ℝ ∞ (c ∘ Φ) V := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp (hΦ.contMDiffOn.mono inter_subset_left)
      fun w hw => hw.2.1)
  have hd : ContDiffOn ℝ ∞ (φ ∘ Φ) V := by
    refine ((((ChartChange.contDiffOn hc hφ).restrict_scalars ℝ).of_le le_top).comp h1
      fun w hw => ChartChange.apply_mem_source hw.2.1 hw.2.2).congr fun w hw => ?_
    exact congrArg φ (c.left_inv hw.2.1).symm
  exact (hd.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt
    (hV.mem_nhds ⟨hz, mem_chart_source ℂ (Φ z), hzφ⟩)

/-- The slope of the image of a direction against that of the upward one is continuous. -/
theorem continuousOn_discSlope (hΦ : IsDisc Φ O) {u : ℂ → ℂ} (hu : ContinuousOn u O) :
    ContinuousOn (fun z => discDeriv Φ z (u z) / discDeriv Φ z Complex.I) O := fun z hz => by
  set φ := chartAt ℂ (Φ z)
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M := S) (Φ z)
  have hzφ : Φ z ∈ φ.source := mem_chart_source ℂ (Φ z)
  have hD := continuousAt_fderiv_disc hΦ hz hφ hzφ
  have hne : fderiv ℝ (φ ∘ Φ) z Complex.I ≠ 0 := by
    rw [← deriv_mul_discDeriv hΦ hz hφ hzφ]
    exact mul_ne_zero (ChartChange.deriv_ne_zero hφ hφ hzφ hzφ)
      fun h => discFrame_ne_zero hΦ hz (by simp [discFrame, h])
  refine ContinuousAt.continuousWithinAt ((((hD.clm_apply (hu.continuousAt
    (hΦ.isOpen.mem_nhds hz))).div (hD.clm_apply continuousAt_const) hne)).congr ?_)
  filter_upwards [hΦ.isOpen.mem_nhds hz, hΦ.contMDiffOn.continuousOn.continuousAt
    (hΦ.isOpen.mem_nhds hz) (φ.open_source.mem_nhds hzφ)] with w hw hwφ
  simp only [Pi.div_apply]
  rw [← deriv_mul_discDeriv hΦ hw hφ hwφ, ← deriv_mul_discDeriv hΦ hw hφ hwφ,
    mul_div_mul_left _ _ (ChartChange.deriv_ne_zero
      (IsManifold.chart_mem_maximalAtlas _) hφ (mem_chart_source ℂ _) hwφ)]

variable {σ : S → ℂ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)

include hσ in
/-- The coefficient is continuous. -/
theorem continuousOn_discCoefficient (hΦ : IsDisc Φ O) :
    ContinuousOn (discCoefficient σ Φ) O := fun z hz => by
  refine ContinuousAt.continuousWithinAt ?_
  set φ := chartAt ℂ (Φ z)
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M := S) (Φ z)
  have hzφ : Φ z ∈ φ.source := mem_chart_source ℂ (Φ z)
  have hne : fderiv ℝ (φ ∘ Φ) z Complex.I ^ 4 ≠ 0 := by
    rw [← deriv_pow_mul_discFrame hΦ hz hφ hzφ]
    exact mul_ne_zero (pow_ne_zero _ (ChartChange.deriv_ne_zero hφ hφ hzφ hzφ))
      (discFrame_ne_zero hΦ hz)
  have hΦc := hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen.mem_nhds hz)
  refine ((((hσ φ hφ).continuousAt (φ.open_source.mem_nhds hzφ)).comp hΦc).div
    (((continuousAt_fderiv_disc hΦ hz hφ hzφ).clm_apply continuousAt_const).pow 4) hne).congr ?_
  filter_upwards [hΦ.isOpen.mem_nhds hz, hΦc (φ.open_source.mem_nhds hzφ)] with w hw hwφ
  rw [Pi.div_apply, comp_apply, IND.quarticComponent, Pi.pow_apply,
    ← deriv_pow_mul_discFrame hΦ hw hφ hwφ,
    mul_div_mul_left _ _ (pow_ne_zero _ (ChartChange.deriv_ne_zero
      (IsManifold.chart_mem_maximalAtlas _) hφ (mem_chart_source ℂ _) hwφ))]
  rfl

include hσ in
open scoped Classical in
/-- **The squeezed section.** -/
theorem exists_squeezed_section {ι : Type*} [Finite ι] {Φ : ι → ℂ → S}
    (hΦ : ∀ C, IsDisc (Φ C) squeezeBox)
    (hdis : Pairwise fun C C' => Disjoint (Φ C '' squeezeBox) (Φ C' '' squeezeBox))
    {Z : Finset S} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z) :
    ∃ (τ : S → ℂ) (Y : Finset S),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (IND.quarticComponent τ φ) φ.source) ∧
      (∀ p, τ p = 0 ↔ p ∈ Y) ∧
      (∀ x, (∀ C, x ∉ Φ C '' squeezeBox) → τ x = σ x) ∧
      ∃ Θ : ι → ℂ → ℂ, ∀ C, Continuous (Θ C) ∧
        (∀ z ∈ squeezeBox, Θ C z ∈ squeezeBox ∧ (Θ C z).re = z.re ∧
          τ (Φ C z) = discCoefficient σ (Φ C) (Θ C z) * discFrame (Φ C) z) ∧
        ∀ z ∈ squeezeCore, discCoefficient σ (Φ C) (Θ C z) ≠ 0 := by
  set Zs : ι → Set ℂ := fun C => squeezeBox ∩ Φ C ⁻¹' Z
  have hZs : ∀ C, (Zs C).Finite := fun C =>
    Finite.of_finite_image (Z.finite_toSet.subset (image_subset_iff.2 fun z hz => hz.2))
      ((hΦ C).injOn.mono inter_subset_left)
  choose Θ hΘc hΘi hΘre hΘm hQ hΘd using fun C => exists_bandSqueeze (hZs C)
  choose Q hQc hQb hΘQ using hQ
  set inv : ι → S → ℂ := fun C => invFunOn (Φ C) squeezeBox
  have hinv : ∀ C, ∀ z ∈ squeezeBox, inv C (Φ C z) = z := fun C z hz =>
    (hΦ C).injOn.leftInvOn_invFunOn hz
  set τ : S → ℂ := fun x => if h : ∃ C, x ∈ Φ C '' squeezeBox then
    discCoefficient σ (Φ h.choose) (Θ h.choose (inv h.choose x)) *
      discFrame (Φ h.choose) (inv h.choose x) else σ x with hτ
  have hτd : ∀ C, ∀ z ∈ squeezeBox,
      τ (Φ C z) = discCoefficient σ (Φ C) (Θ C z) * discFrame (Φ C) z := by
    intro C z hz
    have h : ∃ C', Φ C z ∈ Φ C' '' squeezeBox := ⟨C, mem_image_of_mem _ hz⟩
    have he : h.choose = C := by_contra fun hne =>
      disjoint_left.1 (hdis hne) h.choose_spec (mem_image_of_mem _ hz)
    rw [hτ]
    simp only [dif_pos h]
    rw [he, hinv C z hz]
  have hτo : ∀ x, (∀ C, x ∉ Φ C '' squeezeBox) → τ x = σ x := fun x hx =>
    dif_neg fun ⟨C, h⟩ => hx C h
  have hτQ : ∀ x, (∀ C, x ∉ Φ C '' Q C) → τ x = σ x := fun x hx => by
    by_cases h : ∃ C, x ∈ Φ C '' squeezeBox
    · obtain ⟨C, z, hz, rfl⟩ := h
      rw [hτd C z hz, hΘQ C z fun hzQ => hx C (mem_image_of_mem _ hzQ), discCoefficient,
        div_mul_cancel₀ _ (discFrame_ne_zero (hΦ C) hz)]
    · exact hτo x fun C hC => h ⟨C, hC⟩
  have hsupp : IsClosed (⋃ C, Φ C '' Q C) := isClosed_iUnion_of_finite fun C =>
    ((hQc C).image_of_continuousOn ((hΦ C).contMDiffOn.continuousOn.mono (hQb C))).isClosed
  have hcont : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent τ φ) φ.source := by
    intro φ hφ x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hb : ∃ C, x ∈ Φ C '' squeezeBox
    · obtain ⟨C, z, hz, rfl⟩ := hb
      have hopen : IsOpen (Φ C '' squeezeBox) := (hΦ C).isOpen_image (hΦ C).isOpen subset_rfl
      have hic : ContinuousAt (inv C) (Φ C z) := by
        have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
        exact (Manifold.isLocalDiffeomorphAt_invFunOn (hΦ C).isOpen (hΦ C).injOn hz
          ((hΦ C).isLocalDiffeomorphAt hz)).contMDiffAt.continuousAt
      have hKc : ContinuousAt
          (fun w => discCoefficient σ (Φ C) (Θ C w) * fderiv ℝ (φ ∘ Φ C) w Complex.I ^ 4) z :=
        (((continuousOn_discCoefficient hσ (hΦ C)).comp (hΘc C).continuousOn
          (hΘm C)).continuousAt ((hΦ C).isOpen.mem_nhds hz)).mul
          (((continuousAt_fderiv_disc (hΦ C) hz hφ hx).clm_apply continuousAt_const).pow 4)
      refine (hKc.comp_of_eq hic (hinv C z hz)).congr ?_
      filter_upwards [hopen.mem_nhds (mem_image_of_mem _ hz), φ.open_source.mem_nhds hx]
        with y hy hyφ
      obtain ⟨w, hw, rfl⟩ := hy
      simp only [comp_apply, hinv C w hw, IND.quarticComponent, hτd C w hw]
      rw [← deriv_pow_mul_discFrame (hΦ C) hw hφ hyφ]
      ring
    · refine ((hσ φ hφ).continuousAt (φ.open_source.mem_nhds hx)).congr ?_
      filter_upwards [hsupp.isOpen_compl.mem_nhds fun h => hb
        (let ⟨C, hC⟩ := mem_iUnion.1 h; ⟨C, image_mono (hQb C) hC⟩)] with y hy
      simp only [IND.quarticComponent, hτQ y fun C hC => hy (mem_iUnion.2 ⟨C, hC⟩)]
  set W : Set S := {p ∈ (Z : Set S) | ∀ C, p ∉ Φ C '' squeezeBox} ∪
    ⋃ C, Φ C '' (squeezeBox ∩ Θ C ⁻¹' Zs C) with hW
  have hWf : W.Finite := (Z.finite_toSet.subset fun p hp => hp.1).union
    (finite_iUnion fun C => (((hZs C).preimage (hΘi C).injOn).subset
      inter_subset_right).image _)
  have hiff : ∀ p, τ p = 0 ↔ p ∈ hWf.toFinset := by
    intro p
    rw [Finite.mem_toFinset, hW, mem_union, mem_iUnion]
    by_cases hb : ∃ C, p ∈ Φ C '' squeezeBox
    · obtain ⟨C, z, hz, rfl⟩ := hb
      rw [hτd C z hz, mul_eq_zero, or_iff_left (discFrame_ne_zero (hΦ C) hz), discCoefficient,
        div_eq_zero_iff, or_iff_left (discFrame_ne_zero (hΦ C) (hΘm C hz)), hzero]
      constructor
      · exact fun h => Or.inr ⟨C, z, ⟨hz, hΘm C hz, h⟩, rfl⟩
      · rintro (⟨-, h⟩ | ⟨C', w, ⟨hw, hwZ⟩, he⟩)
        · exact absurd (mem_image_of_mem _ hz) (h C)
        · obtain rfl : C' = C := by_contra fun hne =>
            disjoint_left.1 (hdis hne) ⟨w, hw, he⟩ (mem_image_of_mem _ hz)
          rw [← (hΦ C').injOn hw hz he]
          exact hwZ.2
    · push Not at hb
      rw [hτo p hb, hzero]
      exact ⟨fun h => Or.inl ⟨h, hb⟩, fun h => h.elim (fun h => h.1)
        fun ⟨C, w, hw, he⟩ => absurd ⟨w, hw.1, he⟩ (hb C)⟩
  refine ⟨τ, hWf.toFinset, hcont, hiff, hτo, Θ, fun C => ⟨hΘc C,
    fun z hz => ⟨hΘm C hz, hΘre C z, hτd C z hz⟩, fun z hz h => ?_⟩⟩
  have hzb := hΘm C (squeezeCore_subset hz)
  rw [discCoefficient, div_eq_zero_iff, or_iff_left (discFrame_ne_zero (hΦ C) hzb), hzero] at h
  exact disjoint_left.1 (hΘd C) (mem_image_of_mem _ hz) ⟨hzb, h⟩

end Sutured

end
