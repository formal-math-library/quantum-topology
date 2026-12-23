import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BorderedRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.Domain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Parts of a topological surface with a collared rim

A part of a surface without boundary has a collared rim when an open product of the rim with the
line lies in the surface, the part being its upper half there and a neighbourhood of each of its
other points. A compact such part with finitely many rim circles in an orientable surface is a
marked surface: the surface is made smooth round it so that the collars are smooth bands.

## Main definitions

* `Canon.RimCollar`

## Main results

* `Canon.RimCollar.exists_markedSurface`
* `Canon.RimCollar.boundaryData`, `Canon.RimCollar.exists_homeomorph_of_boundaryPathIso`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The map `κ` is a collar of the rim `R` of the part `Q`: an open product of the rim with the
line in which the part is the upper half, the other points of the part being inner ones. -/
structure RimCollar {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R] (κ : R × ℝ → Y)
    (Q : Set Y) : Prop where
  /-- The collar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding κ
  /-- In the collar the part is the upper half. -/
  mem_iff : ∀ q, κ q ∈ Q ↔ 0 ≤ q.2
  /-- A point of the part is inner or on the rim. -/
  mem_or : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ p, κ (p, 0) = y

/-- The rim in the part. -/
def RimCollar.rimIncl {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R] {κ : R × ℝ → Y}
    {Q : Set Y} (h : RimCollar κ Q) : C(R, Q) :=
  ⟨fun p => ⟨κ (p, 0), (h.mem_iff _).2 le_rfl⟩,
    (h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The rim lies homeomorphically in the part. -/
theorem RimCollar.isEmbedding_rimIncl {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R]
    {κ : R × ℝ → Y} {Q : Set Y} (h : RimCollar κ Q) : IsEmbedding h.rimIncl :=
  .of_comp h.rimIncl.continuous continuous_subtype_val
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0))

/-- The polar map of the open cylinder onto the punctured plane. -/
private def polar (q : Circle × ℝ) : ℂ := (Real.exp q.2 : ℂ) * q.1

private theorem norm_polar (q : Circle × ℝ) : ‖polar q‖ = Real.exp q.2 := by
  simp [polar, Circle.norm_coe]

private theorem isOpenEmbedding_polar : IsOpenEmbedding polar := by
  have hne : ∀ q, polar q ≠ 0 := fun q h => by
    have := norm_polar q
    rw [h, norm_zero] at this
    exact (Real.exp_pos q.2).ne this
  let e : Circle × ℝ ≃ₜ {w : ℂ // w ≠ 0} :=
    { toFun := fun q => ⟨polar q, hne q⟩
      invFun := fun w => (⟨(‖(w : ℂ)‖ : ℂ)⁻¹ * w, by
        simp [Submonoid.unitSphere, w.2]⟩, Real.log ‖(w : ℂ)‖)
      left_inv := fun q => Prod.ext (Subtype.ext (by
        simp only [norm_polar]
        simp [polar]))
        (by simp [norm_polar])
      right_inv := fun w => Subtype.ext (by
        simp [polar, Real.exp_log (norm_pos_iff.2 w.2), w.2])
      continuous_toFun := (by unfold polar; fun_prop : Continuous polar).subtype_mk _
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
        · exact ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).inv₀
            fun w => by simp [w.2]).mul continuous_subtype_val
        · exact (continuous_norm.comp continuous_subtype_val).log fun w => by simp [w.2] }
  exact isOpen_ne.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- A smooth strictly increasing squeeze of the line into the interval. -/
private def squeeze (s : ℝ) : ℝ := 2 / Real.pi * Real.arctan s

private theorem abs_squeeze_lt (s : ℝ) : |squeeze s| < 1 := by
  have hpi := Real.pi_pos
  rw [squeeze, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one hpi]
  have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  linarith

private theorem strictMono_squeeze : StrictMono squeeze :=
  Real.arctan_strictMono.const_mul (by have := Real.pi_pos; positivity)

/-- The band round a rim circle read in the punctured plane. -/
private def bandCoord (q : ℝ × ℝ) : ℂ :=
  Complex.exp ((squeeze q.2 : ℂ) + (2 * Real.pi * q.1 : ℝ) * Complex.I)

private theorem bandCoord_eq (q : ℝ × ℝ) :
    bandCoord q = polar (Circle.exp (2 * Real.pi * q.1), squeeze q.2) := by
  simp [bandCoord, polar, Complex.exp_add]

private theorem contDiff_bandCoord : ContDiff ℝ ∞ bandCoord := by
  refine Complex.contDiff_exp.comp (ContDiff.add ?_ ?_)
  · exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const

private theorem injective_fderiv_bandCoord (q : ℝ × ℝ) : Injective (fderiv ℝ bandCoord q) := by
  let A : ℝ × ℝ →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp ((2 / Real.pi * (1 / (1 + q.2 ^ 2))) •
      ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      (Complex.I • (Complex.ofRealCLM.comp ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => squeeze q.2)
      ((2 / Real.pi * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((Real.hasDerivAt_arctan q.2).const_mul (2 / Real.pi)).comp_hasFDerivAt q hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.const_mul (2 * Real.pi)
  have hA : HasFDerivAt
      (fun q : ℝ × ℝ => (squeeze q.2 : ℂ) + Complex.I * (2 * Real.pi * q.1 : ℝ)) A q :=
    (Complex.ofRealCLM.hasFDerivAt.comp q h1).add
      ((Complex.ofRealCLM.hasFDerivAt.comp q h2).const_mul Complex.I)
  have he : bandCoord = fun q : ℝ × ℝ =>
      Complex.exp ((squeeze q.2 : ℂ) + Complex.I * (2 * Real.pi * q.1 : ℝ)) :=
    funext fun q => by simp [bandCoord, mul_comm]
  rw [he]
  erw [((Complex.hasDerivAt_exp _).complexToReal_fderiv.comp q hA).fderiv]
  rw [← ((Complex.hasDerivAt_exp _).complexToReal_fderiv).fderiv]
  have key : ∀ k : ℝ, k ≠ 0 → Injective (Complex.ofRealCLM.comp (k •
      ContinuousLinearMap.snd ℝ ℝ ℝ) + Complex.I • (Complex.ofRealCLM.comp
        ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ)) : ℝ × ℝ →L[ℝ] ℂ) := fun k hk v w hvw =>
    Prod.ext (by simpa [Real.pi_ne_zero] using congrArg Complex.im hvw)
      (by simpa [hk] using congrArg Complex.re hvw)
  exact (IsRegularAt.exp _).bijective.injective.comp (key _ (by
    have : (0 : ℝ) < 1 + q.2 ^ 2 := by positivity
    have := Real.pi_pos
    positivity))

variable {Y R : Type} [TopologicalSpace Y] [TopologicalSpace R] [T2Space Y]
  [SecondCountableTopology Y] {κ : R × ℝ → Y} {Q : Set Y} {ι : Type} [Finite ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- A compact part with a rim of finitely many circles in an orientable surface is a marked
surface, whose boundary is the rim. -/
theorem RimCollar.exists_markedSurface (h : RimCollar κ Q) (hY : HasPlaneCharts Y)
    (hYo : IsOrientableManifold 2 Y) (e : ι × Circle ≃ₜ R) (hQ : IsCompact Q) (hQne : Q.Nonempty) :
    ∃ (P : MarkedSurface) (Φ : P.carrier ≃ₜ Q),
      ∀ x, x ∈ P.boundary ↔ Φ x ∈ range h.rimIncl := by
  classical
  obtain ⟨y₀, hy₀⟩ := hQne
  have : Nonempty Y := ⟨y₀⟩
  have : CompactSpace R := e.compactSpace
  have : LocallyCompactSpace Y := by
    choose c hc using hY
    let _ : ChartedSpace ℂ Y :=
      { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
    exact ChartedSpace.locallyCompactSpace ℂ Y
  -- the charts of the collars
  let g : ι → Circle × ℝ → Y := fun i q => κ (e (i, q.1), q.2)
  have hg : ∀ i, IsOpenEmbedding (g i) := fun i =>
    h.isOpenEmbedding.comp ((e.isOpenEmbedding.comp
      (show IsOpenEmbedding fun z : Circle => (i, z) from ⟨isEmbedding_prodMkRight i, by
        convert (isOpen_discrete ({i} : Set ι)).prod (isOpen_univ (X := Circle))
        ext w
        simp [Prod.ext_iff, eq_comm]⟩)).prodMap
        IsOpenEmbedding.id)
  let χ₀ : ι → OpenPartialHomeomorph Y ℂ := fun i =>
    ((hg i).toOpenPartialHomeomorph (g i)).symm.trans
      (isOpenEmbedding_polar.toOpenPartialHomeomorph polar)
  have hχ₀s : ∀ i, (χ₀ i).source = range (g i) := fun i => by simp [χ₀]
  have hχ₀ : ∀ i q, χ₀ i (g i q) = polar q := fun i q => by
    simp [χ₀, (hg i).toOpenPartialHomeomorph_left_inv]
  have hsmooth : IsSmoothFamily (range χ₀) := by
    rintro _ ⟨i, rfl⟩ x hx _ ⟨j, rfl⟩ hxj
    rw [hχ₀s] at hx hxj
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨q', hq'⟩ := hxj
    obtain ⟨hi, -⟩ := Prod.ext_iff.1 (h.isOpenEmbedding.injective hq')
    obtain rfl : j = i := congrArg Prod.fst (e.injective hi)
    exact IsRegularAt.id.congr_of_eventuallyEq ((χ₀ j).eventually_right_inverse
      ((χ₀ j).map_source (by rw [hχ₀s]; exact mem_range_self q)))
  -- the smooth surface round the part
  have hK₀ : IsCompact (κ '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := exists_isSmoothFamily_extend hY hsmooth hK₀ (by
    rintro _ ⟨⟨p, t⟩, -, rfl⟩
    exact ⟨χ₀ (e.symm p).1, mem_range_self _, by
      rw [hχ₀s]; exact ⟨((e.symm p).2, t), by simp [g]⟩⟩) hQ
  let W : Opens Y := ⟨⋃ χ ∈ 𝒜, χ.source, isOpen_biUnion fun χ _ => χ.open_source⟩
  have hQW : Q ⊆ W := fun x hx => by
    obtain ⟨χ, hχ, hxχ⟩ := hcov x (.inr hx)
    exact mem_iUnion₂.2 ⟨χ, hχ, hxχ⟩
  have : Nonempty W := ⟨⟨y₀, hQW hy₀⟩⟩
  set r : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  let to2 : OpenPartialHomeomorph Y ℂ → OpenPartialHomeomorph W E2 := fun χ =>
    (W.openPartialHomeomorphSubtypeCoe inferInstance).trans
      (χ.trans r.toHomeomorph.toOpenPartialHomeomorph)
  choose cχ hcχ hxχ using fun x : W =>
    (show ∃ χ ∈ 𝒜, (x : Y) ∈ χ.source from by
      obtain ⟨χ, hχ, hx⟩ := mem_iUnion₂.1 x.2
      exact ⟨χ, hχ, hx⟩)
  let cs : ChartedSpace E2 W :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (cχ x)
      mem_chart_source := fun x => by simp [to2, hxχ x]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hcχ x) }
  have : IsManifold (𝓡 2) ∞ W := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ W ?_
    rintro _ _ ⟨χ, hχ, rfl⟩ ⟨χ', hχ', rfl⟩
    intro v hv
    simp [to2] at hv
    obtain ⟨⟨hv1, hv1'⟩, hv2⟩ := hv
    refine ContDiffAt.contDiffWithinAt ?_
    have hval : ∀ y ∈ W, (((W.openPartialHomeomorphSubtypeCoe inferInstance).symm y : W) : Y) = y :=
      fun y hy => (W.openPartialHomeomorphSubtypeCoe inferInstance).right_inv (by simpa using hy)
    have hreg := h𝒜 χ' hχ' (χ.symm (r.symm v)) (hval _ hv1' ▸ hv2) χ hχ (χ.map_target hv1)
    rw [χ.right_inv hv1] at hreg
    have hc := r.contDiff.contDiffAt.comp v
      (hreg.contDiffAt.comp v r.symm.contDiff.contDiffAt)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [((χ.isOpen_inter_preimage_symm W.2).preimage r.symm.continuous).mem_nhds
      (show r.symm v ∈ χ.target ∩ χ.symm ⁻¹' W from ⟨hv1, hv1'⟩)] with w hw
    simp [to2, hval _ hw.2]
  obtain ⟨o⟩ := (hYo.of_isOpenEmbedding W.2.isOpenEmbedding_subtypeVal).isSmoothlyOrientable
  -- the bands
  have hb : ∀ i (q : ℝ × ℝ),
      g i (Circle.exp (2 * Real.pi * q.1), squeeze q.2) ∈ κ '' (univ ×ˢ Icc (-1) 1) :=
    fun i (q : ℝ × ℝ) => ⟨_, ⟨mem_univ _, abs_le.1 (abs_squeeze_lt q.2).le⟩, rfl⟩
  let b : ι → ℝ × ℝ → W := fun i q => ⟨g i (Circle.exp (2 * Real.pi * q.1), squeeze q.2), by
    obtain ⟨χ, hχ, hxχ⟩ := hcov _ (.inl (hb i q))
    exact mem_iUnion₂.2 ⟨χ, hχ, hxχ⟩⟩
  have hbsm : ∀ i q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (b i) q ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) q) := by
    intro i q
    obtain ⟨χ, hχ, hx, hsub, heq⟩ := hkeep _ (hb i q) (χ₀ i) (mem_range_self i)
      (by rw [hχ₀s]; exact mem_range_self _)
    set c := to2 χ
    have hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ W :=
      IsManifold.subset_maximalAtlas (mem_image_of_mem _ hχ)
    have hbc : Continuous (b i) :=
      ((hg i).continuous.comp (by unfold squeeze; fun_prop)).subtype_mk _
    have hcs : b i q ∈ c.source := by simp [c, to2, b, hx]
    have hcb : c ∘ b i =ᶠ[𝓝 q] r ∘ bandCoord := by
      filter_upwards [hbc.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcs)] with w hw
      have hw' : ((b i w : W) : Y) ∈ χ.source := by simpa [c, to2] using hw
      have he : c (b i w) = r (χ ((b i w : W) : Y)) := rfl
      show c (b i w) = r (bandCoord w)
      rw [he, heq hw', hχ₀, bandCoord_eq]
    have hR : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (c ∘ b i) q :=
      (r.contDiff.comp contDiff_bandCoord).contMDiff.contMDiffAt.congr_of_eventuallyEq hcb
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (b i) q := by
      refine ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hcs))).comp q hR |>.congr_of_eventuallyEq ?_
      filter_upwards [hbc.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcs)] with w hw
      exact (c.left_inv hw).symm
    refine ⟨hsm, fun v w hvw => ?_⟩
    have hcd := (contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hcs)
    have h1 := (hcd.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (c ∘ b i) q = fderiv ℝ (r ∘ bandCoord) q := by
      rw [hcb.mfderiv_eq, mfderiv_eq_fderiv]
    rw [h1.mfderiv] at h2
    have hinj : Injective (fderiv ℝ (r ∘ bandCoord) q) := by
      erw [((r.toContinuousLinearEquiv.hasFDerivAt).comp q
        (contDiff_bandCoord.differentiable (by simp) q).hasFDerivAt).fderiv]
      exact r.injective.comp (injective_fderiv_bandCoord q)
    refine hinj ?_
    have := congrArg (mfderiv (𝓡 2) (𝓡 2) c (b i q)) hvw
    exact (DFunLike.congr_fun h2 v).symm.trans (this.trans (DFunLike.congr_fun h2 w))
  have hsurj : ∀ f : ℝ × ℝ →L[ℝ] E2, Injective f → Surjective f := fun f hf =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by simp)).1 hf
  have hband : BandDomain b (Subtype.val ⁻¹' Q) := by
    refine ⟨fun i => ⟨fun q => (hbsm i q).1, fun x s => Subtype.ext ?_, fun p q hpq => ?_,
      fun q => ⟨(hbsm i q).2, (hsurj (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) q) (hbsm i q).2 :)⟩⟩,
      fun i q => ?_, fun x hx => ?_⟩
    · show g i _ = g i _
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg i).injective (congrArg Subtype.val hpq))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      refine ⟨strictMono_squeeze.injective h2, -m, ?_⟩
      push_cast
      nlinarith [Real.pi_pos]
    · show g i _ ∈ Q ↔ _
      rw [h.mem_iff]
      show 0 ≤ squeeze q.2 ↔ _
      rw [← strictMono_squeeze.le_iff_le (a := 0) (b := q.2), show squeeze 0 = 0 by simp [squeeze]]
    · refine (h.mem_or x hx).imp (fun hi => ?_) fun ⟨p, hp⟩ => ?_
      · exact preimage_interior_subset_interior_preimage continuous_subtype_val hi
      · refine ⟨(e.symm p).1, Complex.arg ((e.symm p).2 : ℂ) / (2 * Real.pi), Subtype.ext ?_⟩
        show κ (e (_, Circle.exp (2 * Real.pi * (_ / (2 * Real.pi)))), squeeze 0) = _
        rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
        simpa [squeeze] using hp
  have hQc : IsCompact (Subtype.val ⁻¹' Q : Set W) :=
    Subtype.isCompact_iff.2 (by
      convert hQ using 1
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨⟨y, hQW hy⟩, hy, rfl⟩⟩)
  obtain ⟨P, Φ, hΦ⟩ := hband.exists_markedSurface o hQc
  let Ψ : (Subtype.val ⁻¹' Q : Set W) ≃ₜ Q :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hQW y.2⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨P, Φ.trans Ψ, fun x => (hΦ x).trans ⟨fun ⟨i, θ, hθ⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩⟩
  · refine ⟨e (i, Circle.exp (2 * Real.pi * θ)), Subtype.ext ?_⟩
    have := congrArg Subtype.val hθ
    simpa [b, g, squeeze, rimIncl, Ψ] using this
  · refine ⟨(e.symm p).1, Complex.arg ((e.symm p).2 : ℂ) / (2 * Real.pi), Subtype.ext ?_⟩
    show κ (e (_, Circle.exp (2 * Real.pi * (_ / (2 * Real.pi)))), squeeze 0) = _
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    simpa [squeeze, rimIncl, Ψ] using congrArg Subtype.val hp

/-- A compact connected part with a collared rim has boundary data at its rim points. -/
theorem RimCollar.boundaryData (h : RimCollar κ Q) (hY : HasPlaneCharts Y)
    (hYo : IsOrientableManifold 2 Y) (e : ι × Circle ≃ₜ R) (hQ : IsCompact Q) (hQc : IsConnected Q)
    (a : R) :
    Nonempty (BoundaryRelation h.rimIncl a) ∧ (Nonempty (BoundaryMarking h.rimIncl a) ∨
      Subsingleton (FundamentalGroup Q (h.rimIncl a)) ∧
        ∀ y, Joined (h.rimIncl a) (h.rimIncl y) → Joined a y) := by
  obtain ⟨P, Φ, hΦ⟩ := h.exists_markedSurface hY hYo e hQ hQc.nonempty
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQc
  have : ConnectedSpace P.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  obtain ⟨α, _, S, Ψ, hS, hsep⟩ := P.exists_polygon
    ⟨Φ.symm (h.rimIncl a), (hΦ _).2 (by simp)⟩ (finite_empty (α := P.carrier))
  let f : (S.unshift : PolygonScheme Unit α PUnit.{1}).Realisation ≃ₜ P.carrier := Ψ
  refine boundaryData_of_polygon h.isEmbedding_rimIncl hsep isClopen_univ
    ((f.trans Φ).trans (Homeomorph.Set.univ Q).symm) (fun x => ?_) (mem_univ _)
  exact (hΦ (f x)).symm.trans ((hS.boundary x).trans (hsep.isFreePoint_iff x))

/-- A compact connected part with a collared rim is path connected and locally so. -/
theorem RimCollar.pathConnectedSpace (h : RimCollar κ Q) (hY : HasPlaneCharts Y)
    (hYo : IsOrientableManifold 2 Y) (e : ι × Circle ≃ₜ R) (hQ : IsCompact Q)
    (hQc : IsConnected Q) : LocallyPathConnectedSpace Q ∧ PathConnectedSpace Q := by
  obtain ⟨P, Φ, -⟩ := h.exists_markedSurface hY hYo e hQ hQc.nonempty
  have : LocallyPathConnectedSpace P.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : LocallyPathConnectedSpace Q := Φ.symm.isOpenEmbedding.locallyPathConnectedSpace
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQc
  exact ⟨inferInstance, pathConnectedSpace_iff_connectedSpace.2 inferInstance⟩

variable {Y' R' : Type} [TopologicalSpace Y'] [TopologicalSpace R'] [T2Space Y']
  [SecondCountableTopology Y'] {κ' : R' × ℝ → Y'} {Q' : Set Y'}

/-- Compact connected parts with collared rims are rigid relative to their rims. -/
theorem RimCollar.exists_homeomorph_of_boundaryPathIso (h : RimCollar κ Q) (h' : RimCollar κ' Q')
    (hY : HasPlaneCharts Y) (hY' : HasPlaneCharts Y') (hYo : IsOrientableManifold 2 Y)
    (hYo' : IsOrientableManifold 2 Y') (e : ι × Circle ≃ₜ R) (hQ : IsCompact Q)
    (hQ' : IsCompact Q') (hQc : IsConnected Q) (hQc' : IsConnected Q') [Nonempty R]
    {b : R ≃ₜ R'} (Θ : BoundaryPathIso h.rimIncl h'.rimIncl (b : C(R, R'))) :
    ∃ (g : Q ≃ₜ Q') (hg : ∀ p, g (h.rimIncl p) = h'.rimIncl (b p)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ := by
  obtain ⟨P, Φ, hΦ⟩ := h.exists_markedSurface hY hYo e hQ hQc.nonempty
  obtain ⟨P', Φ', hΦ'⟩ := h'.exists_markedSurface hY' hYo' (e.trans b) hQ' hQc'.nonempty
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQc
  have : ConnectedSpace Q' := isConnected_iff_connectedSpace.1 hQc'
  have : ConnectedSpace P.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have : ConnectedSpace P'.carrier := Φ'.symm.surjective.connectedSpace Φ'.symm.continuous
  let i : C(R, P.carrier) := (Φ.symm : C(Q, P.carrier)).comp h.rimIncl
  let j : C(R', P'.carrier) := (Φ'.symm : C(Q', P'.carrier)).comp h'.rimIncl
  have hr : range i = P.boundary := by
    ext p
    rw [hΦ]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, by simp [← hx, i]⟩, fun ⟨x, hx⟩ => ⟨x, by simp [hx, i]⟩⟩
  have hr' : range j = P'.boundary := by
    ext p
    rw [hΦ']
    exact ⟨fun ⟨x, hx⟩ => ⟨x, by simp [← hx, j]⟩, fun ⟨x, hx⟩ => ⟨x, by simp [hx, j]⟩⟩
  have hi : ∀ x, Φ (i x) = h.rimIncl x := fun x => Φ.apply_symm_apply _
  let Θ₁ : BoundaryPathIso i j ((b : C(R, R')).comp (ContinuousMap.id R)) :=
    (Θ.compHomeomorph (i'' := j) Φ'.symm (ContinuousMap.id R') fun _ => rfl).precompHomeomorph
      (i'' := i) Φ (ContinuousMap.id R) hi
  obtain ⟨g, hg, hgΘ⟩ := MarkedSurface.exists_homeomorph_of_boundaryPathIso
    (Φ.symm.isEmbedding.comp h.isEmbedding_rimIncl)
    (Φ'.symm.isEmbedding.comp h'.isEmbedding_rimIncl) hr hr' (b := b) Θ₁
  let G : Q ≃ₜ Q' := (Φ.symm.trans g).trans Φ'
  have hG : ∀ p, G (h.rimIncl p) = h'.rimIncl (b p) := fun p => by
    show Φ' (g (i p)) = _
    rw [hg, show Φ' (j (b p)) = _ from Φ'.apply_symm_apply _]
  refine ⟨G, hG, fun x y γ => ?_⟩
  obtain ⟨δ, rfl⟩ := (quotientHomeomorphEquiv Φ (hi x) (hi y)).surjective γ
  apply (quotientHomeomorphEquiv Φ'.symm (rfl : Φ'.symm (h'.rimIncl (b x)) = j (b x))
    (rfl : Φ'.symm (h'.rimIncl (b y)) = j (b y))).injective
  refine (hgΘ x y δ).trans ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk p => ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show g (p t) = Φ'.symm (Φ' (g (Φ.symm (Φ (p t)))))
  rw [Φ.symm_apply_apply, Φ'.symm_apply_apply]

end Canon

end
