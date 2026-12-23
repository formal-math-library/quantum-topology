/-
Exact perturbations which make the monopoles of countably many fields non-degenerate.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Chart
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeNear
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Irreducible
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Perturbed
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-!
# Exact perturbations off a meagre set

For one field the pairs of a parameter and a monopole of the perturbed equations which tends to
the constant solution along the ends form a separable space, so countably many charts show that
the parameters with a degenerate such monopole are meagre.  So for countably many fields some
arbitrarily small parameter has none.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_exact_forall_injective`: countably
  many fields.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- A monopole of a field which tends to the constant solution along the ends. -/
private def IsTendingMonopole (v : P.Field) (η : P.TwoForm) (f : P.carrier → C₇) : Prop :=
  IsEndMonopole d.isFrame v η d.reference f ∧
    Tendsto f (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0))

/-- The monopole has a non-zero kernel. -/
private def IsDegenerate (v : P.Field) (f : P.carrier → C₇) : Prop :=
  ∃ J : ↥(frameSobolevJets V₈ d.isFrame), J ≠ 0 ∧ ∀ᵐ x ∂frameVolume d.frame,
    linearizationSymbol d.isFrame v x (f x).1 (f x).2 (J.1 x) = 0

variable {K : Set P.carrier} {cf : Lp ℝ 1 (Measure.count : Measure ℕ) → P.carrier → Fin 3 → ℝ}
  (hK : IsCompact K) (hKd : Disjoint K {x | 0 < d.exhaustion x})
  (hcf : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (cf p) ∧ ∀ x ∉ K, cf p x = 0)

/-- The perturbation of a one-form on one field. -/
private def movedForm (v : P.Field) (c : P.carrier → Fin 3 → ℝ) : P.TwoForm :=
  d.form v + frameTwoForm d.isFrame fun x k => frameCurl d.isFrame (fun i y => c y i) k x

include hK hKd hcf in
/-- Monopoles near one of the field can be moved into its slice. -/
private theorem exists_slice_near [PreconnectedSpace P.carrier] {v : P.Field}
    (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hT : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    (p₀ : Lp ℝ 1 (Measure.count : Measure ℕ)) (c : P.carrier → C₇)
    (hc : IsEndMonopole d.isFrame v (d.movedForm v (cf p₀)) d.reference c)
    (hclim : Tendsto c (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (p : Lp ℝ 1 (Measure.count : Measure ℕ))
      (f : P.carrier → C₇) (D : ↥(frameSobolevJets V₈ d.isFrame)),
      ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f →
      (∀ x, seibergWittenAt d.isFrame v (d.movedForm v (cf p)) x
        (f x, fun i => frameDeriv d.frame i f x) = 0) →
      (∀ᵐ x ∂frameVolume d.frame, (D.1 x).1 = pairToTriple (f x - c x)) → ‖D‖ < δ →
      ∃ (f' : P.carrier → C₇) (h : ↥(frameSobolevJets V₈ d.isFrame)),
        ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f' ∧ IsConjugate d.isFrame (v, f) (v, f') ∧
        (∀ x, seibergWittenAt d.isFrame v (d.movedForm v (cf p)) x
          (f' x, fun i => frameDeriv d.frame i f' x) = 0) ∧ ‖h‖ < ε ∧
        (∀ᵐ x ∂frameVolume d.frame, (h.1 x).1 = pairToTriple (f' x - c x)) ∧
        ∀ᵐ x ∂frameVolume d.frame,
          (linearizationSymbol d.isFrame v x (c x).1 (c x).2 (h.1 x)).2.2 = 0 := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hs : (2 * Real.sqrt d.strength : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne'
  have hend := d.isCylindricalEnd hT
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  have hlim : Tendsto c (comap (fun x => d.exhaustion x - max T 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by rwa [d.comap_exhaustion_sub]
  have hfc := d.memLp_top_linearizationField_of_tendsto hT hv hc.contMDiff.continuous hclim
  obtain ⟨x₀, hx₀⟩ := (d.addExact hK hKd (hcf p₀).1 (hcf p₀).2).exists_spinor_ne_zero hv hc
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_gaugeImage (hc := hfc) hend hs hlim
    (gaugeImage_eq_zero_imp hend hu hfc hc.contMDiff hc.equation hx₀)
  obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  obtain ⟨δ, hδ, hnear⟩ := exists_gauge_near hend hs hu hfc hlim hc.contMDiff
    finrank_euclideanSpace_fin (fun J => (hS J).2) hc.equation hC hCb hε
  refine ⟨δ, hδ, fun p f D hf heq hD hDn => ?_⟩
  obtain ⟨f', h, hf', hconj, heq', hn, hval, hg⟩ := hnear _ f D
    (fun i j => ((d.addExact hK hKd (hcf p).1 (hcf p).2).isSmoothForm_form v
      ).contMDiff_apply_vectorFields (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
        (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)) hf heq hD hDn
  exact ⟨f', h, hf', hconj, heq', hn, hval.mono fun x hx => congrArg Prod.fst hx, hg⟩

include hK hKd hcf in
/-- **For one field the degenerate parameters are meagre.** -/
private theorem isMeagre_degenerate_parameters [PreconnectedSpace P.carrier] {v : P.Field}
    (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hT : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {bf : Lp ℝ 1 (Measure.count : Measure ℕ) →L[ℝ] Lp TripleSpace 2 (frameVolume d.frame)}
    (hbf : ∀ p, ⇑(bf p) =ᵐ[frameVolume d.frame] fun x =>
      tripleEquiv ((0, fun k => -frameCurl d.isFrame (fun i y => cf p y i) k x, 0) : V₈))
    {U : Set P.carrier} (hU : IsOpen U) (hUne : U.Nonempty)
    (hexact : ∀ β : P.carrier → Fin 3 → ℝ, MemLp β 2 (frameVolume d.frame) →
      (∀ p, ∫ x, ∑ k, β x k * frameCurl d.isFrame (fun i y => cf p y i) k x
        ∂frameVolume d.frame = 0) →
      ∀ w : P.carrier → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → HasCompactSupport w →
        tsupport w ⊆ U → ∫ x, ∑ k, β x k * frameCurl d.isFrame (fun i y => w y i) k x
          ∂frameVolume d.frame = 0) :
    IsMeagre {p | ∃ f, IsTendingMonopole d v (d.movedForm v (cf p)) f ∧ IsDegenerate d v f} := by
  have := completeSpace_frameSobolevJets (V := V₈) d.isFrame
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology ↥(frameSobolevJets V₈ d.isFrame) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  set s : ℝ := 2 * Real.sqrt d.strength
  have hs : s ≠ 0 := by
    have := Real.sqrt_pos.2 d.strength_pos
    simp only [s]
    positivity
  have hend := d.isCylindricalEnd hT
  have hlim' : ∀ {f : P.carrier → C₇},
      Tendsto f (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0)) →
      Tendsto f (comap (fun x => d.exhaustion x - max T 0) atTop) (𝓝 ((s : ℍ[ℝ]), 0)) :=
    fun h => by rwa [d.comap_exhaustion_sub]
  -- the space of pairs and one chart at each
  let Z : Set (↥(frameSobolevJets V₈ d.isFrame) × Lp ℝ 1 (Measure.count : Measure ℕ)) :=
    {z | ∃ f, IsTendingMonopole d v (d.movedForm v (cf z.2)) f ∧
    IsDegenerate d v f ∧
    ∀ᵐ x ∂frameVolume d.frame, (z.1.1 x).1 = pairToTriple (f x - d.reference x)}
  have key : ∀ z : Z, ∃ ε > (0 : ℝ), ∃ C : Set (Lp ℝ 1 (Measure.count : Measure ℕ)), IsClosed C ∧ interior C = ∅ ∧
      ∀ z' : Z, dist (z' : ↥(frameSobolevJets V₈ d.isFrame) × Lp ℝ 1 (Measure.count : Measure ℕ)) z < ε → z'.1.2 ∈ C := by
    rintro ⟨⟨D₀, p₀⟩, c, ⟨hc, hclim⟩, -, hD₀⟩
    obtain ⟨x₀, hx₀⟩ := (d.addExact hK hKd (hcf p₀).1 (hcf p₀).2).exists_spinor_ne_zero hv hc
    have hfc : MemLp (linearizationField d.isFrame v c) ∞ (frameVolume d.frame) :=
      d.memLp_top_linearizationField_of_tendsto hT hv hc.contMDiff.continuous hclim
    have hchart := exists_degenerate_parameters_near (he := d.isFrame) (η := d.form v) (cf := cf)
      (bf := bf) (p₀ := p₀) (c := c) hfc finrank_euclideanSpace_fin hend hs
      ⟨hv.contMDiff, hv.ne_zero⟩ (hlim' hclim) (fun J => (hS J).1) hc.contMDiff
    obtain ⟨ε, hε, C, hC, hCint, hgood⟩ :=
      hchart hc.equation hx₀ hbf hU hUne hexact fun ε hε => exists_slice_near d hK hKd hcf hv hT p₀ c hc hclim hε
    refine ⟨ε, hε, C, hC, hCint, ?_⟩
    rintro ⟨⟨D, p⟩, f, ⟨hf, hflim⟩, hdeg, hD⟩ hdist
    obtain ⟨hDD, hpp⟩ := max_lt_iff.1 hdist
    refine hgood p (by rwa [← dist_eq_norm]) f (D - D₀) hf.contMDiff hf.equation
      (d.memLp_top_linearizationField_of_tendsto hT hv hf.contMDiff.continuous hflim)
      ((d.addExact hK hKd (hcf p).1 (hcf p).2).exists_spinor_ne_zero hv hf) ?_ (by rwa [← dist_eq_norm]) hdeg
    filter_upwards [Lp.coeFn_sub D.1 D₀.1, hD, hD₀] with x h1 h2 h3
    rw [show (D - D₀).1 x = D.1 x - D₀.1 x from h1, Prod.fst_sub, h2, h3, ← map_sub]
    exact congrArg pairToTriple (sub_sub_sub_cancel_right _ _ _)
  choose ε hε C hC hCint hgood using key
  -- countably many suffice
  obtain ⟨A, hAc, hA⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun z : Z => Metric.ball z (ε z)) fun z => Metric.ball_mem_nhds z (hε z)
  have hnd : IsMeagre (⋃ z ∈ A, C z) := isMeagre_biUnion hAc fun z _ =>
    (((hC z).isNowhereDense_iff).2 (hCint z)).isMeagre
  refine hnd.mono ?_
  rintro p ⟨f, hf, hdeg⟩
  have hR : IsEndMonopole d.isFrame v (d.movedForm v (cf p)) d.reference f := hf.1
  obtain ⟨D, hD⟩ := exists_jet_of_memLp_sub (he := d.isFrame) hR.contMDiff d.contMDiff_reference
    hR.memLp_sub hR.memLp_frameDeriv_sub
  obtain ⟨z, hzA, hz⟩ := mem_iUnion₂.1
    (hA.ge (mem_univ (⟨(D, p), f, hf, hdeg, hD.mono fun x hx => by rw [hx]⟩ : Z)))
  exact mem_iUnion₂.2 ⟨z, hzA, hgood z _ (Metric.mem_ball.1 hz)⟩

/-- **A small exact perturbation without degenerate monopoles on countably many fields.** -/
theorem exists_exact_forall_injective [ConnectedSpace P.carrier] {S : Set P.Field}
    (hS : S.Countable) (hSv : ∀ v ∈ S, IsEndField d.isFrame d.endField v) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set P.carrier) (c : P.carrier → Fin 3 → ℝ) (hK : IsCompact K)
      (hKd : Disjoint K {x | 0 < d.exhaustion x})
      (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) (hc0 : ∀ x ∉ K, c x = 0),
      (∀ x k, |frameCurl d.isFrame (fun i y => c y i) k x| ≤ ε) ∧
      ∀ v ∈ S, ∀ f, IsEndMonopole d.isFrame v ((d.addExact hK hKd hc hc0).form v) d.reference f →
        Tendsto f (comap d.exhaustion atTop)
          (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) →
        ∀ J : ↥(frameSobolevJets V₈ d.isFrame),
          (∀ᵐ x ∂frameVolume d.frame,
            linearizationSymbol d.isFrame v x (f x).1 (f x).2 (J.1 x) = 0) → J = 0 := by
  obtain ⟨K, U, hK, hU, hUne, hUK, hKcl⟩ := d.exists_support_region
  have hKd : Disjoint K {x | 0 < d.exhaustion x} := hKcl.mono_right subset_closure
  obtain ⟨cf, bf, hcf, hbf, ⟨B, hB⟩, horth⟩ := exists_exactPerturbations d.isFrame hK
  have hexact : ∀ β : P.carrier → Fin 3 → ℝ, MemLp β 2 (frameVolume d.frame) →
      (∀ p, ∫ x, ∑ k, β x k * frameCurl d.isFrame (fun i y => cf p y i) k x
        ∂frameVolume d.frame = 0) →
      ∀ w : P.carrier → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → HasCompactSupport w →
        tsupport w ⊆ U → ∫ x, ∑ k, β x k * frameCurl d.isFrame (fun i y => w y i) k x
          ∂frameVolume d.frame = 0 := fun β hβ h w hw _ hwU =>
    horth β hβ h w hw fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (hUK (hwU h'))
  set bad := fun v => {p | ∃ f, d.IsTendingMonopole v (d.movedForm v (cf p)) f ∧
    d.IsDegenerate v f}
  have hbad : IsMeagre (⋃ v ∈ S, bad v) := isMeagre_biUnion hS fun v hv => by
    obtain ⟨L, hL, hLv⟩ := (hSv v hv).exists_compact
    obtain ⟨T, hT⟩ := (hL.image d.contMDiff_exhaustion.continuous).bddAbove
    exact d.isMeagre_degenerate_parameters hK hKd hcf (hSv v hv)
      (fun x hx => hLv x fun h => absurd (hT (mem_image_of_mem _ h)) (not_le.2 hx))
      hbf hU hUne hexact
  obtain ⟨p, hp, hpB⟩ := (dense_of_mem_residual hbad).exists_dist_lt 0
    (show 0 < ε / (|B| + 1) by positivity)
  refine ⟨K, cf p, hK, hKd, (hcf p).1, (hcf p).2, fun x k => (hB p x k).trans ?_,
    fun v hv f hf hlim J hJ => by_contra fun hne =>
      hp (mem_iUnion₂.2 ⟨v, hv, f, ⟨hf, hlim⟩, J, hne, hJ⟩)⟩
  rw [dist_zero_left] at hpB
  calc B * ‖p‖ ≤ (|B| + 1) * ‖p‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (norm_nonneg p)
    _ ≤ ε := by
        rw [← le_div_iff₀' (by positivity)]
        exact hpB.le

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
