/-
Generic sections of the line bundle of a basepoint on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts
import Canon.Lemmas.MonopoleFloer.BlownUp.TransverseSections
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SeriesMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Generic sections on the blow-up

The integrals of the spinor of a point of the blow-up against the tests of a phase atlas take all
values, also on the boundary.  They depend linearly on the tests.  So there is a space of sections
which take all values at each point.  As countably many families of points meet all trajectories at
time zero, generic sections near each given section are transverse to zero along all trajectories.

## Main results

* `MonopoleFloer.isBasepointSection_spinorInner`: the coordinates of the spinor at the basepoint.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_surjective_sections`: sections with all values.
* `MonopoleFloer.exists_isGenericSection_near`: generic sections near each section.
* `MonopoleFloer.exists_isGenericSection`: generic sections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {p : Y}

/-- Sums of sections of the line bundle of a basepoint. -/
theorem IsBasepointSection.add {σ σ' : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ)
    (hσ' : IsBasepointSection e (direction he u) p σ') :
    IsBasepointSection e (direction he u) p fun c => σ c + σ' c :=
  ⟨fun c g hg hc => (congrArg₂ (· + ·) (hσ.1 c g hg hc) (hσ'.1 c g hg hc)).trans
    (mul_add _ _ _).symm, fun k F hF => (hσ.2 k F hF).add (hσ'.2 k F hF)⟩

/-- The coordinates of the spinor at a point are sections of the line bundle of the point. -/
theorem isBasepointSection_value {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [Fintype ι] (f : ι → (x : X) → TangentSpace I x) {n : X → Fin 3 → ℝ} {x : X}
    (hn : n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) (ψ : ℍ[ℝ]) :
    IsBasepointSection f n x fun c => spinorInner (n x) (c.2.2 x) ψ := by
  refine ⟨fun c g hg hc => spinorInner_spinorSMul hn _ _ _, fun k F hF => ?_⟩
  let L : ℍ[ℝ] →ₗ[ℝ] ℂ :=
    { toFun φ := spinorInner (n x) φ ψ
      map_add' φ φ' := spinorInner_add_left _ φ φ' ψ
      map_smul' r φ := (spinorInner_smul_left _ r φ ψ).trans Complex.real_smul.symm }
  exact L.toContinuousLinearMap.contDiff.comp (contMDiff_iff_contDiff.1
    (hF.1.2.comp (contMDiff_id.prodMk contMDiff_const)))

/-- **The coordinates of the spinor** at the basepoint are sections of its line bundle. -/
theorem isBasepointSection_spinorInner (hu0 : ∀ x, u x ≠ 0) (p : Y) (ψ : ℍ[ℝ]) :
    IsBasepointSection e (direction he u) p fun c : BlownUp Y =>
      spinorInner (direction he u p) (c.spinor p) ψ :=
  isBasepointSection_value e (direction_sq_add_sq_add_sq he u (hu0 p)) ψ

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open MonopoleFloer

/-- Every separable Banach space is the closure of an image of the space of summable sequences. -/
private theorem exists_denseRange (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    ∃ A : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] E, DenseRange A := by
  let d := TopologicalSpace.denseSeq E
  have h0 (n : ℕ) : 0 < 1 + ‖d n‖ := by positivity
  have h1 (n : ℕ) : ‖(1 + ‖d n‖)⁻¹ • d n‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (h0 n).le, inv_mul_le_one₀ (h0 n)]
    linarith
  refine ⟨KnotContact.seriesMap fun n => (1 + ‖d n‖)⁻¹ • d n,
    (TopologicalSpace.denseRange_denseSeq E).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨lp.single 1 n (1 + ‖d n‖), ?_⟩
  rw [KnotContact.seriesMap_apply h1, tsum_eq_single n fun m hm => by
    rw [lp.single_apply_ne _ _ _ hm, zero_smul], lp.single_apply_self, smul_inv_smul₀ (h0 n).ne']

/-- **There are sections with all values** at all points of the blow-up. -/
theorem exists_surjective_sections (D : SliceDatum) (p : D.Slice) :
    ∃ L : BlownUp D.Slice → lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℂ,
      (∀ κ, IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p fun c => L c κ) ∧
        (∀ c, IsConfiguration D.frame c → Surjective (L c)) ∧
          ∃ C, ∀ c, IsConfiguration D.frame c → ‖L c‖ ≤ C := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  obtain ⟨P⟩ := nonempty_phaseAtlas D.isLocalFrameOn
  obtain ⟨τ, hτ⟩ := exists_isBasepointFactor P p
  have hs := isEquivariantFunction_spinors P
  have : SecondCountableTopology D.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  obtain ⟨A, hA⟩ := exists_denseRange C(D.Slice, Fin P.card → ℍ[ℝ])
  choose! L hL using fun (c : BlownUp D.Slice) (hc : IsSmoothField (c.form, c.spinor)) =>
    P.exists_clm_spinors (he := D.isLocalFrameOn) hu hc
  let S (c : BlownUp D.Slice) : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℂ := τ (c.form, c.spinor) • (L c).comp A
  have hS (κ) {c : BlownUp D.Slice} (hc : IsSmoothField (c.form, c.spinor)) : S c κ =
      τ (c.form, c.spinor) * P.spinors D.isLocalFrameOn D.field (A κ) (c.form, c.spinor) :=
    congrArg (τ (c.form, c.spinor) * ·) (hL c hc (A κ))
  refine ⟨S, fun κ => (isBasepointSection_direction_iff D.isLocalFrameOn D.field).2
    ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩, fun c hc => ?_, ?_⟩
  · refine (hS κ (isSmoothField_gaugeField (SeibergWitten.contMDiff_direction D.isLocalFrameOn
      D.field hu.1 hu.2) hg hc)).trans (Eq.trans ?_ (congrArg (g p * ·) (hS κ hc).symm))
    refine (congrArg₂ (· * ·) rfl ((hs _).apply_gaugeField hc hg)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) (hτ.apply_gaugeField hc hg)
  · rw [show (fun x => S (F x) κ) = _ from funext fun x => hS κ (isSmoothField_slice hF.1 x)]
    exact (hτ.contDiff hF.1).mul ((hs (A κ)).contDiff hF.1)
  · have h1 : Surjective (L c) := fun z => by
      obtain ⟨U, hU⟩ := P.exists_spinors_eq (he := D.isLocalFrameOn) hu hc.1 (spinor_ne_zero hc) z
      exact ⟨U, (hL c hc.1 U).trans hU⟩
    have h2 : DenseRange ((L c).comp A) := h1.denseRange.comp hA (L c).continuous
    have h3 := (Submodule.closed_of_finiteDimensional ((L c).comp A).range).closure_eq
    intro z
    obtain ⟨κ, hκ⟩ : (τ (c.form, c.spinor))⁻¹ * z ∈ ((L c).comp A).range := h3.subset (h2 _)
    exact ⟨κ, (congrArg (τ (c.form, c.spinor) * ·) hκ).trans (mul_inv_cancel_left₀
      (norm_ne_zero_iff.1 ((hτ.norm_eq_one _).trans_ne one_ne_zero)) z)⟩
  · obtain ⟨C, hC0, hC⟩ := P.exists_norm_spinors_le (he := D.isLocalFrameOn) hu
    have := isLocallyFiniteMeasure_frameVolume D.isLocalFrameOn
    refine ⟨C * ((frameVolume D.frame).real univ + 1) * ‖A‖, fun c hc => ?_⟩
    have hs {f : D.Slice → ℝ} (hf : Continuous f) : Integrable f (frameVolume D.frame) :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace f)
    have h1 : Continuous fun y => ‖c.spinor y‖ := hc.1.2.continuous.norm
    have h2 : ∫ y, ‖c.spinor y‖ ∂frameVolume D.frame ≤ (frameVolume D.frame).real univ + 1 := by
      have h3 := integral_mono (hs h1) ((hs continuous_const).add (hs (h1.pow 2))) fun y =>
        (show ‖c.spinor y‖ ≤ 1 + ‖c.spinor y‖ ^ 2 by nlinarith [sq_nonneg (‖c.spinor y‖ - 1)])
      refine h3.trans_eq ((integral_add (hs continuous_const) (hs (h1.pow 2))).trans ?_)
      exact congrArg₂ (· + ·) (by simp) hc.2.2
    rw [norm_smul, hτ.norm_eq_one, one_mul]
    refine ((L c).opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A))
    refine (L c).opNorm_le_bound (by positivity) fun U => (hL c hc.1 U ▸ hC U hc.1).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) (norm_nonneg U)

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **There are generic sections near each section**, for regular data. -/
theorem exists_isGenericSection_near
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) {p : Y} {σ₀ : BlownUp Y → ℂ}
    (hσ₀ : IsBasepointSection e (direction he u) p σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ, IsGenericSection he u q p σ ∧ ∀ c, IsConfiguration e c → ‖σ c - σ₀ c‖ ≤ ε := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  obtain ⟨T, hT, hTF, hTγ⟩ := exists_pointFamilies hu hu0 hq ha
  obtain ⟨L, hL, hL', C, hC⟩ := SliceDatum.exists_surjective_sections
    ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩ p
  obtain ⟨G, -, hG, h⟩ := exists_isGδ_isGenericSection hu hu0 hq (fun κ => hσ₀.add (hL κ))
    (fun c hc => ⟨L c, hL' c hc, fun κ => by rw [map_zero, add_zero]⟩) hT hTF hTγ
  obtain ⟨κ, hκ, hκ'⟩ := hG.exists_dist_lt 0 (div_pos hε (by positivity : 0 < |C| + 1))
  refine ⟨_, h κ hκ, fun c hc => ?_⟩
  rw [dist_zero_left, lt_div_iff₀ (by positivity)] at hκ'
  rw [add_sub_cancel_left]
  refine ((L c).le_of_opNorm_le ((hC c hc).trans (le_abs_self C)) κ).trans ?_
  linarith [norm_nonneg κ]

/-- **Generic sections exist** for regular data. -/
theorem exists_isGenericSection
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) (p : Y) : ∃ σ, IsGenericSection he u q p σ :=
  (exists_isGenericSection_near hu hu0 hq ha (σ₀ := fun _ => 0)
    ⟨fun _ _ _ _ => (mul_zero _).symm, fun _ _ _ => contDiff_const⟩ one_pos).imp fun _ h => h.1

end MonopoleFloer
