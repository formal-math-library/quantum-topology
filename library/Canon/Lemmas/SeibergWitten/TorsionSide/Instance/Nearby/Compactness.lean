/-
Configurations of one field with residuals tending to zero in the screened gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.SliceTail
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeInjective
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.ChangeField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev

/-!
# Configurations of one field with residuals tending to zero

For a field with the direction of the field of the ends there the reference has no gauge defect
and solves the equations outside a compact set.  So configurations of the field with bounded
spinors, differences from the reference bounded in the square mean with uniformly small tails and
residuals tending to zero have a subsequence of conjugates whose differences from the reference
converge in `L²_1`.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.reference_equation_of_direction_eq`: the
  reference solves the equations of the field beyond the depth.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.gaugeDefect_reference`: its gauge defect.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_screened_subseq_of_residual`: the
  subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **The reference solves the equations of a field with the direction of the ends** beyond the
depth. -/
theorem reference_equation_of_direction_eq {v : P.Field} {T : ℝ}
    (hdir : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {x : P.carrier} (hx : max T 0 < d.exhaustion x) :
    seibergWittenAt d.isFrame v (d.form d.endField) x
      (d.reference x, fun i => frameDeriv d.frame i d.reference x) = 0 := by
  have hev : direction d.isFrame v =ᶠ[𝓝 x] direction d.isFrame d.endField :=
    eventually_of_mem ((isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).mem_nhds hx)
      fun y (hy : max T 0 < d.exhaustion y) => hdir y ((le_max_left T 0).trans_lt hy)
  rw [seibergWittenAt_congr_direction hev]
  exact d.reference_equation x ((le_max_right T 0).trans_lt hx)

/-- **The gauge defect of the reference** for a field with the direction of the ends beyond a
depth is smooth and bounded, for it vanishes there. -/
theorem gaugeDefect_reference {v : P.Field} (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hdir : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞
        (gaugeDefect d.isFrame v d.reference) ∧
      MemLp (gaugeDefect d.isFrame v d.reference) ∞ (frameVolume d.frame) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  set c := d.reference
  have hZs : ContMDiff (𝓡 3) 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞
      (gaugeDefect d.isFrame v c) := by
    have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ fun x => seibergWittenAt d.isFrame v 0 x
        (c x, fun i => frameDeriv d.frame i c x) :=
      contMDiff_seibergWittenAt_jet hu (fun i j => contMDiff_const (c := (0 : ℝ)))
        d.contMDiff_reference
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (seibergWittenAt d.isFrame v 0 x
        (c x, fun i => frameDeriv d.frame i c x)).1 * imQ (direction d.isFrame v x) :=
      contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp h0)
        (contMDiff_imQ (contMDiff_direction d.isFrame v hu.1 hu.2))
    exact (ContinuousLinearMap.smulRightL ℝ TripleSpace TripleSpace
      (functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈))).contMDiff.comp
      ((tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp
        (h1.prodMk_space contMDiff_const))
  refine ⟨hZs, hZs.continuous.memLp_of_hasCompactSupport <|
    HasCompactSupport.intro (d.isCompact_le (max T 0)) fun x hx => ?_⟩
  have h : (seibergWittenAt d.isFrame v 0 x
      (c x, fun i => frameDeriv d.frame i c x)).1 = 0 :=
    congrArg Prod.fst (d.reference_equation_of_direction_eq hdir (not_le.1 hx))
  refine ContinuousLinearMap.ext fun w => ?_
  simp [gaugeDefect, h]

/-- **Configurations of one field with residuals tending to zero** have a subsequence of
conjugates, with residuals and spinors of the same size, whose differences from the reference
converge in `L²_1`. -/
theorem exists_screened_subseq_of_residual [PreconnectedSpace P.carrier] (hE : P.numEnds ≠ 0)
    {v : P.Field} (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hdir : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {f : ℕ → P.carrier → C₇} (hf : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (f k))
    (hdf : ∀ k i, MemLp (fun x => frameDeriv d.frame i (f k) x -
      frameDeriv d.frame i d.reference x) 2 (frameVolume d.frame))
    {K : ℝ} (hK : ∀ k x, ‖(f k x).1‖ ≤ K) {M : ℝ≥0}
    (hM : ∀ k, eLpNorm (fun x => f k x - d.reference x) 2 (frameVolume d.frame) ≤ M)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (htail : ∀ k (m : ℕ), eLpNorm (fun x => f k x - d.reference x) 2
      ((frameVolume d.frame).restrict {x | (m : ℝ) < d.exhaustion x - max T 0}) ≤
        ENNReal.ofReal (r m))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ k, eLpNorm (fun x => seibergWittenAt d.isFrame v (d.form d.endField) x
      (f k x, fun i => frameDeriv d.frame i (f k) x)) 2 (frameVolume d.frame) ≤
        ENNReal.ofReal (ε k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (f' : ℕ → P.carrier → C₇)
      (D : ℕ → ↥(frameSobolevJets V₈ d.isFrame)) (D₀ : ↥(frameSobolevJets V₈ d.isFrame)),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (f' k) ∧ (∀ x, ‖(f' k x).1‖ ≤ K) ∧
        (∀ x, ‖seibergWittenAt d.isFrame v (d.form d.endField) x
            (f' k x, fun i => frameDeriv d.frame i (f' k) x)‖ =
          ‖seibergWittenAt d.isFrame v (d.form d.endField) x
            (f (φ k) x, fun i => frameDeriv d.frame i (f (φ k)) x)‖) ∧
        IsConjugate d.isFrame (v, f (φ k)) (v, f' k) ∧
        ∀ᵐ x ∂frameVolume d.frame, (D k).1 x = (pairToTriple (f' k x - d.reference x),
          fun i => frameDeriv d.frame i (fun y => pairToTriple (f' k y - d.reference y)) x)) ∧
      Tendsto D atTop (𝓝 D₀) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set c := d.reference with hcdef
  set η := d.form d.endField
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  have hcs := d.contMDiff_reference
  have hlim₀ : Tendsto c (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
    tendsto_const_nhds.congr' (Filter.mem_of_superset (preimage_mem_comap (Ioi_mem_atTop 0))
      fun x hx => (d.reference_eq hx).symm)
  have hlim : Tendsto c (comap (fun x => d.exhaustion x - max T 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rwa [d.comap_exhaustion_sub]
  have hc := d.memLp_top_linearizationField_of_tendsto hdir hv hcs.continuous hlim₀
  have heq : ∀ x ∉ {x | d.exhaustion x ≤ max T 0},
      seibergWittenAt d.isFrame v η x (c x, fun i => frameDeriv d.frame i c x) = 0 :=
    fun x hx => d.reference_equation_of_direction_eq hdir (not_le.1 hx)
  have hη : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => η x ![d.frame i x, d.frame j x] := fun i j =>
    (d.isSmoothForm_form _).contMDiff_apply_vectorFields
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
  have hres₀ : MemLp (fun x => seibergWittenAt d.isFrame v η x
      (c x, fun i => frameDeriv d.frame i c x)) 2 (frameVolume d.frame) :=
    (contMDiff_seibergWittenAt_jet hu hη hcs).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (d.isCompact_le (max T 0)) heq)
  obtain ⟨hZs, hZ⟩ := d.gaugeDefect_reference hv hdir
  obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  -- the spinors in the fourth mean
  obtain ⟨B, hB⟩ := d.exists_bound_of_tendsto hcs.continuous hlim₀
  set A := max K 0 + max B 0 with hA
  have hA0 : 0 ≤ A := by positivity
  have hM₄ : ∀ k, eLpNorm (fun x => (f k x).1 - (c x).1) 4 (frameVolume d.frame) ≤
      ((Real.toNNReal (√(A * M)) : ℝ≥0) : ℝ≥0∞) := fun k => by
    refine (eLpNorm_four_le_of_sq_le (g := fun x => f k x - c x) hA0 M.coe_nonneg
      (ae_of_all _ fun x => ?_) ((hM k).trans_eq (ENNReal.ofReal_coe_nnreal).symm)).trans le_rfl
    rw [sq]
    refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ((hK k x).trans (le_max_left _ _))
      (((norm_fst_le _).trans (hB x)).trans (le_max_left _ _)))) ?_ (norm_nonneg _) hA0
    rw [← Prod.fst_sub]
    exact norm_fst_le _
  obtain ⟨φ, hφ, f', D, D₀, hf', hlimD⟩ := exists_screened_subseq_of_tendsto (hc := hc) hu
    (d.isCylindricalEnd hdir) (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne')
    hlim hcs hZ hZs hres₀
    (fun k hk => eq_zero_of_gaugeImage_eq_zero (d.frameVolume_univ hE) hk)
    ⟨S, fun J => (hS J).2⟩ hf hε hres hdf hM hM₄ hr htail
  refine ⟨φ, hφ, f', D, D₀, fun k => ?_, hlimD⟩
  obtain ⟨h1, h2, h3, h4⟩ := hf' k
  refine ⟨h1, fun x => ?_, h2, h3, h4⟩
  obtain ⟨g, -, hg1, -, hgf⟩ := h3
  rw [show f' k x = _ from hgf x]
  refine le_trans (le_of_eq ?_) (hK (φ k) x)
  have h5 : ‖g x‖ = 1 := by
    have h6 := (Quaternion.normSq_eq_norm_mul_self (g x)).symm.trans (hg1 x)
    nlinarith [norm_nonneg (g x)]
  show ‖(f (φ k) x).1 * g x‖ = _
  rw [norm_mul, h5, mul_one]

end SeibergWitten.TorsionSide.TorusManifold.PreData
