/-
The glued configuration on a manifold with a long neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise
import Canon.Lemmas.Manifold.FrameIdentification.SharedCutoff

/-!
# Glued configurations

Let `j` identify a piece of a manifold `N` with cylindrical ends with a piece of the closed manifold
`M`.  Let `R` be a reference configuration on `M` which solves the equations where the shared
cut-off is not `1`, as the constant solution on the middle of a neck does, and `R ∘ j + d` a
monopole on `N`.  The glued configuration is `R` plus the cut-off of `d` carried to `M`.  Its
residual is small in square mean as soon as the cut-off varies slowly and `d` is small where it is
not `1`, with a constant which is the same for all manifolds.

## Main definitions

* `SeibergWitten.Cylinder.IsGlueing`: the data of a glueing.
* `SeibergWitten.Cylinder.IsGlued`: the glued configuration.

## Main results

* `SeibergWitten.Cylinder.exists_isGlued`: it exists.
* `SeibergWitten.Cylinder.eLpNorm_seibergWittenAt_glued_le`: its residual.
* `SeibergWitten.Cylinder.tendsto_eLpNorm_seibergWittenAt_glued`: it tends to zero.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- The data of a glueing: an identification along which the directions and the components of the
perturbations agree, and a shared cut-off which is `1`, with derivative zero, outside `S`. -/
structure IsGlueing (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (u : (x : M) → TangentSpace I x) (u' : (x : N) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (η' : (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (j : OpenPartialHomeomorph N M) (δ : ℝ) (χ : N → ℝ) (χ' : M → ℝ) (S : Set N) : Prop where
  identification : IsFrameIdentification e' e j
  cutoff : IsSharedCutoff e j δ χ χ'
  field : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0
  direction_eq : ∀ x ∈ j.source, direction he' u' x = direction he u (j x)
  perturbation_eq : ∀ x ∈ j.source, ∀ k,
    η' x ![e' (k + 1) x, e' (k + 2) x] = η (j x) ![e (k + 1) (j x), e (k + 2) (j x)]
  measurableSet : MeasurableSet S
  eq_one : ∀ x ∈ j.source, x ∉ S → χ x = 1 ∧ ∀ i, frameDeriv e' i χ x = 0

/-- The configuration `c` is the reference `R` plus `d` cut off by `χ'` and carried along `j`. -/
def IsGlued (j : OpenPartialHomeomorph N M) (χ' : M → ℝ) (R : Configuration he)
    (d : Configuration he') (c : Configuration he) : Prop :=
  (c.1 : M → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e] fun y => R.1 y +
    (χ' y • (d.1 (j.symm y)).1,
      fun i => χ' y • (d.1 (j.symm y)).2 i + frameDeriv e i χ' y • (d.1 (j.symm y)).1)

/-- **The glued configuration exists.** -/
theorem exists_isGlued [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j) (R : Configuration he)
    (d : Configuration he') : ∃ c : Configuration he, IsGlued j χ' R d c := by
  obtain ⟨C, -, hC⟩ := hj.symm.exists_cutJets (he := he') (he' := he) (V := C₇) h.contMDiff'
    h.tsupport_subset' h.nonneg h.abs_le h.abs_frameDeriv_le
  refine ⟨R + C d, ?_⟩
  filter_upwards [Lp.coeFn_add R.1 (C d).1, hC d] with y h1 h2
  rw [show ((R + C d : Configuration he)).1 y = R.1 y + (C d).1 y from h1, h2]

variable [SigmaCompactSpace M]
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {η' : (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [BoundarylessManifold I N] in
/-- A function carried along an identification and extended by zero has no greater norm. -/
theorem eLpNorm_indicator_comp_le {W : Type*} [NormedAddCommGroup W]
    (hj : IsFrameIdentification e e' j.symm) {p : ℝ≥0∞} {F : N → W}
    (hF : AEStronglyMeasurable F (frameVolume e')) :
    eLpNorm (j.target.indicator (F ∘ j.symm)) p (frameVolume e) ≤
      eLpNorm F p (frameVolume e') := by
  have hmap := hj.map_restrict
  simp only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] at hmap
  rw [eLpNorm_indicator_eq_eLpNorm_restrict j.open_target.measurableSet,
    ← eLpNorm_map_measure (μ := (frameVolume e).restrict j.target)
      (by rw [hmap]; exact hF.restrict) (hj.aemeasurable _), hmap]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

/-- The norms on sets which leave every point tend to zero. -/
theorem tendsto_eLpNorm_indicator {X V α : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {l : Filter α} [l.IsCountablyGenerated] {f : X → V} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hf : MemLp f p μ) {S : α → Set X} (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ x, ∀ᶠ n in l, x ∉ S n) :
    Tendsto (fun n => eLpNorm ((S n).indicator f) p μ) l (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr := ENNReal.toReal_pos hp0 hp'
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp']
  rw [show (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) from (ENNReal.zero_rpow_of_pos (by positivity)).symm]
  refine (ENNReal.continuous_rpow_const.tendsto 0).comp ?_
  rw [show (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂μ from lintegral_zero.symm]
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ p.toReal) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => ((hf.1.indicator (hS n)).enorm.pow_const _)
  · exact Eventually.of_forall fun n => ae_of_all _ fun x =>
      ENNReal.rpow_le_rpow (enorm_indicator_le_enorm_self f x) hr.le
  · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp' hf.2).ne
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [h x] with n hn
    simp [indicator_of_notMem hn, ENNReal.zero_rpow_of_pos hr]

/-- The square of the `L⁴` norm is the `L²` norm of the square. -/
theorem eLpNorm_norm_mul_self {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] (f : X → V) :
    eLpNorm (fun x => ‖f x‖ * ‖f x‖) 2 μ = eLpNorm f 4 μ ^ 2 := by
  have h := eLpNorm_norm_rpow (μ := μ) (p := 2) f (q := 2) two_pos
  norm_num at h
  simpa [pow_two, ← ENNReal.rpow_natCast] using h

/-- **The residual of a glued configuration.** -/
theorem eLpNorm_seibergWittenAt_glued_le {S : Set N}
    (hG : IsGlueing he he' u u' η η' j δ χ χ' S)
    {R : Configuration he} {d : Configuration he'} {c : Configuration he}
    (hc : IsGlued j χ' R d c)
    (hR : ∀ᵐ y ∂frameVolume e, χ' y ≠ 1 → seibergWittenAt he u η y (R.1 y) = 0)
    (hd : ∀ᵐ x ∂frameVolume e', x ∈ j.source → χ x ≠ 0 →
      seibergWittenAt he' u' η' x (R.1 (j x) + d.1 x) = 0) :
    eLpNorm (fun y => seibergWittenAt he u η y (c.1 y)) 2 (frameVolume e) ≤
      ENNReal.ofReal residualConstant *
        (ENNReal.ofReal δ * eLpNorm (S.indicator fun x => (d.1 x).1) 2 (frameVolume e') +
          2 * eLpNorm (S.indicator fun x => (d.1 x).1) 4 (frameVolume e') ^ 2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hj, h, hu, hdir, hη, hSm, hS⟩ := hG
  set g : N → C₇ := S.indicator fun x => (d.1 x).1
  set G : N → ℝ := fun x => δ * ‖g x‖ + 2 * (‖g x‖ * ‖g x‖)
  have hd' : ∀ᵐ y ∂frameVolume e, y ∈ j.target → χ' y ≠ 0 →
      seibergWittenAt he u η y (R.1 y + d.1 (j.symm y)) = 0 := by
    have h1 : ∀ᵐ x ∂((frameVolume e).restrict j.target).map j.symm, x ∈ j.source → χ x ≠ 0 →
        seibergWittenAt he' u' η' x (R.1 (j x) + d.1 x) = 0 := by
      have hmap := hj.symm.map_restrict
      simp only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] at hmap
      rw [hmap]
      exact ae_restrict_of_ae hd
    filter_upwards [(ae_restrict_iff' j.open_target.measurableSet).1
      (ae_of_ae_map (hj.symm.aemeasurable _) h1)] with y hy hyt hχ
    have hy' := hy hyt (j.map_target hyt) (by rwa [h.apply_symm hyt])
    rwa [seibergWittenAt_of_identification hj hu hdir (j.map_target hyt)
      (hη _ (j.map_target hyt)), j.right_inv hyt] at hy'
  have hpt : ∀ᵐ y ∂frameVolume e, ‖seibergWittenAt he u η y (c.1 y)‖ ≤
      residualConstant * ‖j.target.indicator (G ∘ j.symm) y‖ := by
    filter_upwards [hc, hR, hd'] with y hy hRy hdy
    rw [hy]
    by_cases hyt : y ∈ j.target
    · set x := j.symm y
      have hx : x ∈ j.source := j.map_target hyt
      have hχ : χ x = χ' y := h.apply_symm hyt
      have hdχ : ∀ i, frameDeriv e' i χ x = frameDeriv e i χ' y := fun i => by
        rw [h.frameDeriv_eq hj hx i, j.right_inv hyt]
      refine (norm_seibergWittenAt_cut_le he u η y (R.1 y) (d.1 x) (χ' y)
        (fun i => frameDeriv e i χ' y) (hdy hyt) hRy).trans
        (mul_le_mul_of_nonneg_left ?_ residualConstant_nonneg)
      refine le_trans ?_ (le_abs_self _)
      simp only [indicator_of_mem hyt, Function.comp_apply, G, g]
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        refine add_le_add (mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg h.nonneg).2
          fun i => h.abs_frameDeriv_le i y) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _))
        have h1 := abs_le.1 (h.abs_le y)
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · obtain ⟨hone, hzero⟩ := hS x hx hxS
        have h0 : (fun i => frameDeriv e i χ' y) = 0 := funext fun i => by
          rw [← hdχ i, hzero i]
          rfl
        rw [h0, indicator_of_notMem hxS, ← hχ, hone]
        simp
    · have h0 : χ' y = 0 := h.eq_zero' hyt
      have h0' : ∀ i, frameDeriv e i χ' y = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hyt (h.tsupport_subset' h')
      have hz : R.1 y + (χ' y • (d.1 (j.symm y)).1, fun i => χ' y • (d.1 (j.symm y)).2 i +
          frameDeriv e i χ' y • (d.1 (j.symm y)).1) = R.1 y := by
        simp [h0, h0', Prod.ext_iff, funext_iff]
      rw [hz, hRy (by rw [h0]; exact zero_ne_one), norm_zero]
      exact mul_nonneg residualConstant_nonneg (norm_nonneg _)
  have hdm : AEStronglyMeasurable (fun x => (d.1 x).1) (frameVolume e') :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable d.1)
  have hgm : AEStronglyMeasurable g (frameVolume e') := hdm.indicator hSm
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt 2).trans
    (mul_le_mul' le_rfl ((eLpNorm_indicator_comp_le hj.symm ?_).trans ?_))
  · exact ((hgm.norm.const_mul δ).add ((hgm.norm.mul hgm.norm).const_mul 2))
  refine (eLpNorm_add_le (hgm.norm.const_mul δ) ((hgm.norm.mul hgm.norm).const_mul 2)
    one_le_two).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_const_smul_le (c := δ) (f := fun x => ‖g x‖)).trans ?_
    rw [eLpNorm_norm, Real.enorm_eq_ofReal h.nonneg]
  · refine (eLpNorm_const_smul_le (c := (2 : ℝ)) (f := fun x => ‖g x‖ * ‖g x‖)).trans ?_
    rw [eLpNorm_norm_mul_self, Real.enorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat]

/-- **The residual of glued configurations tends to zero**: the cut-offs vary more and more
slowly and the sets where they are not `1` leave every point. -/
theorem tendsto_eLpNorm_seibergWittenAt_glued {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {u : α → (x : M) → TangentSpace I x}
    {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {j : α → OpenPartialHomeomorph N M} {δ : α → ℝ} {χ : α → N → ℝ} {χ' : α → M → ℝ}
    {S : α → Set N} (hG : ∀ n, IsGlueing (he n) he' (u n) u' (η n) η' (j n) (δ n) (χ n) (χ' n) (S n))
    {R : ∀ n, Configuration (he n)} {d : Configuration he'} {c : ∀ n, Configuration (he n)}
    (hc : ∀ n, IsGlued (j n) (χ' n) (R n) d (c n))
    (hR : ∀ n, ∀ᵐ y ∂frameVolume (e n),
      χ' n y ≠ 1 → seibergWittenAt (he n) (u n) (η n) y ((R n).1 y) = 0)
    (hd : ∀ n, ∀ᵐ x ∂frameVolume e', x ∈ (j n).source → χ n x ≠ 0 →
      seibergWittenAt he' u' η' x ((R n).1 (j n x) + d.1 x) = 0)
    (hd4 : MemLp (fun x => (d.1 x).1) 4 (frameVolume e')) (hδ : Tendsto δ l (𝓝 0))
    (hS : ∀ x, ∀ᶠ n in l, x ∉ S n) :
    Tendsto (fun n => eLpNorm (fun y => seibergWittenAt (he n) (u n) (η n) y ((c n).1 y)) 2
      (frameVolume (e n))) l (𝓝 0) := by
  set f : N → C₇ := fun x => (d.1 x).1
  have hd2 : MemLp f 2 (frameVolume e') :=
    (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇)).comp_memLp' (Lp.memLp d.1)
  have htail : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → MemLp f p (frameVolume e') →
      Tendsto (fun n => eLpNorm ((S n).indicator f) p (frameVolume e')) l (𝓝 0) :=
    fun {p} hp1 hp hf => tendsto_eLpNorm_indicator hp1 hp hf (fun n => (hG n).measurableSet) hS
  have h4 := ENNReal.Tendsto.pow (n := 2) (htail (by norm_num) (by simp) hd4)
  have h2 := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hδ) (Or.inr (by simp))
    (htail one_le_two ENNReal.ofNat_ne_top hd2) (Or.inr (by simp))
  have hsum := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal residualConstant)
    (h2.add (ENNReal.Tendsto.const_mul (a := 2) h4 (Or.inr (by simp)))) (Or.inr ENNReal.ofReal_ne_top)
  simp only [ENNReal.ofReal_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => eLpNorm_seibergWittenAt_glued_le (hG n) (hc n) (hR n) (hd n)

end SeibergWitten.Cylinder
