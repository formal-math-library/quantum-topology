/-
The equation `∂̄u = σ` on a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DbarLocal
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DbarRange

/-!
# Solving `∂̄u = σ` on a compact Riemann surface

A smooth form `σ` of type `(0, 1)` is `∂̄` of a function exactly when it pairs to zero with every
holomorphic form. If `∂̄uₙ → σ` in energy then by the energy identity `∂uₙ` is Cauchy, so on small
discs `uₙ` less constants converges to solutions. On two discs which meet the differences of the
constants converge, so after one normalisation for each class of linked discs the solutions agree.

## Main results

* `exists_dbar_eq_iff`.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter Metric RiemannSurface
open scoped Topology ContDiff ComplexConjugate Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Where two local limits meet the constants differ in the limit by the difference of the
limits. -/
private theorem exists_tendsto_sub {u : ℕ → X → ℂ} (hu : ∀ n, IsSmoothFunction (u n))
    (e e' : atlas ℂ X) {B B' : Set ℂ} (hB : IsOpen B) (hB' : IsOpen B')
    {a a' : ℕ → ℂ} {g g' : ℂ → ℂ} (hg : ContinuousOn g B) (hg' : ContinuousOn g' B')
    (hi : ∀ n, IntegrableOn (fun z => u n (e.1.symm z) - a n - g z) B)
    (hi' : ∀ n, IntegrableOn (fun z => u n (e'.1.symm z) - a' n - g' z) B')
    (hl : Tendsto (fun n => ∫ z in B, ‖u n (e.1.symm z) - a n - g z‖) atTop (𝓝 0))
    (hl' : Tendsto (fun n => ∫ z in B', ‖u n (e'.1.symm z) - a' n - g' z‖) atTop (𝓝 0))
    {x : X} (hx : x ∈ e.1.source) (hx' : x ∈ e'.1.source) (hxB : e.1 x ∈ B) (hxB' : e'.1 x ∈ B') :
    ∃ d, Tendsto (fun n => a n - a' n) atTop (𝓝 d) ∧ g' (e'.1 x) = g (e.1 x) + d := by
  set w := e.1.symm.trans e'.1 with hw
  set z₀ := e.1 x with hz₀
  have hz₀s : z₀ ∈ w.source := by simp [w, z₀, e.1.left_inv hx, e.1.map_source hx, hx']
  have hwz₀ : w z₀ = e'.1 x := by simp [w, z₀, e.1.left_inv hx]
  have hW : IsOpen (B ∩ (w.source ∩ w ⁻¹' B')) := hB.inter (w.isOpen_inter_preimage hB')
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hW.mem_nhds ⟨hxB, hz₀s, by rwa [mem_preimage, hwz₀]⟩)
  set D := closedBall z₀ δ with hD
  have hDB : D ⊆ B := fun z hz => (hδW hz).1
  have hDs : D ⊆ w.source := fun z hz => (hδW hz).2.1
  have hwd : ∀ z ∈ w.source, DifferentiableAt ℂ w z := fun z hz =>
    differentiableAt_transition e' e hz
  have hpos : 0 < volume.real D :=
    ENNReal.toReal_pos ((measure_closedBall_pos volume z₀ hδ).ne')
      (isCompact_closedBall z₀ δ).measure_ne_top
  set h : ℂ → ℂ := fun z => g' (w z) - g z with hh
  have hhc : ContinuousOn h D :=
    (hg'.comp (w.continuousOn.mono hDs) fun z hz => (hδW hz).2.2).sub (hg.mono hDB)
  have hdc : ContinuousOn (fun z => normSq (deriv w z)) D :=
    continuous_normSq.comp_continuousOn
      (((differentiableOn_transition e' e).deriv w.open_source).continuousOn.mono hDs)
  obtain ⟨y, hy, hymin⟩ :=
    (isCompact_closedBall z₀ δ).exists_isMinOn ⟨z₀, mem_closedBall_self hδ.le⟩ hdc
  have hm : 0 < normSq (deriv w y) :=
    normSq_pos.2 (deriv_transition_ne_zero e' e (hDs hy))
  have himg : w '' D ⊆ B' := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hδW hz).2.2
  have hsmall : Tendsto (fun n => ∫ z in D, ‖h z - (a n - a' n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_)
      (by simpa using hl.add (hl'.const_mul (normSq (deriv w y))⁻¹))
    set q : ℂ → ℂ := fun z => u n (e'.1.symm z) - a' n - g' z with hq
    have hqi : IntegrableOn (fun z => ‖q z‖) (w '' D) := ((hi' n).mono_set himg).norm
    have hci : IntegrableOn (fun z => ‖q (w z)‖) D := by
      refine (ContinuousOn.norm ?_).integrableOn_compact (isCompact_closedBall z₀ δ)
      exact ((((hu n).continuous.comp_continuousOn e'.1.continuousOn_symm).comp
        (w.continuousOn.mono hDs) fun z hz => (w.map_source (hDs hz)).1).sub continuousOn_const).sub
        (hg'.comp (w.continuousOn.mono hDs) fun z hz => (hδW hz).2.2)
    have hwf : ∀ z ∈ D, HasFDerivWithinAt w (fderiv ℝ w z) D z := fun z hz =>
      ((hwd z (hDs hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    have hdet : ∀ z ∈ D, |(fderiv ℝ w z).det| = normSq (deriv w z) := fun z hz => by
      rw [det_fderiv, (wirtinger_of_differentiableAt (hwd z (hDs hz))).1,
        (wirtinger_of_differentiableAt (hwd z (hDs hz))).2, map_zero, sub_zero,
        abs_of_nonneg (normSq_nonneg _)]
    have hq' : ∫ z in D, ‖q (w z)‖ ≤
        (normSq (deriv w y))⁻¹ * ∫ z in B', ‖q z‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm, ← integral_const_mul]
      refine le_trans ?_ (setIntegral_mono_set (hi' n).norm (ae_of_all _ fun z => norm_nonneg _)
        himg.eventuallyLE)
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall hwf
        (w.injOn.mono hDs)]
      refine setIntegral_mono_on (hci.const_mul _)
        ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_closedBall
          hwf (w.injOn.mono hDs) _).1 hqi) measurableSet_closedBall fun z hz => ?_
      rw [hdet z hz, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hymin hz) (norm_nonneg _)
    refine le_trans ?_ (add_le_add
      (setIntegral_mono_set (hi n).norm (ae_of_all _ fun z => norm_nonneg _) hDB.eventuallyLE) hq')
    rw [← integral_add ((hi n).mono_set hDB).norm hci]
    refine setIntegral_mono_on
      ((hhc.sub continuousOn_const).norm.integrableOn_compact (isCompact_closedBall z₀ δ))
      (((hi n).mono_set hDB).norm.add hci) measurableSet_closedBall fun z hz => ?_
    rw [show h z - (a n - a' n) = (u n (e.1.symm z) - a n - g z) - q (w z) by
      simp only [h, q, w, symm_transition e' e (hDs hz)]
      ring]
    exact norm_sub_le _ _
  have hhi : IntegrableOn h D := hhc.integrableOn_compact (isCompact_closedBall z₀ δ)
  set d := (volume.real D)⁻¹ • ∫ z in D, h z with hd
  have hlim : Tendsto (fun n => a n - a' n) atTop (𝓝 d) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hsmall.const_mul (volume.real D)⁻¹))
    have he : a n - a' n - d = (volume.real D)⁻¹ • ∫ z in D, (a n - a' n - h z) := by
      rw [integral_sub
        (integrableOn_const (C := a n - a' n) (isCompact_closedBall z₀ δ).measure_ne_top) hhi,
        setIntegral_const, smul_sub, inv_smul_smul₀ hpos.ne']
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
      (inv_nonneg.2 hpos.le)
    simp only [norm_sub_rev]
  refine ⟨d, hlim, ?_⟩
  have hz : ∫ z in D, ‖h z - d‖ = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n =>
      (∫ z in D, ‖h z - (a n - a' n)‖) + volume.real D * ‖a n - a' n - d‖) ?_ fun n => ?_)
      (integral_nonneg fun z => norm_nonneg _)
    · simpa using hsmall.add ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul (volume.real D))
    · have hc : ∀ k : ℂ, IntegrableOn (fun z => ‖h z - k‖) D := fun k =>
        (hhc.sub continuousOn_const).norm.integrableOn_compact (isCompact_closedBall z₀ δ)
      rw [show volume.real D * ‖a n - a' n - d‖ = ∫ _z in D, ‖a n - a' n - d‖ by
          rw [setIntegral_const, smul_eq_mul],
        ← integral_add (hc _) (integrableOn_const (isCompact_closedBall z₀ δ).measure_ne_top)]
      exact setIntegral_mono_on (hc d)
        ((hc _).add (integrableOn_const (isCompact_closedBall z₀ δ).measure_ne_top))
        measurableSet_closedBall fun z _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => norm_nonneg _)
    ((hhc.sub continuousOn_const).norm.integrableOn_compact (isCompact_closedBall z₀ δ))).1 hz
  have heq := Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℝ))
    (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae) isOpen_ball
    ((hhc.sub continuousOn_const).norm.mono ball_subset_closedBall) continuousOn_const
    (mem_ball_self hδ)
  have := sub_eq_zero.1 (norm_eq_zero.1 heq)
  simp only [h, hwz₀] at this
  linear_combination this

variable [CompactSpace X]

/-- **The equation `∂̄u = σ`.** A smooth form of type `(0, 1)` on a compact surface is `∂̄` of a
function exactly when it pairs to zero with the holomorphic forms. -/
theorem exists_dbar_eq_iff {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X) :
    (∃ u, IsSmoothFunction u ∧ dbar u = σ) ↔
      ∀ θ ∈ holomorphicOneForms X, formPairing σ θ = 0 := by
  classical
  refine ⟨fun ⟨u, hu, he⟩ θ hθ => he ▸ formPairing_dbar_eq_zero hu hθ, fun hperp => ?_⟩
  obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_formEnergy hσ hperp
  have hex : ∀ x : X, ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt ℂ x x) (4 * r) ⊆ (chartAt ℂ x).target := fun x => by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
    exact ⟨ε / 4, by linarith, by rwa [show 4 * (ε / 4) = ε by ring]⟩
  choose r hr hrsub using hex
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover
    (fun x => (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x))
    fun x => ((chartAt ℂ x).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ x, mem_ball_self (hr x)⟩
  let c : s → atlas ℂ X := fun j => ⟨chartAt ℂ j.1, chart_mem_atlas ℂ j.1⟩
  have hcov : ∀ x, ∃ j : s,
      x ∈ (c j).1.source ∧ (c j).1 x ∈ ball (chartAt ℂ j.1 j.1) (r j.1) := fun x => by
    have hx : x ∈ ⋃ y ∈ s, (chartAt ℂ y).source ∩ chartAt ℂ y ⁻¹' ball (chartAt ℂ y y) (r y) := by
      rw [hs]; trivial
    obtain ⟨y, hy, h1, h2⟩ := mem_iUnion₂.1 hx
    exact ⟨⟨y, hy⟩, h1, h2⟩
  -- the local limits
  have hS : ∀ j : s, closedBall (chartAt ℂ j.1 j.1) (2 * r j.1) ⊆ (c j).1.target := fun j =>
    (closedBall_subset_closedBall (by linarith [hr j.1])).trans (hrsub j.1)
  have hE : Tendsto (fun n => Real.sqrt (formEnergy (dbar (u n) - σ))) atTop (𝓝 0) := by
    simpa using hlim.sqrt
  have hloc : ∀ j : s, ∃ (a : ℕ → ℂ) (g : ℂ → ℂ),
      ContDiffOn ℝ ∞ g (ball (chartAt ℂ j.1 j.1) (r j.1)) ∧
      IntegrableOn g (ball (chartAt ℂ j.1 j.1) (r j.1)) ∧
      (∀ z ∈ ball (chartAt ℂ j.1 j.1) (r j.1), wirtingerBar g z = σ (c j) z) ∧
      Tendsto (fun n => ∫ z in ball (chartAt ℂ j.1 j.1) (r j.1),
        ‖u n ((c j).1.symm z) - a n - g z‖) atTop (𝓝 0) := by
    intro j
    set S := closedBall (chartAt ℂ j.1 j.1) (2 * r j.1)
    have hSc : IsCompact S := isCompact_closedBall _ _
    refine exists_limit_of_tendsto_wirtingerBar (c j).1.open_target (hr j.1) (hrsub j.1)
      (hσ (c j) (c j)).1 (f := fun n => u n ∘ (c j).1.symm) (fun n => hu n (c j)) ?_ ?_
    · refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_)
        (by simpa using hE.const_mul (Real.sqrt (volume.real S)))
      refine le_trans (le_of_eq (setIntegral_congr_fun hSc.measurableSet fun z hz => ?_))
        (setIntegral_norm_le_sqrt_formEnergy (isDensity_normSq_of_mem
          (sub_mem (dbar_mem (hu n)) hσ)) (c j)
          ((sub_mem (dbar_mem (hu n)) hσ) (c j) (c j)).1.continuousOn hSc (hS j))
      simp [dbar, indicator_of_mem (hS j hz)]
    · have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
        rw [← prod_atTop_atTop_eq]; exact tendsto_fst
      have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
        rw [← prod_atTop_atTop_eq]; exact tendsto_snd
      refine squeeze_zero (fun p => integral_nonneg fun z => norm_nonneg _) (fun p => ?_)
        (by simpa using (((((hlim.comp hfst).const_mul 2).add
          ((hlim.comp hsnd).const_mul 2)).sqrt).const_mul (Real.sqrt (volume.real S))))
      have hn : IsSmoothFunction fun x => (-1) * u p.2 x :=
        (isSmoothFunction_const (X := X) (-1)).mul (hu p.2)
      set d : X → ℂ := u p.1 + fun x => (-1) * u p.2 x with hd
      have hds : IsSmoothFunction d := (hu p.1).add hn
      have hdel : del d = del (u p.1) - del (u p.2) := by
        rw [hd, (dbar_add (hu p.1) hn).2, (dbar_const_mul (-1) (hu p.2)).2, neg_one_smul,
          sub_eq_add_neg]
      have hbar : dbar d = (dbar (u p.1) - σ) - (dbar (u p.2) - σ) := by
        rw [hd, (dbar_add (hu p.1) hn).1, (dbar_const_mul (-1) (hu p.2)).1, neg_one_smul]
        abel
      have hen : formEnergy (del d) ≤
          2 * formEnergy (dbar (u p.1) - σ) + 2 * formEnergy (dbar (u p.2) - σ) := by
        rw [show formEnergy (del d) = formEnergy (dbar d) from
          congrArg Complex.re (integralForm_normSq_del_eq hds), hbar]
        exact formEnergy_sub_le (sub_mem (dbar_mem (hu p.1)) hσ) (sub_mem (dbar_mem (hu p.2)) hσ)
      refine le_trans (le_of_eq (setIntegral_congr_fun hSc.measurableSet fun z hz => ?_))
        ((setIntegral_norm_le_sqrt_formEnergy (τ := del d) (isDensity_normSq hds).1 (c j)
          (((contDiffOn_wirtinger (c j).1.open_target (hds (c j))).1.continuousOn).congr
            fun z hz => indicator_of_mem hz _) hSc (hS j)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hen) (Real.sqrt_nonneg _)))
      rw [hdel]
      simp [del, indicator_of_mem (hS j hz)]
  choose a g hg hgi hgσ hag using hloc
  have hint : ∀ (j : s) (n : ℕ), IntegrableOn (fun z => u n ((c j).1.symm z) - a j n - g j z)
      (ball (chartAt ℂ j.1 j.1) (r j.1)) := fun j n => by
    exact (IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      (isCompact_closedBall _ (2 * r j.1)) ((((hu n) (c j)).continuousOn.mono (hS j)).sub
        continuousOn_const)) (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith [hr j.1])))).sub (hgi j)
  have hmeet : ∀ (j k : s) (x : X), x ∈ (c j).1.source →
      (c j).1 x ∈ ball (chartAt ℂ j.1 j.1) (r j.1) → x ∈ (c k).1.source →
      (c k).1 x ∈ ball (chartAt ℂ k.1 k.1) (r k.1) →
      ∃ d, Tendsto (fun n => a j n - a k n) atTop (𝓝 d) ∧
        g k ((c k).1 x) = g j ((c j).1 x) + d := fun j k x h1 h2 h3 h4 =>
    exists_tendsto_sub hu (c j) (c k) isOpen_ball isOpen_ball (hg j).continuousOn
      (hg k).continuousOn (hint j) (hint k) (hag j) (hag k) h1 h3 h2 h4
  -- one normalisation for each class of linked discs
  let R : Setoid s :=
    { r := fun j k => ∃ d, Tendsto (fun n => a j n - a k n) atTop (𝓝 d)
      iseqv := ⟨fun j => ⟨0, by simp⟩,
        fun ⟨d, hd⟩ => ⟨-d, by simpa using hd.neg⟩,
        fun ⟨d, hd⟩ ⟨d', hd'⟩ => ⟨d + d', by simpa using hd.add hd'⟩⟩ }
  let root : s → s := fun j => (Quotient.mk R j).out
  have hroot : ∀ j, ∃ d, Tendsto (fun n => a j n - a (root j) n) atTop (𝓝 d) := fun j =>
    Quotient.exact (Quotient.out_eq (Quotient.mk R j)).symm
  choose η hη using hroot
  have hagree : ∀ (j k : s) (x : X), x ∈ (c j).1.source →
      (c j).1 x ∈ ball (chartAt ℂ j.1 j.1) (r j.1) → x ∈ (c k).1.source →
      (c k).1 x ∈ ball (chartAt ℂ k.1 k.1) (r k.1) →
      g j ((c j).1 x) + η j = g k ((c k).1 x) + η k := fun j k x h1 h2 h3 h4 => by
    obtain ⟨d, hd, hgd⟩ := hmeet j k x h1 h2 h3 h4
    have hr' : root j = root k :=
      congrArg Quotient.out (Quotient.sound (s := R) (show R.r j k from ⟨d, hd⟩))
    have h := tendsto_nhds_unique ((hη j).sub (hη k))
      (hd.congr fun n => by rw [hr']; ring)
    rw [hgd]
    linear_combination h
  choose i hi hi' using hcov
  set U : X → ℂ := fun x => g (i x) ((c (i x)).1 x) + η (i x) with hU
  have hnear : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      U ∘ e.1.symm =ᶠ[𝓝 z] (fun y => g (i (e.1.symm z)) y + η (i (e.1.symm z))) ∘
        (e.1.symm.trans (c (i (e.1.symm z))).1) := fun e z hz => by
    set j := i (e.1.symm z)
    have h1 := (e.1.continuousAt_symm hz).preimage_mem_nhds
      (((c j).1.isOpen_inter_preimage (isOpen_ball (x := chartAt ℂ j.1 j.1) (ε := r j.1))).mem_nhds
        ⟨hi _, hi' _⟩)
    filter_upwards [h1] with y hy
    simp only [Function.comp_apply, U, OpenPartialHomeomorph.coe_trans]
    exact hagree _ _ _ (hi _) (hi' _) hy.1 hy.2
  have hmem : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      z ∈ (e.1.symm.trans (c (i (e.1.symm z))).1).source ∧
        (e.1.symm.trans (c (i (e.1.symm z))).1) z ∈
          ball (chartAt ℂ (i (e.1.symm z)).1 (i (e.1.symm z)).1) (r (i (e.1.symm z)).1) :=
    fun e z hz => ⟨⟨hz, hi _⟩, hi' _⟩
  refine ⟨U, fun e z hz => ?_, funext fun e => funext fun z => ?_⟩
  · obtain ⟨h1, h2⟩ := hmem e z hz
    set w := e.1.symm.trans (c (i (e.1.symm z))).1
    refine ContDiffAt.contDiffWithinAt ?_
    exact ((((hg _).contDiffAt (isOpen_ball.mem_nhds h2)).add contDiffAt_const).comp z
      ((((differentiableOn_transition _ e).contDiffOn w.open_source).contDiffAt
        (w.open_source.mem_nhds h1)).restrict_scalars ℝ)).congr_of_eventuallyEq (hnear e z hz)
  · by_cases hz : z ∈ e.1.target
    · obtain ⟨h1, h2⟩ := hmem e z hz
      set j := i (e.1.symm z)
      have hgd : DifferentiableAt ℝ (g j) ((e.1.symm.trans (c j).1) z) :=
        ((hg j).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds h2)
      rw [dbar, indicator_of_mem hz, (wirtinger_congr (hnear e z hz)).2,
        (wirtinger_comp_holomorphic (u := fun y => g j y + η j)
          (hgd.add (differentiableAt_const (η j)))
          (differentiableAt_transition (c j) e h1)).2,
        (wirtinger_add (f := g j) (g := fun _ => η j) hgd (differentiableAt_const (η j))).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (η j))).2, add_zero,
        hgσ j _ h2, (hσ (c j) e).2.2 z h1]
    · rw [dbar, indicator_of_notMem hz, (hσ e e).2.1 hz, Pi.zero_apply]

end

end StableMappingClass.Moduli
