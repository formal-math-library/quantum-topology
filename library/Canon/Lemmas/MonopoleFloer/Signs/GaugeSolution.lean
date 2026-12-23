/-
Solutions of the gauge equation along a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugePaths
import Canon.Lemmas.MonopoleFloer.Signs.WeakLimits

/-!
# The gauge equation has solutions

Along a trajectory of the blow-up the gauge equation has a solution for every bounded right hand
side: a limit of infinitesimal gauge transformations which grows at most quadratically in square
mean.  If it is smooth, it is an infinitesimal gauge transformation.

## Main results

* `MonopoleFloer.exists_eq_gaugeVariation`: the limits.
* `MonopoleFloer.exists_isWeak_gauge`: the solutions.
-/

open scoped BoundedContinuousFunction Interval Manifold ContDiff Quaternion RealInnerProductSpace
  Topology
open Filter Set Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.InstantonKnot (HasSmoothCore IsOrderZero SolvesPath)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (norm_sq_eq_integral)
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

/-- This instance makes the search short. -/
private local instance normedSections : NormedAddCommGroup (FrameFields he SpinorPair) :=
  inferInstance

/-- This instance makes the search short. -/
private local instance innerSections : InnerProductSpace ℝ (FrameFields he SpinorPair) :=
  inferInstance

variable {K : ℝ → End ℝ (FrameFields he SpinorPair)}
  (hK : ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
    (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator (he := he) hn v))
  (hT : SolvableOperator (freeOperator (he := he) hn))
  {B : ℝ →ᵇ (Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))}
  (hB : IsOrderZero hT K B)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The triples of a smooth family of sections. -/
theorem exists_extendedPath {v : ℝ → FrameFields he SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t)) : ∃ w : ExtendedPath Y,
      (∀ t, ⇑(v t) = extendedSection (w t)) ∧
        FarTopology.InstantonClosed.IsSmoothFamily (fun t => (w t).1) ∧
          IsSmoothFamily fun t => (w t).2 := by
  have h1 (t : ℝ) : ⇑(v t) = extendedSection (extendedSection.symm ⇑(v t)) :=
    (extendedSection.apply_symm_apply _).symm
  exact ⟨_, h1, isSmoothFamily_extendedSection_iff.1 (by simpa only [← h1] using hv)⟩

include hu hu0 hq hγ hc hf hK hB in
/-- **Limits of variations by infinitesimal gauge transformations** are such variations. -/
theorem exists_eq_gaugeVariation {F : ℕ → ℝ → Y → ℝ}
    (hF : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F k p.1 p.2)
    {x z : ℕ → ℝ → FrameFields he SpinorPair}
    (hx : ∀ k t, ⇑(x k t) = extendedSection (gaugeVariation he u γ (F k) t))
    (hz : ∀ k t, ⇑(z k t) = extendedSection (F k t, 0)) {p : ℝ → FrameFields he SpinorPair}
    (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t))
    {P : ℝ → Completion (FrameFields he SpinorPair)} (hP : Continuous P) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) {c : ℝ → ℝ} (hcc : Continuous c)
    (h1 : ∀ k t, ‖x k t - p t‖ ≤ c t * a k)
    (h2 : ∀ k t, ‖(z k t : Completion (FrameFields he SpinorPair)) - P t‖ ≤ c t * a k) :
    ∃ F : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => F p.1 p.2) ∧
      ∀ t, ⇑(p t) = extendedSection (gaugeVariation he u γ F t) := by
  have hzs (k : ℕ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(z k t) := by
    simp only [hz]
    exact isSmoothFamily_extendedSection_iff.2 ⟨hF k, contMDiff_const, contMDiff_const⟩
  obtain ⟨w, hpw, hw1, hw2⟩ := exists_extendedPath hp
  have hJs := isSmoothFamily_extendedSection_iff (w := fun t => ((w t).1, -(w t).2)) |>.2
    ⟨hw1, hw2.1.neg, hw2.2.neg⟩
  let J (t : ℝ) : FrameFields he SpinorPair := .mk he _ (contMDiff_slice hJs t)
  have hJw (t : ℝ) : ⇑(J t) = extendedSection ((w t).1, -(w t).2) := rfl
  choose g hg hg' using fun k => exists_solvesPath_pathOperator hu hu0 (s := fun _ => 0) hK
    (hzs k) (hz k)
  simp only [pathOperator_function hu hu0 hq hγ hc hf] at hg'
  have hgc (k : ℕ) := continuous_coe_of_isSmoothFamily_of_solvesPath hu hu0 hB (hzs k) (hg k)
  have hJc := continuous_coe_of_isSmoothFamily hu hu0 (p := J) hJs
  have hJ (k : ℕ) (t : ℝ) : ‖(g k t : Completion (FrameFields he SpinorPair)) - J t‖ ≤
      c t * a k := by
    refine le_trans (le_of_eq ?_) (h1 k t)
    rw [← Completion.coe_sub, Completion.norm_coe]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, FrameFields.inner_def,
      FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h3 (v v' : Extended Y) : (v.1, -v.2) - (v'.1, -v'.2) = ((v - v').1, -(v - v').2) :=
      Prod.ext rfl ((neg_sub_neg _ _).trans (neg_sub _ _).symm)
    simp only [FrameFields.coe_sub, hg', hJw, hx, hpw, ← map_sub, inner_extendedSection, h3,
      Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inner_neg_neg, neg_mul_neg]
  have hPw : IsWeak toCompletion (-(toCompletion ∘ₗ freeOperator (he := he) hn)) B
      (fun t => (J t : Completion (FrameFields he SpinorPair))) P :=
    isWeak_of_le (fun k => hB.isWeak (hg k)) hgc hJc ha hcc h2 fun t =>
      ⟨∫ s in Ι 0 t, c s, fun k => by
        rw [← integral_mul_const]
        exact integral_mono ((hgc k).sub hJc).norm.integrableOn_uIoc
          (hcc.mul continuous_const).integrableOn_uIoc fun s => hJ k s⟩
  obtain ⟨r, hrs, hr1, hr2⟩ := exists_isSmoothFamily_of_isWeak hu hu0 hB (f := J) hJs hP hPw
  obtain ⟨W, hrW, hW1, hW2⟩ := exists_extendedPath hrs
  have hW0 (t : ℝ) : (W t).2 = 0 := by
    let s : FrameFields he SpinorPair := .mk he (extendedSection (0, (W t).2)) (contMDiff_slice
      (isSmoothFamily_extendedSection_iff (w := fun t => (0, (W t).2)) |>.2
        ⟨contMDiff_const, hW2⟩) t)
    have hs : ⇑s = extendedSection (0, (W t).2) := rfl
    have h3 : ⟪r t, s⟫ = 0 := by
      have h4 : Tendsto (fun k => ⟪(z k t : Completion (FrameFields he SpinorPair)), s⟫) atTop
          (𝓝 ⟪P t, (s : Completion (FrameFields he SpinorPair))⟫) :=
        (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun k => h2 k t) (by simpa using ha.const_mul (c t)))).inner tendsto_const_nhds
      have h5 (k : ℕ) : ⟪(z k t : Completion (FrameFields he SpinorPair)), s⟫ = 0 := by
        rw [Completion.inner_coe, FrameFields.inner_def]
        simp only [hz, hs, inner_extendedSection]
        simp
      rw [← Completion.inner_coe, hr2]
      simp only [h5] at h4
      exact tendsto_nhds_unique h4 tendsto_const_nhds
    have h4 : ⟪s, s⟫ = 0 := by
      rw [← h3, FrameFields.inner_def, FrameFields.inner_def]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hrW, hs, inner_extendedSection]
      simp
    have h5 : extendedSection (0, (W t).2) = 0 := by
      rw [← hs, inner_self_eq_zero.1 h4]
      rfl
    exact congrArg Prod.snd (extendedSection.map_eq_zero_iff.1 h5)
  have hrW' (t : ℝ) : ⇑(r t) = extendedSection ((W t).1, 0) := by rw [hrW, ← hW0 t]
  refine ⟨fun t => (W t).1, hW1, fun t => ?_⟩
  obtain ⟨g', h3, h4⟩ := exists_solvesPath_pathOperator hu hu0 (s := fun _ => 0) hK hrs hrW'
  have h5 := h4 t
  rw [h3.unique hr1, pathOperator_function hu hu0 hq hγ hc hf, hJw] at h5
  have h6 := extendedSection.injective h5
  rw [hpw]
  exact congrArg extendedSection (Prod.ext (congrArg (·.1) h6) (neg_injective (congrArg (·.2) h6)))

include hu hu0 hq hγ hc hf hK hB in
/-- **The gauge equation has a solution** which grows at most quadratically. -/
theorem exists_isWeak_gauge {C : ℝ} (hC : ∀ x, density γ x ≤ C)
    (hr : ∀ x : ℝ × Y, (γ x.1).radius ^ 2 * density γ x ≤ C) {h : ℝ × Y → ℝ}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ h) (hhC : ∀ x, |h x| ≤ C)
    {f : ℝ → FrameFields he SpinorPair}
    (hfh : ∀ t, ⇑(f t) = extendedSection ((fun y => h (t, y)), 0)) :
    ∃ x : ℝ → Completion (FrameFields he SpinorPair), Continuous x ∧
      (∃ A, ∀ t, ‖x t‖ ≤ A * (1 + t ^ 2)) ∧
      IsWeak toCompletion (-(toCompletion ∘ₗ freeOperator (he := he) hn)) B
        (fun t => (f t : Completion (FrameFields he SpinorPair))) x ∧
      ∀ p : ℝ → FrameFields he SpinorPair,
        FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(p t)) →
        (∀ t, (p t : Completion (FrameFields he SpinorPair)) = x t) → ∃ F : ℝ → Y → ℝ,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => F p.1 p.2) ∧
            ∀ t, ⇑(p t) = extendedSection (gaugeVariation he u γ F t) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  set m : ℝ × Y → ℝ := fun x => (γ x.1).radius ^ 2 * density γ x with hmdef
  have hp := contMDiff_density hγ
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m :=
    ((hγ.2.pow 2).contMDiff.comp contMDiff_fst).mul hp
  have hp0 (x : ℝ × Y) : 0 ≤ density γ x := sq_nonneg _
  obtain ⟨η, hη, A, hA⟩ := exists_mul_norm_le_gauge hu hu0 hq hγ hc hf hK hT hB hC
  obtain ⟨ρ, hρ, hρ', hρ0, hρ1, hρ2, hρi⟩ := exists_slow_weight hη
  obtain ⟨τ, hτ⟩ := exists_weightedGauge he hm hp hρ.continuous
  have hd : DenseRange τ := denseRange_weightedGauge he hm hp
    (fun x => ⟨mul_nonneg (sq_nonneg _) (hp0 x), hr x⟩) (fun x => ⟨hp0 x, hC x⟩)
      (fun t => (hc t).2.2) hρ.continuous hρ0 hρ1 hτ
  obtain ⟨X, Z, hXZ⟩ := exists_gaugeSections (he := he) hu hu0 hγ
  -- the bounds at each time
  have hτn (F : testFunctions Y) : ‖τ F‖ ^ 2 =
      ∫ x, (ρ x.1 * gaugeOperator he m (density γ) F.1 x) ^ 2 ∂frameVolume (cylinderFrame e) := by
    rw [norm_sq_eq_integral (hτ F)]
    simp only [Real.norm_eq_abs, sq_abs]
  obtain ⟨A', hA'0, hA'⟩ : ∃ A' : ℝ, 0 < A' ∧ A ≤ A' ^ 2 :=
    ⟨|A| + 1, by positivity, by nlinarith [le_abs_self A, abs_nonneg A]⟩
  set c : ℝ → ℝ := fun t => A' * (ρ t)⁻¹ with hcdef
  have hcc : Continuous c := continuous_const.mul (hρ.continuous.inv₀ fun t => (hρ0 t).ne')
  have hc0 (t : ℝ) : 0 < c t := mul_pos hA'0 (inv_pos.2 (hρ0 t))
  have hb {t a b : ℝ} (ha : 0 ≤ a) (hab : (ρ t * b) ^ 2 ≤ A * a ^ 2) : b ≤ c t * a := by
    have h1 : (ρ t * b) ^ 2 ≤ (A' * a) ^ 2 := by
      rw [mul_pow A']
      exact hab.trans (mul_le_mul_of_nonneg_right hA' (sq_nonneg a))
    have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
    rw [hcdef, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (hρ0 t), mul_comm b]
    exact h2
  have hbX (F : testFunctions Y) (t : ℝ) : ‖X F t‖ ≤ c t * ‖τ F‖ ∧ ‖Z F t‖ ≤ c t * ‖τ F‖ := by
    have h1 := hA hρ hρ' F.1 F.2 (x := X F) (z := Z F) (hXZ F).1.2 (hXZ F).2.2 t
    rw [← hτn] at h1
    exact ⟨hb (norm_nonneg _) h1.1, hb (norm_nonneg _) h1.2⟩
  -- the limits
  have hz : MemLp (fun x => -(ρ x.1 * h x)) 2 (frameVolume (cylinderFrame e)) := by
    have := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
    have := (𝓡 3).secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
    have h1 : Continuous fun x : ℝ × Y => -(ρ x.1 * h x) :=
      ((hρ.continuous.comp continuous_fst).mul hh.continuous).neg
    have h2 := (hρ2.comp_fst (frameVolume e)).const_mul (C ^ 2)
    rw [← frameVolume_cylinderFrame he] at h2
    refine (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2
      (h2.mono' (h1.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), neg_sq, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hhC x)).1 (abs_le.1 (hhC x)).2)
      (sq_nonneg _)
  set z := hz.toLp
  obtain ⟨x, hx, hx1, hx2⟩ := exists_limit_path hd (X := X)
    (fun F => continuous_coe_of_isSmoothFamily hu hu0 (hXZ F).1.1) hcc hc0 (fun F t =>
      (hbX F t).1) z
  obtain ⟨P, hP, -, hP2⟩ := exists_limit_path hd (X := Z)
    (fun F => continuous_coe_of_isSmoothFamily hu hu0 (hXZ F).2.1) hcc hc0 (fun F t =>
      (hbX F t).2) z
  obtain ⟨F, hF⟩ : ∃ F : ℕ → testFunctions Y, Tendsto (fun k => ‖τ (F k) - z‖) atTop (𝓝 0) := by
    obtain ⟨y, hy, hyz⟩ := mem_closure_iff_seq_limit.1 (hd z)
    choose F hF using hy
    obtain rfl : (fun k => τ (F k)) = y := funext hF
    exact ⟨F, tendsto_iff_norm_sub_tendsto_zero.1 hyz⟩
  refine ⟨x, hx, ⟨A' * (1 + η ^ 2) * ‖z‖, fun t => (hx1 t).trans ?_⟩, ?_, fun p hps hpx => ?_⟩
  · have h1 : 1 + (η * t) ^ 2 ≤ (1 + η ^ 2) * (1 + t ^ 2) := by nlinarith [sq_nonneg η, sq_nonneg t]
    simp only [hcdef, hρi]
    have h2 : 0 ≤ A' * ‖z‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  · choose fk hfk hfk' using fun k => exists_solvesPath_pathOperator hu hu0 (s := fun _ => 0) hK
      (hXZ (F k)).1.1 (hXZ (F k)).1.2
    simp only [fun k => pathOperator_gaugeVariation (F := fun t y => (F k).1 (t, y)) hu hu0 hq hγ
      (F k).2.1 hc hf] at hfk'
    have hfkc (k : ℕ) := continuous_coe_of_isSmoothFamily_of_solvesPath hu hu0 hB (hXZ (F k)).1.1
      (hfk k)
    have hfc := continuous_coe_of_isSmoothFamily hu hu0 (p := f) (by
      simp only [hfh]
      exact isSmoothFamily_extendedSection_iff.2 ⟨hh, contMDiff_const, contMDiff_const⟩)
    refine isWeak_of_le (fun k => hB.isWeak (hfk k)) hfkc hfc hF hcc (fun k t => hx2 (F k) t)
      fun t => ?_
    obtain ⟨D, hD⟩ := exists_integral_uIoc_le hρ.continuous hρ0 t
    refine ⟨D, fun k => ?_⟩
    set R : ℝ × Y → ℝ := fun x =>
      ρ x.1 * gaugeOperator he m (density γ) (F k).1 x + ρ x.1 * h x with hRdef
    have hR : (τ (F k) - z : Lp ℝ 2 (frameVolume (cylinderFrame e)))
        =ᵐ[frameVolume (cylinderFrame e)] R := by
      filter_upwards [Lp.coeFn_sub (τ (F k)) z, hτ (F k), hz.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, sub_neg_eq_add]
    have hRn := norm_sq_eq_integral hR
    simp only [Real.norm_eq_abs, sq_abs] at hRn
    have hRi : Integrable (fun x => R x ^ 2) (frameVolume (cylinderFrame e)) :=
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).1 (Lp.memLp (τ (F k) - z))).congr
        (hR.mono fun x hx => congrArg (· ^ 2) hx)
    obtain ⟨i1, h1⟩ := integral_cylinderFrame he hRi
    have h2 (s : ℝ) : ∫ y, R (s, y) ^ 2 ∂frameVolume e =
        (ρ s * ‖(fk k s : Completion (FrameFields he SpinorPair)) - f s‖) ^ 2 := by
      rw [← Completion.coe_sub, Completion.norm_coe, mul_pow, ← real_inner_self_eq_norm_sq,
        FrameFields.inner_def, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [FrameFields.coe_sub, hfk', hfh, ← map_sub, inner_extendedSection, hRdef]
      simp
      ring
    simp only [h2] at i1 h1
    exact hD ((hfkc k).sub hfc).norm i1 (norm_nonneg _) (h1.trans hRn.symm).le
  · exact exists_eq_gaugeVariation hu hu0 hq hγ hc hf hK hT hB (F := fun k t y => (F k).1 (t, y))
      (fun k => (F k).2.1) (fun k => (hXZ (F k)).1.2) (fun k => (hXZ (F k)).2.2) hps hP hF hcc
        (fun k t => by
          rw [← Completion.norm_coe, Completion.coe_sub, hpx]
          exact hx2 (F k) t) fun k t => hP2 (F k) t

end MonopoleFloer
