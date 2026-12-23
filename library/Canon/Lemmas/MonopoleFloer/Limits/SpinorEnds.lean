/-
The unit spinor at the ends of a line on the blow-up.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Eigenvector
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.BlownUp.OrderRadius
import Canon.Lemmas.MonopoleFloer.Limits.Ends
import Canon.Lemmas.MonopoleFloer.Limits.Rate
import Canon.Lemmas.MonopoleFloer.Limits.RestPoints

/-!
# The unit spinor at the ends of a line

A line on the blow-up with bounded rates lies over a line which converges exponentially at both
ends.  If the limit there has a spinor, then the unit spinor converges to its multiple.  If the
limit is reducible, then the unit spinor solves the equation of the quadratic form of the Dirac
operator at the limit, up to an error which decays exponentially, and converges to an eigenvector.

## Main results

* `MonopoleFloer.IsLineOver.exists_tendsto_sub_of_exp`: the unit spinor near a reducible pair.
* `MonopoleFloer.IsLineOver.exists_tendsto_sub`: the unit spinor near other pairs.
* `MonopoleFloer.IsRatedLine.exists_tendsto_embed_zero`: **the line converges** in order zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A family that moves no more than another one converges with it. -/
private theorem exists_tendsto_of_dist_le {X Z α : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] [CompleteSpace Z] {l : Filter α} [l.NeBot] {f : α → X} {g : α → Z} {x : X}
    (h : Tendsto f l (𝓝 x)) (hg : ∀ s t, dist (g s) (g t) ≤ dist (f s) (f t)) :
    ∃ z, Tendsto g l (𝓝 z) := by
  refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨‹_›,
    tendsto_uniformity_iff_dist_tendsto_zero.2 ?_⟩)
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => hg p.1 p.2)
    (tendsto_uniformity_iff_dist_tendsto_zero.1 (cauchy_map_iff.1 h.cauchy_map).2)

/-- The part of an error along a unit vector does not change the equation. -/
private theorem sub_inner_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H} (hφ : ‖φ‖ = 1) (ψ η : H) :
    ⟪φ, ψ + (η - ⟪φ, η⟫ • φ)⟫ • φ - (ψ + (η - ⟪φ, η⟫ • φ)) = ⟪φ, ψ + η⟫ • φ - (ψ + η) := by
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ,
    inner_add_right]
  module

/-- An error without its part along a unit vector. -/
private theorem norm_sub_inner_smul_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H} (hφ : ‖φ‖ = 1) (η : H) : ‖η - ⟪φ, η⟫ • φ‖ ≤ ‖η‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hφ, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_comm φ η]
  nlinarith [sq_nonneg ⟪φ, η⟫]

/-- **Paths of unit vectors converge**, forwards or backwards in time. -/
private theorem exists_tendsto_unit {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {φ ψ E : ℝ → H} (hE : Continuous E)
    (hψ : Differentiable ℝ ψ) (hφψ : ∀ t, IsDiagonal b lam (φ t) (ψ t)) (hφ : ∀ t, ‖φ t‖ = 1)
    (h : ∀ t, HasDerivAt φ (⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)) t) {ς : ℝ} (hς : |ς| = 1)
    {C δ L : ℝ} (hδ : 0 < δ) (hEt : ∀ t, 0 ≤ t → ‖E (ς * t)‖ ≤ C * Real.exp (-δ * t))
    (hL : ∀ t, 0 ≤ t → |⟪φ (ς * t), ψ (ς * t)⟫| ≤ L) :
    ∃ x, Tendsto (fun t => φ (ς * t)) atTop (𝓝 x) := by
  obtain ⟨x, -, -, -, hx, -⟩ := SemilinearFlow.exists_tendsto_eigenvector (b := b)
    (lam := fun k => ς * lam k) (φ := fun t => φ (ς * t)) (ψ := fun t => ς • ψ (ς * t))
    (E := fun t => ς • E (ς * t)) (by simpa only [abs_mul, hς, one_mul] using hfin)
    ((hE.comp (continuous_const_mul ς)).const_smul ς)
    ((hψ.comp (differentiable_id.const_mul ς)).const_smul ς)
    (fun t k => by rw [real_inner_smul_right, hφψ, mul_assoc]) (fun t => hφ _)
    (fun t => ((h (ς * t)).scomp t ((hasDerivAt_id t).const_mul ς)).congr_deriv (by
      rw [← smul_add, real_inner_smul_right, mul_one, mul_smul, ← smul_sub])) hδ (C := C)
    (fun t ht => by
      rw [norm_smul, Real.norm_eq_abs, hς, one_mul]
      exact hEt t ht) (L := -L) fun t ht => by
      refine (abs_le.1 ?_).1
      rw [real_inner_smul_right, abs_mul, hς, one_mul]
      exact hL t ht
  exact ⟨x, hx⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q)

include hu hu0 hq

/-- **The equation of the unit spinor** of a line for one perturbation near a reducible pair. -/
theorem IsLineOver.exists_spinor_equation {a : Y → Fin 3 → ℝ}
    {x : FrameFields e.isFrame SpinorPair} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hx : ⇑x = extendedSection (0, a, 0))
    {K : Set (Completion (FrameFields e.isFrame SpinorPair))} (hK : IsCompact K)
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsLineOver u univ (fun _ => q) v w) :
    ∃ (C : ℝ) (φ η : ℝ → FrameFields e.isFrame ℍ[ℝ]),
      let D := reducibleOperator (he := e.isFrame) hu hu0 hq ha
      (∀ t, ⇑(φ t) = (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).spinor ∧ ‖φ t‖ = 1) ∧
      (Continuous fun t => (η t : Completion (FrameFields e.isFrame ℍ[ℝ]))) ∧
      (Differentiable ℝ fun t => (D (φ t) : Completion (FrameFields e.isFrame ℍ[ℝ]))) ∧
      (∀ t, HasDerivAt (fun s => (φ s : Completion (FrameFields e.isFrame ℍ[ℝ])))
        (↑(⟪φ t, D (φ t) + η t⟫ • φ t - (D (φ t) + η t)) : Completion _) t) ∧
      ∀ t, hT.embed 2 (w t) ∈ K → ‖η t‖ ≤ C * ‖hT.embed 2 (w t) - hT.embed 2 x‖ ∧
        |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) -
          ⟪φ t, D (φ t)⟫| ≤ C * ‖hT.embed 2 (w t) - hT.embed 2 x‖ := by
  obtain ⟨Q, -⟩ := hq.exists_tameFamily
  obtain ⟨C, h⟩ := MonopoleFloer.exists_spinor_equation hu hu0 hq ha (E := ℝ) (hT := hT) hK hx
  have h1 (σ : ℝ) (hσ : 0 < σ) := h Q σ hσ
  choose! r hr h1 using h1
  replace h1 (σ : ℝ) (hσ : 0 < σ) := h1 σ hσ 0 (fun _ => 0) univ v w
    (norm_zero.trans_le (hr σ hσ).le) contDiff_const (by
      have h2 : (radialTerm e.toFun fun _ => 0 : Field Y → Field Y) = 0 := by
        funext x
        simp [radialTerm]
      rwa [map_zero, add_zero, h2, add_zero])
  have hK (σ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : hT.embed 2 (w t) ∈ K) :
      ∃ y ∈ K, ‖hT.embed 2 (w t) - y‖ ≤ r σ := ⟨_, ht, by simpa using (hr σ hσ).le⟩
  obtain ⟨φ, η, hφ, hη, hφD, hd, -⟩ := h1 1 one_pos
  have hφc : Continuous fun t => (φ t : Completion (FrameFields e.isFrame ℍ[ℝ])) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  refine ⟨C, φ, fun t => η t - ⟪φ t, η t⟫ • φ t, hφ, ?_, hφD,
    fun t => (hd t).congr_deriv (congrArg _ (sub_inner_smul_eq (hφ t).2 _ _).symm), fun t ht =>
      ⟨le_of_forall_pos_le_add fun σ hσ => ?_, le_of_forall_pos_le_add fun σ hσ => ?_⟩⟩
  · refine (hη.sub ((hφc.inner (𝕜 := ℝ) hη).smul hφc)).congr fun t => ?_
    beta_reduce
    rw [Completion.coe_sub, Completion.coe_smul, ← Completion.inner_coe]
    rfl
  all_goals
    obtain ⟨φ', η', hφ', -, -, hd', hb'⟩ := h1 σ hσ
    obtain rfl : φ' = φ := funext fun t => FrameFields.ext' ((hφ' t).1.trans (hφ t).1.symm)
  · have h2 (ψ η : FrameFields e.isFrame ℍ[ℝ]) : η - ⟪φ' t, η⟫ • φ' t =
        ⟪φ' t, ψ⟫ • φ' t - ψ - (⟪φ' t, ψ + η⟫ • φ' t - (ψ + η)) := by
      rw [inner_add_right]
      module
    beta_reduce
    rw [h2 (reducibleOperator hu hu0 hq ha (φ' t)),
      Completion.coe_injective _ ((hd t).unique (hd' t)), ← h2]
    exact (norm_sub_inner_smul_le (hφ t).2 _).trans (hb' t trivial (hK σ hσ ht)).1
  · exact (hb' t trivial (hK σ hσ ht)).2

omit [T2Space Y] [ConnectedSpace Y] hu hu0 hq in
/-- The distance of two unit spinors as triples. -/
theorem IsLineOver.norm_sub_sub {I : Set ℝ} {p : ℝ → Field Y → Field Y}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsLineOver u I p v w)
    {φ : ℝ → FrameFields e.isFrame ℍ[ℝ]}
    (hφ : ∀ t, ⇑(φ t) = (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).spinor) (s t : ℝ) :
    ‖v s - w s - (v t - w t)‖ = ‖φ s - φ t‖ := by
  have h1 : ⇑(v s - w s - (v t - w t)) = extendedSection (0, 0, ⇑(φ s - φ t)) := by
    change ⇑(v s - w s) - ⇑(v t - w t) = _
    rw [hv.coe_sub, hv.coe_sub, ← map_sub, ← hφ, ← hφ]
    simp
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((norm_sq_extendedSection h1).trans ?_)
  rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y => by simp)

/-- **Near a reducible pair** the unit spinor converges, forwards or backwards in time. -/
theorem IsLineOver.exists_tendsto_sub_of_exp {v w : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsLineOver u univ (fun _ => q) v w) {L : ℝ}
    (hL : ∀ t, |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2)| ≤ L)
    {a : Y → Fin 3 → ℝ} {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, a, 0))
    (hw : Continuous fun t => hT.embed 2 (w t)) {ς : ℝ} (hς : |ς| = 1) {C μ : ℝ} (hμ : 0 < μ)
    (hC : ∀ t, 0 ≤ t → ‖hT.embed 2 (w (ς * t)) - hT.embed 2 x‖ ≤ C * Real.exp (-μ * t)) :
    ∃ y, Tendsto (fun t => hT.embed 0 (v (ς * t) - w (ς * t))) atTop (𝓝 y) := by
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := by
    have h := (isSmoothExtended_symm x.contMDiff).2.1
    rwa [hx, LinearEquiv.symm_apply_apply] at h
  have hlim : Tendsto (fun t => hT.embed 2 (w (ς * t))) atTop (𝓝 (hT.embed 2 x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono hC) ?_)
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ))).const_mul C
  have hK := (hlim.comp (tendsto_norm_cocompact_atTop (E := ℝ))).isCompact_insert_range_of_cocompact
    ((hw.comp (continuous_const_mul ς)).comp continuous_norm)
  obtain ⟨B, φ, η, hφ, hη, hφD, hd, hb⟩ :=
    hv.exists_spinor_equation hu hu0 hq (hT := hT) ha hx hK
  obtain ⟨ι, b, lam, hD, hfin⟩ := exists_isDiagonal_reducibleOperator hu hu0 hq ha
  set D := reducibleOperator (he := e.isFrame) hu hu0 hq ha
  have hB (t : ℝ) (ht : 0 ≤ t) : B * ‖hT.embed 2 (w (ς * t)) - hT.embed 2 x‖ ≤
      |B| * C * Real.exp (-μ * t) := by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self B) (hC t ht) (norm_nonneg _) (abs_nonneg B)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  have h1 (t : ℝ) (ht : 0 ≤ t) := hb (ς * t) (mem_insert_of_mem _ ⟨t, by
    simp [Real.norm_of_nonneg ht]⟩)
  obtain ⟨y, hy⟩ := exists_tendsto_unit hfin hη hφD (fun t => hD _)
    (fun t => (Completion.norm_coe _).trans (hφ _).2) (fun t => (hd t).congr_deriv (by
      rw [← Completion.coe_add, Completion.inner_coe, Completion.coe_sub, Completion.coe_smul])) hς
    hμ (C := |B| * C) (L := L + |B| * C)
    (fun t ht => (Completion.norm_coe _).trans_le ((h1 t ht).1.trans (hB t ht))) fun t ht => by
      have h2 := (h1 t ht).2.trans (hB t ht)
      have h3 : |B| * C * Real.exp (-μ * t) ≤ |B| * C :=
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))
      rw [Completion.inner_coe]
      have h4 := abs_sub_abs_le_abs_sub ⟪φ (ς * t), D (φ (ς * t))⟫
        (rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v (ς * t))).2))
      rw [abs_sub_comm] at h4
      linarith [hL (ς * t)]
  refine exists_tendsto_of_dist_le hy fun s t => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hT.embed_zero, ← Completion.coe_sub,
    Completion.norm_coe, Completion.norm_coe]
  exact (hv.norm_sub_sub (fun t => (hφ t).1) _ _).le

omit [T2Space Y] [ConnectedSpace Y] hu hq in
/-- **At a pair with a spinor** the unit spinor converges. -/
theorem IsLineOver.exists_tendsto_sub {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
    {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} {s : ℝ} {q' : P → Field Y → Field Y}
    {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q' N)
    {I : Set ℝ} {p : ℝ → Field Y → Field Y} {v w : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsLineOver u I p v w) {x : FrameFields e.isFrame SpinorPair}
    (hx0 : (extendedSection.symm ⇑x).2.2 ≠ 0) {α : Type*} {l : Filter α} {τ : α → ℝ} {n : ℕ}
    (hx : Tendsto (fun s => hT.embed n (w (τ s))) l (𝓝 (hT.embed n x))) :
    ∃ y, Tendsto (fun s => hT.embed n (v (τ s) - w (τ s))) l (𝓝 y) := by
  have hJ : J (hT.embed n x) ≠ 0 := (h.apply_embed_eq_zero_iff hu0 n x).not.2 hx0
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  have h1 := (((contDiffOn_orderSpinor (hT := hT) h.exists_phase n).contDiffAt
    (hU.mem_nhds hJ)).continuousAt.snd).tendsto.comp hx
  refine ⟨_, h1.congr' ?_⟩
  filter_upwards [hx.eventually (hU.mem_nhds hJ)] with s hs
  refine orderSpinor_embed hu0 h.exists_phase n ((hv.coe_sub (τ s)).trans ?_)
  have h2 : (extendedSection.symm ⇑(w (τ s))).2.2 ≠ 0 :=
    (h.apply_embed_eq_zero_iff hu0 n _).not.1 hs
  rw [hv.coe_eq, LinearEquiv.symm_apply_apply] at h2 ⊢
  have h3 := blowUp_blowDown (isConfiguration_pairPoint e.isFrame
    (isSmoothExtended_symm (v (τ s)).contMDiff).2 (hv.radius_nonneg (τ s))) fun h3 => h2 (by
      simp [belowTriple, BlownUp.blowDown, h3])
  exact (congrArg (fun c : BlownUp Y => extendedSection (0, 0, c.spinor)) h3.symm :)

/-- **The ends of lines on the blow-up** in order zero, if the functional is Morse near them. -/
theorem IsRatedLine.exists_tendsto_embed_zero {Ω : Set (Field Y)} (hM : IsMorse e.isFrame u q Ω)
    {A L : ℝ} {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsRatedLine u q A L q v w)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈ Ω) :
    (∃ y, Tendsto (fun t => hT.embed 0 (v t)) atBot (𝓝 y)) ∧
      ∃ y, Tendsto (fun t => hT.embed 0 (v t)) atTop (𝓝 y) := by
  obtain ⟨x, x', hx, hx', μ, hμ, h⟩ := hv.isFiniteLine.exists_limits hu hu0 (hT := hT) hq hM hΩ
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨Q, -⟩ := hq.exists_tameFamily
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  have key {ς : ℝ} (hς : |ς| = 1) {x : FrameFields e.isFrame SpinorPair}
      (hx : pairField e.isFrame u q (extendedSection.symm ⇑x) = 0)
      (h : ∀ m, ∃ C, ∀ t, 0 ≤ t → ‖hT.embed m (w (ς * t)) - hT.embed m x‖ ≤
        C * Real.exp (-μ * t)) : ∃ y, Tendsto (fun t => hT.embed 0 (v (ς * t))) atTop (𝓝 y) := by
    have hl : Tendsto (fun t => hT.embed 0 (w (ς * t))) atTop (𝓝 (hT.embed 0 x)) := by
      obtain ⟨C, hC⟩ := h 0
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono hC) ?_)
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ))).const_mul C
    obtain ⟨y, hy⟩ : ∃ y, Tendsto (fun t => hT.embed 0 (v (ς * t) - w (ς * t))) atTop (𝓝 y) := by
      by_cases h0 : (extendedSection.symm ⇑x).2.2 = 0
      · obtain ⟨C, hC⟩ := h 2
        refine hv.toIsLineOver.exists_tendsto_sub_of_exp hu hu0 hq hv.abs_rate_le
          (a := (extendedSection.symm ⇑x).2.1) ?_
          (hj.continuous_embed hv.isFiniteLine.isSmoothFamily 2) hς hμ hC
        rw [← h0, ← ((pairField_eq_zero_iff hu hu0 hq (isSmoothExtended_symm x.contMDiff)).1 hx).1]
        exact (extendedSection.apply_symm_apply _).symm
      · exact hv.toIsLineOver.exists_tendsto_sub hu0 hF h0 hl
    refine ⟨_, (hl.add hy).congr fun t => ?_⟩
    rw [← map_add, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := key (ς := -1) (by simp) hx fun m => (h m).imp fun C hC t ht => by
      simpa [abs_of_nonneg ht] using (hC (-1 * t)).1 (by linarith)
    exact ⟨y, (hy.comp tendsto_neg_atBot_atTop).congr fun t => by simp⟩
  · obtain ⟨y, hy⟩ := key (ς := 1) (by simp) hx' fun m => (h m).imp fun C hC t ht => by
      simpa [abs_of_nonneg ht] using (hC t).2 ht
    exact ⟨y, by simpa only [one_mul] using hy⟩

end MonopoleFloer
