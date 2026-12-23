/-
Lines in Coulomb gauge, with hills, in the second order of the scale.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.IntervalLimits
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.MonopoleFloer.Limits.LineCauchy
import Canon.Lemmas.MonopoleFloer.Limits.NearReducible
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.MonopoleFloer.Limits.Slices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFamily

/-!
# Lines in the second order

Lines for perturbations with hills solve a semilinear equation in the second order of the scale of
the free operator.  The hill is small in `L²` there, but only bounded in the second order.  Lines
of bounded energy subconverge in the second order.  The perturbations may have a weight, which
depends on the time and on a parameter that converges.

## Main results

* `MonopoleFloer.TendsToPerturbation.exists_isSolution`: the equation.
* `MonopoleFloer.TendsToPerturbation.exists_subseq_window`: limits over an interval.
* `MonopoleFloer.TendsToPerturbation.exists_subseq_windows`: limits over a sequence of intervals.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Lines over smaller sets of times. -/
theorem IsFiniteLine.of_subset {q : ℝ → Field Y → Field Y} {A : ℝ} {I J : Set ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (h : IsFiniteLine u q A I v) (hJ : J ⊆ I) :
    IsFiniteLine u q A J v where
  isSmoothFamily := h.isSmoothFamily
  hasDerivAt t y ht := h.hasDerivAt t y (hJ ht)
  integral_eq_zero t ht := h.integral_eq_zero t (hJ ht)
  integral_le s t hs ht := h.integral_le s t (hJ hs) (hJ ht)
  norm_le_add s t hs ht := h.norm_le_add s t (hJ hs) (hJ ht)

/-- Lines for perturbations that agree at the times of an interval. -/
theorem IsFiniteLine.congr {q q' : ℝ → Field Y → Field Y} {A : ℝ} {I : Set ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (h : IsFiniteLine u q A I v) (hI : I.OrdConnected)
    (hq : ∀ t ∈ I, q' t = q t) : IsFiniteLine u q' A I v where
  isSmoothFamily := h.isSmoothFamily
  hasDerivAt t y ht := by simpa only [hq t ht] using h.hasDerivAt t y ht
  integral_eq_zero := h.integral_eq_zero
  integral_le s t hs ht := by
    refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans_le (h.integral_le s t hs ht)
    simp only [hq τ (hI.uIcc_subset hs ht hτ)]
  norm_le_add := h.norm_le_add

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {q₀ q : Field Y → Field Y} {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ}
  {ε : ℕ → E} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q')

include hu0 h in
/-- **Lines solve the equation** in the second order, up to the hill, which is small. -/
theorem TendsToPerturbation.exists_isSolution (hj : IsJetScale hT)
    {N : ℕ → ℝ × E → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)}
    (hN : IsPairFlow hT (fun p : ℝ × E => q₀ + p.1 • (q + Q.map p.2)) N) {ι : Type*}
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
    (hb : ∀ k, ∃ v : FrameFields e.isFrame SpinorPair, b k = v ∧
      freeOperator hn v = -lam k • v) :
    ∃ K, ∀ (n : ℕ) (c : ℝ → ℝ) (I : Set ℝ) (v : ℝ → FrameFields e.isFrame SpinorPair),
      IsSmoothLine (fun t => pairField e.isFrame u (q₀ + c t • q' n)) I v → ∃ f, Continuous f ∧
        IsSolution b lam f (fun t => hT.embed 2 (v t)) ∧ ∀ t ∈ I,
          ∃ z : FrameFields e.isFrame SpinorPair, ‖z‖ ≤ |c t| * (K * δ n) ∧
            ‖hT.embed 2 z‖ ≤ |c t| * (K * ‖hT.embed 2 (v t)‖) ∧
              f t = -(N 0 (c t, ε n) (hT.embed 2 (v t)) + hT.embed 2 z) := by
  obtain ⟨K, hK⟩ := h.exists_abs_le
  obtain ⟨L, hL⟩ := h.exists_fieldNorm_radialTerm_le
  obtain ⟨S, hS⟩ := exists_spinorProjection hu0 hT
  refine ⟨max L (K * ‖S‖), fun n c I v hv => ?_⟩
  have hs := contMDiff_timeDeriv hv.isSmoothFamily
  let v' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hs t)
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => v s y) (v' t y) t :=
    FarTopology.InstantonClosed.hasDerivAt_timePartial hv.isSmoothFamily t y
  have hT1 (t : ℝ) : hT.embed 2 (freeOperator hn (v t)) = hT.baseMap (hT.embed 3 (v t)) :=
    (hT.baseMap_embed 2 (v t)).symm
  refine ⟨fun t => hT.embed 2 (v' t - freeOperator hn (v t)), ?_, SemilinearFlow.isSolution_embed hb
    fun t => hj.hasDerivAt_embed hv.isSmoothFamily (hd t) 2, fun t ht => ?_⟩
  · simp only [map_sub, hT1]
    exact (hj.continuous_embed hs 2).sub
      (hT.baseMap.continuous.comp (hj.continuous_embed hv.isSmoothFamily 3))
  · set x := (extendedSection.symm ⇑(v t)).2 with hxdef
    have hx : IsSmoothField x := (isSmoothExtended_symm (v t).contMDiff).2
    set r := k ((∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e.toFun) / δ n ^ 2)
    let s : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, 0, x.2))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hx.2⟩)
    have hz : ⇑(r • s) =
        extendedSection (0, radialTerm e.toFun (fun x => k (x / δ n ^ 2)) x) := by
      refine (map_smul extendedSection r _).symm.trans (congrArg _ ?_)
      simp [radialTerm, r]
    obtain ⟨w, hw, hNw⟩ := hN.exists_value (c t, ε n) (v t)
    have h1 : extendedSection (pairField e.isFrame u (q₀ + c t • q' n)
        (extendedSection.symm ⇑(v t))) = ⇑w + ⇑(c t • r • s) := by
      rw [hw, FrameFields.coe_smul, hz, ← map_smul, ← map_add, h.eq_add]
      refine congrArg extendedSection (Prod.ext (by simp [pairField]) ?_)
      simp only [pairField, Prod.smul_mk, Prod.mk_add_mk]
      rw [gradient_eq_add, gradient_eq_add e.isFrame u (q₀ + c t • (q + Q.map (ε n))), ← hxdef]
      simp only [Pi.add_apply, Pi.smul_apply, smul_add]
      abel
    have h2 : v' t = -(w + c t • r • s) := FrameFields.ext' (funext fun y =>
      ((hd t y).unique (hv.hasDerivAt t y ht)).trans (congrArg (fun f => -f y) h1))
    refine ⟨c t • r • s, ?_, ?_, ?_⟩
    · have h3 := norm_le_fieldNorm_of_le hz (z := radialTerm e.toFun (fun x => k (x / δ n ^ 2)) x)
        ⟨contMDiff_const, (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩ fun y => by
          simp [radialTerm]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((h3.trans (hL n x)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos n).le)) (abs_nonneg _)
    · rw [map_smul, norm_smul, map_smul, ← hS (v t) s rfl, norm_smul]
      have h3 : |r| ≤ K :=
        hK _ (div_nonneg (integral_nonneg fun y => sq_nonneg _) (sq_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (mul_le_mul h3 (S.le_opNorm _) (norm_nonneg _) ((abs_nonneg r).trans h3)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · beta_reduce
      rw [h2, hNw 0, ← map_add, ← map_neg]
      exact congrArg _ (by abel)

variable [ConnectedSpace Y] [CompleteSpace E] (hq₀ : IsTame e.isFrame u q₀)
  (hq : IsTame e.isFrame u q) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀))
include hu hu0 hq₀ hq h hβ hl

/-- **Lines subconverge over windows** in the second order. -/
theorem TendsToPerturbation.exists_subseq_window {A M a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) (h0 : 0 ∈ Icc a b) {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsFiniteLine u (fun t => q₀ + β (l n, t) • q' n) A (Icc a b) (v n))
    (hM : ∀ n, ‖v n 0‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, Continuous w ∧
      TendstoUniformlyOn (fun n t => hT.embed 2 (v (φ n) t)) w atTop (Icc a' b') := by
  -- the weights may have compact support
  obtain ⟨γ, J, hJ, hγ, hγ0, hγβ⟩ : ∃ (γ : Λ → ℝ → ℝ) (J : Set ℝ), IsCompact J ∧
      (ContDiff ℝ ∞ fun z : Λ × ℝ => γ z.1 z.2) ∧ (∀ l, ∀ t ∉ J, γ l t = 0) ∧
        ∀ l, ∀ t ∈ Icc a b, γ l t = β (l, t) := by
    let ζ : ContDiffBump (0 : ℝ) := ⟨|a| + |b| + 1, |a| + |b| + 2, by positivity, by linarith⟩
    refine ⟨fun l t => ζ t * β (l, t), Metric.closedBall 0 (|a| + |b| + 2),
      isCompact_closedBall 0 _, (ζ.contDiff.comp contDiff_snd).mul hβ, fun l t ht => ?_,
      fun l t ht => ?_⟩
    · exact mul_eq_zero_of_left (ζ.zero_of_le_dist (not_le.1 ht).le) _
    · refine (congrArg (· * β (l, t)) (ζ.one_of_mem_closedBall ?_)).trans (one_mul _)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  replace hv (n : ℕ) : IsFiniteLine u (fun t => q₀ + γ (l n) t • q' n) A (Icc a b) (v n) :=
    (hv n).congr ordConnected_Icc fun t ht => by rw [hγβ _ t ht]
  obtain ⟨G, hG⟩ := (hl.isCompact_insert_range.prod hJ).exists_bound_of_continuousOn
    hγ.continuous.continuousOn
  have hG' (n : ℕ) (t : ℝ) : |γ (l n) t| ≤ |G| := by
    by_cases ht : t ∈ J
    · exact (hG (l n, t) ⟨mem_insert_of_mem _ ⟨n, rfl⟩, ht⟩).trans (le_abs_self G)
    · rw [hγ0 _ t ht, abs_zero]
      exact abs_nonneg G
  obtain ⟨a₁, ha1, h1⟩ := exists_between ha
  obtain ⟨a₂, ha2, ha3⟩ := exists_between h1
  obtain ⟨b₁, h1, hb1⟩ := exists_between hb
  obtain ⟨b₂, hb3, hb2⟩ := exists_between h1
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨N, hN⟩ := exists_isPairFlow_smul hu hu0 hq₀ hq Q (hT := hT)
  obtain ⟨ι, d, f, lam, hd, hlam, hfin⟩ :=
    FarTopology.InstantonClosed.Cylinder.exists_eigenBasis hT.toRegularOperator
  obtain ⟨K, hK⟩ := h.exists_isSolution hu0 hj hN (b := d) (lam := fun i => -lam i)
    fun i => ⟨f i, (hd i).symm, by simpa using hlam i⟩
  have hq₀' (m : ℕ∞) := isTameFamily_const e.isFrame hu hu0 hq₀ (m := m)
  obtain ⟨φ, hφ, hc⟩ := exists_subseq_sobolevSize_cylinderTriple hu hu0 ((hq₀' 1).add hu hu0
    (IsTameFamily.smul_family hJ hl hu hu0 (h.isTameFamily hu hu0 hq).1 hγ hγ0)) ha1 (b' := b₁)
      (by linarith) hb1 h0 hv hM
  have hsub : Icc a₂ b₂ ×ˢ (univ : Set Y) ⊆ Icc a₁ b₁ ×ˢ univ :=
    prod_mono (Icc_subset_Icc ha2.le hb2.le) le_rfl
  have hce := isLocalFrameOn_cylinderFrame e.isFrame
  have hs (n : ℕ) := (hv n).isSmoothFamily_symm
  have hs' (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (cylinderTriple (v n)) :=
    contMDiff_slabField (contMDiff_const.mul (hs n).1) (hs n).2
  -- the lines and the perturbations are bounded on slabs
  have hc2 := hc 2 (by norm_num)
  obtain ⟨D, hD⟩ := exists_sobolevSize_le_of_tendsto hce (isCompact_Icc.prod isCompact_univ)
    (fun n => hs' (φ n)) hc2
  have hp : IsTameFamily e.isFrame u ⊤ fun n t => q₀ + γ (l n) t • (q + Q.map (ε n)) :=
    (hq₀' ⊤).add hu hu0 (IsTameFamily.smul_family hJ hl hu hu0 ((isTameFamily_const e.isFrame hu
      hu0 hq).add hu hu0 (Q.isTameFamily hu hu0 h.tendsto_parameter)) hγ hγ0)
  have h0' (L : Set (ℝ × Y)) (hL : L ⊆ Ioo a₁ b₁ ×ˢ univ) (hLc : IsCompact L) :
      Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e.toFun) L 2
        ((slabField 0 fun t => (extendedSection.symm ⇑(v (φ m.1) t)).2) -
          slabField 0 fun t => (extendedSection.symm ⇑(v (φ m.2) t)).2)) atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := exists_sobolevSize_apply_le hce hLc
      (contMDiff_const (c := fieldToPair ∘L pairToField)) 2
    have h2 := ENNReal.Tendsto.const_mul (a := B) hc2 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun m => (congrArg _ (funext fun x => ?_)).trans_le ((hB _ ((hs' (φ m.1)).sub
        (hs' (φ m.2)))).trans (mul_le_mul_right (sobolevSize_mono
          (hL.trans (prod_mono Ioo_subset_Icc_self le_rfl))) _))
    exact (map_sub (fieldToPair ∘L pairToField) (cylinderTriple (v (φ m.1)) x)
      (cylinderTriple (v (φ m.2)) x)).symm
  obtain ⟨D', hD'⟩ := exists_sobolevSize_le_of_tendsto hce (isCompact_Icc.prod isCompact_univ)
    (fun n => contMDiff_slabField contMDiff_const (hp.smooth (φ n) _ (hs (φ n)).2))
    (hp.tendsto_sobolevSize e.isFrame (k := 2) (by norm_num) le_top hφ.tendsto_atTop
      (fun n => (hs (φ n)).2) h0' (isCompact_Icc.prod isCompact_univ)
        (prod_mono (Icc_subset_Ioo ha2 hb2) (le_refl univ)))
  have hab' : a₂ ≤ b₂ := by linarith
  obtain ⟨C, hC⟩ := exists_integral_norm_embed_sq_le hj 2 hab' D
  obtain ⟨C', hC'⟩ := exists_integral_norm_embed_sq_le hj 2 hab' D'
  have hvC (n : ℕ) : ∫ t in a₂..b₂, ‖hT.embed 2 (v (φ n) t)‖ ^ 2 ≤ C :=
    hC _ _ _ (contMDiff_const.mul (hs (φ n)).1) (hs (φ n)).2 (fun t => by
      simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
      exact (extendedSection.apply_symm_apply _).symm) ((sobolevSize_mono hsub).trans (hD n))
  let z (n : ℕ) (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
    (contMDiff_extendedSection (w := (0, (q₀ + γ (l (φ n)) t • (q + Q.map (ε (φ n))))
      (extendedSection.symm ⇑(v (φ n) t)).2)) ⟨contMDiff_const,
        isSmoothField_slice (hp.smooth (φ n) _ (hs (φ n)).2) t⟩)
  have hz (n : ℕ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(z n t) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hp.smooth (φ n) _ (hs (φ n)).2⟩
  have hzC (n : ℕ) : ∫ t in a₂..b₂, ‖hT.embed 2 (z n t)‖ ^ 2 ≤ C' :=
    hC' 0 _ _ contMDiff_const (hp.smooth (φ n) _ (hs (φ n)).2) (fun t => by
      simp only [Pi.zero_apply, zero_div]
      rfl) (hD' n)
  choose f hf hfs hfz using fun n => hK (φ n) _ (Icc a b) (v (φ n)) (hv (φ n)).toIsSmoothLine
  obtain ⟨B, hB⟩ := hN.exists_norm_le hu hu0 0
  set A' := |B| + |G| * |K| + |C| + |C'|
  have hfg (n : ℕ) (t : ℝ) (ht : t ∈ Icc a₂ b₂) :
      ‖f n t‖ ≤ A' * (1 + ‖hT.embed 2 (v (φ n) t)‖ ^ 2) + ‖hT.embed 2 (z n t)‖ := by
    obtain ⟨y, -, hy, hfy⟩ := hfz n t (Icc_subset_Icc (ha1.trans ha2).le (hb2.trans hb1).le ht)
    rw [hfy, norm_neg]
    have h2 := hB (γ (l (φ n)) t, ε (φ n)) (v (φ n) t) (z n t) rfl
    have h3 := norm_add_le (N 0 (γ (l (φ n)) t, ε (φ n)) (hT.embed 2 (v (φ n) t))) (hT.embed 2 y)
    set r := ‖hT.embed 2 (v (φ n) t)‖
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity : 0 ≤ 1 + r ^ 2)
    have h5 : K * r ≤ |K| * (1 + r ^ 2) := mul_le_mul (le_abs_self K)
      (by nlinarith [sq_nonneg (r - 1 / 2)]) (norm_nonneg _) (abs_nonneg K)
    have h6 := mul_le_mul_of_nonneg_right (hG' (φ n) t) (by positivity : 0 ≤ |K| * (1 + r ^ 2))
    have h7 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (γ (l (φ n)) t))
    have h8 : 0 ≤ (|C| + |C'|) * (1 + r ^ 2) := by positivity
    have h9 : A' * (1 + r ^ 2) = |B| * (1 + r ^ 2) + |G| * (|K| * (1 + r ^ 2)) +
      (|C| + |C'|) * (1 + r ^ 2) := by ring
    linarith
  have hA : C ≤ A' ∧ C' ≤ A' := by
    have h1 : 0 ≤ |G| * |K| := by positivity
    constructor <;> linarith [le_abs_self C, le_abs_self C', abs_nonneg B, abs_nonneg C,
      abs_nonneg C']
  obtain ⟨χ, hχ, w, hw, hlim⟩ := SemilinearFlow.exists_subseq_tendstoUniformlyOn (b := d)
    (lam := fun i => -lam i) (by simpa using hfin) ha3 hab' hb3 hf
    (fun n => hj.continuous_embed (hz n) 2)
    (fun n => hj.continuous_embed (hv (φ n)).isSmoothFamily 2) hfs hfg
    (fun n => (hvC n).trans hA.1) fun n => (hzC n).trans hA.2
  exact ⟨φ ∘ χ, hφ.comp hχ, w, hw, hlim⟩

/-- **Lines subconverge** over a sequence of windows at once. -/
theorem TendsToPerturbation.exists_subseq_windows {A M : ℝ} {R T : ℕ → ℝ} (hR0 : ∀ i, 0 ≤ R i)
    (hR : ∀ i, ∃ r > R i, ∀ᶠ n in atTop, r ≤ T n) {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsFiniteLine u (fun t => q₀ + β (l n, t) • q' n) A (Icc (-T n) (T n)) (v n))
    (hM : ∀ n, ‖v n 0‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, ∀ i,
      TendstoUniformlyOn (fun n t => hT.embed 2 (v (φ n) t)) y atTop (Icc (-R i) (R i)) := by
  obtain ⟨φ, hφ, hQ⟩ := FloerAnalysis.exists_subseq_forall (Q := fun i χ => ∃ w,
    TendstoUniformlyOn (fun n t => hT.embed 2 (v (χ n) t)) w atTop (Icc (-R i) (R i)))
    (fun i χ hχ => by
      obtain ⟨r, hr, hrT⟩ := hR i
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hχ.tendsto_atTop.eventually hrT)
      have h1 : StrictMono fun n => χ (n + N) := hχ.comp fun _ _ h => Nat.add_lt_add_right h N
      have h2 := hR0 i
      obtain ⟨ψ, hψ, w, -, hw⟩ := (h.comp h1.tendsto_atTop).exists_subseq_window hu hu0 hq₀ hq hβ
        (hl.comp h1.tendsto_atTop) (hT := hT) (neg_lt_neg hr) (by linarith) hr
        ⟨by linarith, by linarith⟩
        (fun n => (hv (χ (n + N))).of_subset (Icc_subset_Icc (neg_le_neg (hN _ le_add_self))
          (hN _ le_add_self))) (fun n => hM _)
      exact ⟨fun n => ψ n + N, fun _ _ h => Nat.add_lt_add_right (hψ h) N, w, hw⟩)
    fun i χ χ' ψ ⟨w, hw⟩ hψ hχ => ⟨w, fun U hU => by
      filter_upwards [hψ.eventually (hw U hU), hχ] with n hn h1
      rwa [h1]⟩
  choose w hw using hQ
  exact ⟨φ, hφ, fun t => limUnder atTop fun n => hT.embed 2 (v (φ n) t), fun i =>
    (hw i).congr_right fun t ht => ((hw i).tendsto_at ht).limUnder_eq.symm⟩

end MonopoleFloer
