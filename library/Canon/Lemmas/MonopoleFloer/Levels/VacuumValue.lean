/-
The functional and the degree of pairs near a vacuum.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.TurnedHessian
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.VacuumFlow

/-!
# The functional and the degree near the vacua

For solutions with a large perturbation the functional of Chern and Simons and the degree are nearly
proportional to each other, up to an error that is small against the energy, with one constant for
comparable frames.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_chernSimonsDirac_add_le`
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace
open Filter Set Manifold MonopoleFloer MeasureTheory FarTopology.InstantonClosed
open SeibergWitten SeibergWitten.FlowAsymptotics
open SeibergWitten.VortexLine (massTerm inner_massTerm norm_massTerm_sq sliceSymbol_massTerm)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold (𝓡 3) ∞ Y] in
private theorem norm_massTerm (q : ℍ[ℝ]) (v : SpinorPair) : ‖massTerm q v‖ = ‖q‖ * ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [norm_massTerm_sq, mul_pow])

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The product of the symbol with the derivatives of a mass. -/
private theorem norm_sum_sliceSymbol_frameDeriv_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {N : Y → ℍ[ℝ]} (hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N) {K : ℝ} {y : Y}
    (hd : ∀ k, ‖frameDeriv e k N y‖ ≤ K) (v : SpinorPair) :
    ‖(∑ k, sliceSymbol k ∘L frameDeriv e k (fun y => massTerm (N y)) y) v‖ ≤
      (∑ k, ‖sliceSymbol k‖ * |K|) * ‖v‖ := by
  have h1 (k : Fin 3) :
      (frameDeriv e k (fun y => massTerm (N y)) y : SpinorPair →L[ℝ] SpinorPair) v =
        massTerm (frameDeriv e k N y) v := by
    have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y => massTerm (N y) :=
      contMDiff_clm_of_apply fun v => (massTerm.flip v).contMDiff.comp hN
    exact (frameDeriv_clm_apply e k (ContinuousLinearMap.apply ℝ SpinorPair v)
      ((h2 y).mdifferentiableAt h0)).symm.trans
        (frameDeriv_clm_apply e k (massTerm.flip v) ((hN y).mdifferentiableAt h0))
  rw [sum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply, mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (congrArg norm (h1 k)).trans_le ((norm_massTerm _ v).trans_le
    (mul_le_mul_of_nonneg_right ((hd k).trans (le_abs_self K)) (norm_nonneg _)))

/-- **There is no flow between large constant spinors**, with one constant for bounded frames. -/
theorem exists_forall_flow_eq_zero (K : ℝ) : ∃ r₀ : ℝ, ∀ (P : DataPath Y) τ,
    (∀ y i j k, |structureFunction (P.isLocalFrameOn τ) i j k y| ≤ K) →
    (∀ y k, ‖frameDeriv (P.frame τ) k (fun z => imQ (SeibergWitten.direction (P.isLocalFrameOn τ)
      (P.datum τ).field z)) y‖ ≤ K) → ∀ s ≥ r₀, ∀ t ≥ r₀,
        (P.datum τ).unperturbed.flow (0, fun _ => (s : ℍ[ℝ])) (0, fun _ => (t : ℍ[ℝ])) = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sliceTerm_zero_le (Y := Y) K
  set A := C + 2 * |K| * ∑ k, ‖sliceSymbol k‖
  set B := ∑ k, ‖sliceSymbol k‖ * |K|
  refine ⟨A + B + 1, fun P τ hK hd s hs t ht => ?_⟩
  set D := (P.datum τ).unperturbed
  have he := D.isLocalFrameOn
  set N : D.Slice → ℍ[ℝ] := fun z => imQ (SeibergWitten.direction he D.field z)
  have hN : N ∈ InstantonFloer.Closed.gaugeGroup D.Slice :=
    SeibergWitten.SpinorFlow.imQ_direction_mem_gaugeGroup D
  have hc : D.perturbation = fun _ => 0 := rfl
  have hx (s : ℝ) : IsSmoothField ((0, fun _ => (s : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  set Z := D.zeroPart (0, 0)
  set T := D.zeroPart (0, fun _ => ((1 : ℝ) : ℍ[ℝ])) - Z
  have hT (f) : T f =ᵐ[frameVolume D.frame] fun y => massTerm (N y) (f y) := by
    filter_upwards [SeibergWitten.SpinorFlow.coeFn_zeroPart_sub_zeroPart hc (hx 1) f] with y hy
    refine hy.trans ?_
    simp [N]
  have hZT (s : ℝ) : D.zeroPart (0, fun _ => (s : ℍ[ℝ])) = s • T + Z := by
    have h1 := SeibergWitten.SpinorFlow.zeroPart_smul hc (hx 1) s
    rwa [show (s • fun _ => ((1 : ℝ) : ℍ[ℝ]) : D.Slice → ℍ[ℝ]) = fun _ => (s : ℍ[ℝ]) from
      funext fun _ => by simp [Algebra.smul_def]] at h1
  obtain ⟨S, hS, hST⟩ := SeibergWitten.SpinorFlow.exists_forall_two_mul_inner_eq he
    isCliffordSystem_sliceSymbol (contMDiff_clm_of_apply fun v => (massTerm.flip v).contMDiff.comp
      hN.1) (fun _ => inner_massTerm _) (fun _ k v => by rw [sliceSymbol_massTerm, neg_neg]) hT
  have hSB : ‖S‖ ≤ B := by
    refine S.opNorm_le_bound (by positivity) fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hS f] with y hy
    rw [hy]
    exact norm_sum_sliceSymbol_frameDeriv_le hN.1 (hd y) (f y)
  have hZA : ‖Z‖ ≤ A := by
    have h0 : IsSmoothField ((0, 0) : MonopoleFloer.Field D.Slice) :=
      ⟨contMDiff_const, contMDiff_const⟩
    refine Z.opNorm_le_bound (by positivity) fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_
    refine (SliceDatum.isZeroPart_zeroPart (D := D) h0).ae_norm_apply_le
      (coe_sliceOperator_zero _ h0) (g := fun _ => A) (fun y v => ?_) f
    refine (norm_sub_le _ _).trans ((add_le_add (hC he D.field y (hK y) (hN.2 y).le (hd y) v)
      (ContinuousLinearMap.le_of_opNorm_le _ ((norm_halfDivergence_le he (hK y)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K) zero_le_two)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _))) v)).trans_eq (add_mul _ _ _).symm)
  have hTn (f) : ‖T f‖ = ‖f‖ := by
    have h1 : ∀ᵐ y ∂frameVolume D.frame, ‖T f y‖ = ‖f y‖ := by
      filter_upwards [hT f] with y hy
      rw [hy, norm_massTerm, hN.2 y, one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h1.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (h1.mono fun _ h => h.ge))
  have key (s : ℝ) (hs : A + B + 1 ≤ s) (f) :
      (B + 1) * ‖f‖ ^ 2 ≤ ⟪D.zeroPart (0, fun _ => (s : ℍ[ℝ])) f, T f⟫ := by
    have h1 : ⟪T f, T f⟫ = ‖f‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hTn]
    have h2 : -(A * ‖f‖ ^ 2) ≤ ⟪Z f, T f⟫ := by
      rw [neg_le, ← inner_neg_left]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg, hTn, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Z.le_of_opNorm_le hZA f) (norm_nonneg f)
    rw [hZT, _root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left, h1]
    nlinarith [sq_nonneg ‖f‖]
  have := completeSpace_frameSobolevJets (V := SpinorPair) he
  exact SeibergWitten.SpinorFlow.boundedFlow_eq_zero_of_inner_eq (compactResolvent_diracL
    isCliffordSystem_sliceSymbol _ isFrameChange_one) hST (r := B + 1) (by linarith [norm_nonneg S])
      (SliceDatum.zeroPart_mem_symmOps (hx s)) (SliceDatum.zeroPart_mem_symmOps (hx t)) (key s hs)
        (key t ht)

/-- The degree by flows from the pair zero. -/
theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.HasFlow.abs_add_le {D : SliceDatum}
    {T : Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame)}
    (hT : T ∈ symmOps _) {m : ℤ} (hm : D.HasFlow T m) {a b c s : ℝ}
    (h1 : |2 * Real.pi ^ 2 * boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
      (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.unperturbed.zeroPart 0) T - c|
        ≤ a)
    (h2 : |2 * Real.pi ^ 2 * D.unperturbed.flow 0 (0, fun _ => (s : ℍ[ℝ]))| ≤ b)
    (h3 : ∀ t ≥ s, D.unperturbed.flow (0, fun _ => (s : ℍ[ℝ])) (0, fun _ => (t : ℍ[ℝ])) = 0) :
    |c + 2 * Real.pi ^ 2 * m| ≤ a + b := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have hcr := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn
    (isFrameChange_one (I := 𝓡 3) (M := D.Slice))
  have hx (x : MonopoleFloer.Field D.Slice) (hx : IsSmoothField x) :=
    SliceDatum.zeroPart_mem_symmOps (D := D.unperturbed) hx
  have h0 := hx 0 ⟨contMDiff_const, contMDiff_const⟩
  have hs (t : ℝ) := hx (0, fun _ => (t : ℍ[ℝ])) ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨t, ht, hst⟩ := (hm.and (eventually_ge_atTop s)).exists
  have h4 := boundedFlow_add hcr h0 hT (hs t)
  have h5 := boundedFlow_add hcr h0 (hs s) (hs t)
  have h6 : boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
      (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one)
        (D.unperturbed.zeroPart 0) T + m = D.unperturbed.flow 0 (0, fun _ => (s : ℍ[ℝ])) := by
    rw [← ht]
    refine h4.trans (h5.symm.trans ?_)
    exact (congrArg _ (h3 t hst)).trans (add_zero _)
  have h7 := congrArg (Int.cast : ℤ → ℝ) h6
  push_cast at h7
  rw [← h7] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- A constant perturbation has the derivative zero. -/
theorem norm_perturbationOperator {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : _}
    {c x : MonopoleFloer.Field Y}
    (hq : IsSmoothMap q) (hc : q = fun _ => c) (hx : IsSmoothField x) {K : ℝ} (hK : 0 ≤ K)
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (v : FrameFields he SpinorPair) :
    ‖perturbationOperator hq hx v‖ ≤ K * ‖v‖ := by
  subst hc
  have h : perturbationOperator (he := he) hq hx v = 0 := FrameFields.ext' (by
    change extendedSection (0, fieldDerivative (fun _ => c) ![(extendedSection.symm ⇑v).2] x) = 0
    rw [fieldDerivative_const_succ]
    exact map_zero _)
  rw [h, norm_zero]
  exact mul_nonneg hK (norm_nonneg v)

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Constant spinors are vacua up to terms of order zero. -/
private theorem isVacuumDensity_const {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) :
    IsVacuumDensity he u K r (0, fun _ => ((√r : ℝ) : ℍ[ℝ])) 0 where
  contMDiff := contMDiff_const
  nonneg _ := le_rfl
  le _ := hK
  abs_frameDeriv_le k y := by
    have h : frameDeriv e k (0 : Y → ℝ) y = 0 := frameDeriv_fun_const e k (0 : ℝ) y
    rw [h, abs_zero]
    positivity
  abs_frameCurl_le k y := by simpa [frameCurl, frameDeriv_fun_const] using hK
  abs_sub_norm_sq_le y := by simp [hr]
  norm_twistedDeriv_sq_le k y := by
    have h : 0 ≤ K * r := by positivity
    simpa [twistedDeriv, frameDeriv_fun_const] using h

/-- **The flow from the pair zero to large constant spinors** is bounded, with one constant for
comparable frames. -/
theorem exists_abs_flow_zero_le [MeasurableSpace Y] [BorelSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} (e : InstantonFloer.Closed.OrientedFrame o)
    {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ s B : ℝ, ∀ (P : DataPath Y) τ (e' : InstantonFloer.Closed.OrientedFrame o),
      e'.toFun = P.frame τ → IsComparable e.isFrame (P.isLocalFrameOn τ) K →
      SeibergWitten.direction (P.isLocalFrameOn τ) (P.datum τ).field = n →
      |2 * Real.pi ^ 2 * (P.datum τ).unperturbed.flow 0 (0, fun _ => (s : ℍ[ℝ]))| ≤ B ∧ ∀ t ≥ s,
        (P.datum τ).unperturbed.flow (0, fun _ => (s : ℍ[ℝ])) (0, fun _ => (t : ℍ[ℝ])) = 0 := by
  borelize Y
  obtain ⟨C, r₁, h1⟩ := exists_abs_boundedFlow_sub_le_integral e hn K
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi fun k =>
    (contMDiff_frameDeriv (e.contMDiff_toFun k) (imQCLM.contMDiff.comp hn)).continuous).continuousOn
  obtain ⟨r₀, h2⟩ := exists_forall_flow_eq_zero (Y := Y) (max K (3 * (K * |B|)))
  set R := max (max r₁ 0) (r₀ ^ 2)
  have hR0 : 0 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR1 : r₀ ≤ √R := (le_abs_self r₀).trans (Real.abs_le_sqrt (le_max_right _ _))
  refine ⟨√R, C * √R, fun P τ e' he' => ?_⟩
  obtain ⟨E, hE, hpos⟩ := e'
  obtain rfl : E = P.frame τ := he'
  intro hK hd
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.matrix_le (Classical.arbitrary Y) 0 0)
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hc (s : ℝ) : IsSmoothField ((0, fun _ => (s : ℍ[ℝ])) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_const, contMDiff_const⟩
  refine ⟨?_, fun t ht => h2 P τ (fun y i j k => (hK.structureFunction_le y i j k).trans
    (le_max_left _ _)) (fun y k => ?_) (√R) hR1 t (hR1.trans ht)⟩
  · have h3 : IsVacuumDensity (P.datum τ).isLocalFrameOn (P.datum τ).field K R
        ((0, fun _ => (√R : ℍ[ℝ])) : MonopoleFloer.Field Y) 0 := isVacuumDensity_const hK0 hR0
    have h4 := h1 ⟨_, hE, hpos⟩ hK (P.datum τ).field (P.datum τ).contMDiff_field
      (P.datum τ).field_ne_zero hd h0 R ((le_max_left _ _).trans (le_max_left _ _)) _
        (P.datum τ).unperturbed.isTame _ (hc (√R)) 0 h3
          (norm_perturbationOperator (P.datum τ).unperturbed.isTame.smooth rfl (hc _) hK0) _ _
          (SliceDatum.isZeroPart_zeroPart (D := (P.datum τ).unperturbed) h0)
            (SliceDatum.isZeroPart_zeroPart (D := (P.datum τ).unperturbed) (hc (√R))) _
              (SliceDatum.zeroPart_mem_symmOps (D := (P.datum τ).unperturbed) (hc (√R)))
                (((congrArg norm (sub_self _)).trans norm_zero).trans_le hK0)
    have h5 : chernSimonsDirac (P.datum τ).isLocalFrameOn (P.datum τ).field (0, 0) = 0 := by
      rw [chernSimonsDirac_eq _ _ ⟨contMDiff_const, contMDiff_const⟩]
      simp [functionalDensity]
    refine le_of_eq_of_le (congrArg abs ?_) (h4.trans_eq ?_)
    · exact (sub_zero _).symm.trans (congrArg _ h5.symm)
    · simp
  · rw [hd, frameDeriv_eq_sum_frameMatrix_smul e.isFrame]
    refine (norm_sum_le_of_le _ (f := fun l => frameMatrix e.isFrame (P.frame τ) y k l •
      frameDeriv e.toFun l (fun z => imQ (n z)) y) fun l _ => ?_).trans
        ((Finset.sum_const (K * |B|)).trans_le ?_)
    · rw [norm_smul]
      exact mul_le_mul (hK.matrix_le y k l) ((norm_le_pi_norm _ l).trans ((hB y (mem_univ y)).trans
        (le_abs_self B))) (norm_nonneg _) hK0
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_max_right _ _

/-- **The functional and the degree** of pairs near the vacua are nearly proportional. -/
theorem exists_abs_chernSimonsDirac_add_le [MeasurableSpace Y] [BorelSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} (e : InstantonFloer.Closed.OrientedFrame o)
    {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C : ℝ, ∀ (P : DataPath Y) τ (e' : InstantonFloer.Closed.OrientedFrame o),
      e'.toFun = P.frame τ → IsComparable e.isFrame (P.isLocalFrameOn τ) K →
      SeibergWitten.direction (P.isLocalFrameOn τ) (P.datum τ).field = n →
      ∀ r ≥ C, ∀ x, IsSmoothField x → ∀ f,
        IsVacuumDensity (P.isLocalFrameOn τ) (P.datum τ).field K r x f →
        ∀ T ∈ symmOps _, ‖T - (P.datum τ).zeroPart x‖ ≤ K → ∀ m, (P.datum τ).HasFlow T m →
          |chernSimonsDirac (P.isLocalFrameOn τ) (P.datum τ).field (x.1, 0) + 2 * Real.pi ^ 2 * m| ≤
            C * (√r * (r * ∫ y, f y ∂frameVolume (P.frame τ) + 1)) := by
  borelize Y
  obtain ⟨C, r₁, h1⟩ := exists_abs_boundedFlow_sub_le_integral e hn K
  obtain ⟨s, B, h2⟩ := exists_abs_flow_zero_le e hn K
  refine ⟨max (max r₁ 1) (|C| + |B|), fun P τ e' he' => ?_⟩
  have h2 := h2 P τ e' he'
  obtain ⟨E, hE, hpos⟩ := e'
  obtain rfl : E = P.frame τ := he'
  intro hK hd r hr x hx f hf T hT hTZ m hm
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.matrix_le (Classical.arbitrary Y) 0 0)
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hr1 : 1 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  refine (hm.abs_add_le hT (h1 ⟨_, hE, hpos⟩ hK (P.datum τ).field
    (P.datum τ).contMDiff_field (P.datum τ).field_ne_zero hd h0 r
      ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
      (P.datum τ).perturbation (P.datum τ).isTame x hx f hf
      (norm_perturbationOperator (P.datum τ).isTame.smooth rfl hx hK0) _ _
        (SliceDatum.isZeroPart_zeroPart (D := (P.datum τ).unperturbed) h0)
          (SliceDatum.isZeroPart_zeroPart (D := P.datum τ) hx) T hT hTZ)
            (h2 hK hd).1 (h2 hK hd).2).trans ?_
  have h3 : 0 ≤ r * ∫ y, f y ∂frameVolume (P.frame τ) :=
    mul_nonneg (by linarith) (integral_nonneg hf.nonneg)
  have h4 : 1 ≤ √r * (r * ∫ y, f y ∂frameVolume (P.frame τ) + 1) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hr1) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith :
    0 ≤ √r * (r * ∫ y, f y ∂frameVolume (P.frame τ) + 1))
  have h6 := le_mul_of_one_le_right (abs_nonneg B) h4
  linarith [le_abs_self B]

end DataPath

end FurtherProofs.MonopoleKnot
