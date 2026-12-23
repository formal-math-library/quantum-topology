/-
Gauge transformations which depend on the time carry operators over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Push.PhaseTurns
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TemporalGauge
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Gauge transformations which depend on the time

A gauge transformation of the cylinder with a bounded derivative carries the operators over the
cylinder along.  Their terms of order zero are those of the gauge transformations of the slices, up
to the derivative in the time.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_line_turnJets`: **operators over the cylinder are
  carried along**.
* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.exists_line_turnJets`: the same for phases.
-/

open scoped Manifold ContDiff BoundedContinuousFunction ENNReal
open Set Filter Manifold MeasureTheory WithLp UniformSpace Module MonopoleFloer
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

open InstantonKnot

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- The norm of a term. -/
private theorem norm_term_le {L : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ v : SmoothSection F, ‖L v‖ ≤ K * ‖v‖) : ‖L‖ ≤ K := by
  refine L.opNorm_le_bound hK fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v => exact (hL v).trans_eq (congrArg _ (Completion.norm_coe v).symm)

/-- Fields of linear maps over the cylinder are paths of terms. -/
private theorem exists_path [MeasurableSpace N] [BorelSpace N] {Z : ℝ × N → V →L[ℝ] V}
    (hZ : Continuous Z) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p, ‖Z p‖ ≤ C)
    (hs : ∀ w, F.cylinder.IsSmooth w → F.cylinder.IsSmooth fun p => Z p (w p)) :
    ∃ B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
      (∀ w (hw : F.cylinder.IsSmooth w) t, B t (hw.path t) = ((hs w hw).path t : SmoothSection F)) ∧
        ∀ f, F.sliceTerm B f =ᵐ[T.cylinder.volume] fun p => Z p (f p) := by
  let A (t : ℝ) : End ℝ (SmoothSection F) :=
    { toFun v := (hs _ v.isSmooth.comp_snd).path t
      map_add' v w := DFunLike.ext _ _ fun y => map_add (Z (t, y)) (v y) (w y)
      map_smul' c v := DFunLike.ext _ _ fun y => map_smul (Z (t, y)) c (v y) }
  have h1 (t : ℝ) (v : SmoothSection F) : ‖A t v‖ ≤ C * ‖v‖ := SmoothSection.norm_le_mul fun y =>
    (Z (t, y)).le_of_opNorm_le (hC _) _
  let b (t : ℝ) := ((A t).mkContinuous C (h1 t)).completion
  have h2 (t : ℝ) (v : SmoothSection F) : b t v = (A t v : SmoothSection F) :=
    ContinuousLinearMap.completion_apply_coe _ v
  let Z' : C(ℝ, C(N, V →L[ℝ] V)) := ContinuousMap.curry ⟨Z, hZ⟩
  have h3 (s t : ℝ) : ‖b s - b t‖ ≤ ‖Z' s - Z' t‖ := norm_term_le (norm_nonneg _) fun v => by
    rw [_root_.sub_apply, h2, h2, ← Completion.coe_sub, Completion.norm_coe]
    exact SmoothSection.norm_le_mul fun y =>
      ((Z' s - Z' t) y).le_of_opNorm_le ((Z' s - Z' t).norm_coe_le_norm y) (v y)
  let B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    .ofNormedAddCommGroup b (continuous_iff_continuousAt.2 fun t =>
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => h3 s t)
        (tendsto_iff_norm_sub_tendsto_zero.1 (Z'.continuous.tendsto t)))) C fun t =>
          norm_term_le hC0 fun v => by
            rw [h2, Completion.norm_coe]
            exact h1 t v
  have h4 (w) (hw : F.cylinder.IsSmooth w) (t) :
      B t (hw.path t) = ((hs w hw).path t : SmoothSection F) := h2 t (hw.path t)
  refine ⟨B, h4, fun f => ?_⟩
  have := FiniteDimensional.proper ℝ (V →L[ℝ] V)
  have h5 : MemLp Z ∞ T.cylinder.volume :=
    memLp_top_of_bound hZ.stronglyMeasurable.aestronglyMeasurable C (ae_of_all _ hC)
  suffices h : fieldMulL _ Z h5 f = F.sliceTerm B f from h ▸ coeFn_fieldMulL h5 f
  refine ((MetricBundle.denseRange_jetValue F.cylinder).comp MetricBundle.denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on (p := fun f => fieldMulL _ Z h5 f =
      F.sliceTerm B f) f (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  have hw := MetricBundle.isJet_smoothJet w
  refine MetricBundle.eq_sliceTerm hw.isSmooth hw.fst_ae_eq (hs _ hw.isSmooth) ?_ (h4 _ hw.isSmooth)
  filter_upwards [coeFn_fieldMulL h5 (F.cylinder.jetValue (F.cylinder.smoothJet w)),
    hw.fst_ae_eq] with p h6 h7
  exact h6.trans (congrArg (Z p) h7)

end Fields

section Combination

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} (s : Fin n → V →L[ℝ] V)

/-- Linear combinations of linear maps. -/
private def combination (a : PiLp 2 fun _ : Fin n => ℝ) : V →L[ℝ] V := ∑ i, a i • s i

private theorem combination_apply (a : PiLp 2 fun _ : Fin n => ℝ) (p : V) :
    combination s a p = ∑ i, a i • s i p := by
  simp [combination]

private theorem continuous_combination : Continuous (combination s) :=
  continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).smul continuous_const

private theorem norm_combination_le {a : PiLp 2 fun _ : Fin n => ℝ} {C : ℝ} (ha : ‖a‖ ≤ C) :
    ‖combination s a‖ ≤ C * ∑ i, ‖s i‖ := by
  rw [Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => (norm_smul (a i) (s i)).trans_le
    (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le a i).trans ha) (norm_nonneg (s i)))

end Combination

private theorem sub_eq_neg_of_add_eq {G : Type*} [AddCommGroup G] {a b c d x : G}
    (h : a + b + c = x) (h' : d + b = x) : c - d = -a := by
  have h1 : a + c = d := add_right_cancel (b := b) <| by rw [h', ← h, add_right_comm]
  rw [← h1, sub_add_cancel_right]

namespace MonopoleKnot

private theorem norm_turnTriple (z : Circle) (q : SlicePair) : ‖turnTriple z q‖ = ‖q‖ :=
  (slicePair.norm_map _).trans ((norm_turnPair_apply _ _).trans (slicePair.symm.norm_map _))

private theorem turnTriple_turnTriple_inv (z : Circle) (q : SlicePair) :
    turnTriple z (turnTriple (z⁻¹ : Circle) q) = q := by
  obtain ⟨p, rfl⟩ := slicePair.surjective q
  rw [turnTriple_slicePair, turnTriple_slicePair, turnPair_turnPair_inv]

private theorem cylinderSymbol_turnTriple (z : ℂ) (i : Fin 4) (q : SlicePair) :
    cylinderSymbol slicePairSymbol i (turnTriple z q) =
      turnTriple z (cylinderSymbol slicePairSymbol i q) := by
  refine Fin.cases rfl (fun i => ?_) i
  show slicePairSymbol i (turnTriple z q) = turnTriple z (slicePairSymbol i q)
  rw [slicePairSymbol_apply, slicePairSymbol_apply]
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  show cliffordSymbol i.succ (phase z q.snd) = phase z (cliffordSymbol i.succ q.snd)
  rw [cliffordSymbol_apply, cliffordSymbol_apply, clifford_phase]

/-- The complex structure of the spinor in a triple. -/
private def spinI : SlicePair →L[ℝ] SlicePair := turnTriple Complex.I - turnTriple 0

private theorem spinI_turnTriple (z : ℂ) (p : PairSpace) : spinI (turnTriple z (slicePair p)) =
    slicePair (toLp 2 (0, phase (Complex.I * z) p.snd)) := by
  refine ofLp_injective 2 (Prod.ext ((sub_self _).trans (map_zero (consForm 3 ℝ).symm).symm) ?_)
  show phase Complex.I (phase z p.snd) - phase 0 (phase z p.snd) = phase (Complex.I * z) p.snd
  rw [map_zero, LinearMap.zero_apply, sub_zero, phase_mul]

private theorem norm_spinI_apply_le (p : SlicePair) : ‖spinI p‖ ≤ ‖p‖ := by
  have h : spinI p = toLp 2 (0, phase Complex.I p.snd) := by
    refine ofLp_injective 2 (Prod.ext (sub_self _) ?_)
    show phase Complex.I p.snd - phase 0 p.snd = phase Complex.I p.snd
    rw [map_zero, LinearMap.zero_apply, sub_zero]
  rw [h, norm_toLp_snd, norm_phase, Complex.norm_I, mul_one]
  exact WithLp.norm_snd_le _ p

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} (g : boundedGaugeGroup D.metric.cylinder)

private theorem continuous_gaugeForm :
    Continuous (gaugeForm D.metric.cylinder fun p => (g.1 p : ℂ)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Complex.continuous_im.comp
    ((g.2.1.continuous.inv₀ fun p => (g.1 p).coe_ne_zero).mul (continuous_iff_continuousAt.2
      fun p => (contMDiffAt_frameDeriv (((isLocalFrameOn_cylinderFrame
        D.isLocalFrameOn).contMDiffOn i).contMDiffAt univ_mem) (g.2.1 p)).continuousAt)))

/-- The terms of order zero which a gauge transformation gives. -/
private def turnField (p : ℝ × D.Slice) : SlicePair →L[ℝ] SlicePair :=
  combination (fun i => cylinderSymbol slicePairSymbol i ∘L spinI)
    (gaugeForm D.metric.cylinder (fun p => (g.1 p : ℂ)) p)

section Smooth

variable {w : ℝ × D.Slice → SlicePair} (hw : D.pairs.cylinder.IsSmooth w)
include hw

private theorem isSmooth_turn : D.pairs.cylinder.IsSmooth fun p => turnTriple (g.1 p) (w p) := by
  obtain ⟨C, hC⟩ := exists_isJetField D.spinc g
  exact D.isParallel_slicePair.isSmooth (hC.isSmooth (D.isParallel_slicePair.symm.isSmooth hw))

/-- The derivatives of a transform over the cylinder. -/
private theorem deriv_turn (p : ℝ × D.Slice) (i : Fin 4) :
    D.pairs.cylinder.deriv i (fun q => turnTriple (g.1 q) (w q)) p =
      turnTriple (g.1 p) (D.pairs.cylinder.deriv i w p) +
        gaugeForm D.metric.cylinder (fun q => (g.1 q : ℂ)) p i •
          spinI (turnTriple (g.1 p) (w p)) := by
  obtain ⟨C, hC⟩ := exists_isJetField D.spinc g
  obtain ⟨w, rfl⟩ : ∃ u : ℝ × D.Slice → PairSpace, (fun p => slicePair (u p)) = w :=
    ⟨fun p => slicePair.symm (w p), funext fun p => slicePair.apply_symm_apply _⟩
  have h0 : D.spinc.pairs.IsSmooth w := by
    have h := D.isParallel_slicePair.symm.isSmooth hw
    exact (congrArg D.spinc.pairs.IsSmooth (funext fun p => slicePair.symm_apply_apply _)).mp h
  have h1 := D.isParallel_slicePair.deriv ((hC.isSmooth h0).isDiffAt p) i
  have h2 := D.isParallel_slicePair.deriv (h0.isDiffAt p) i
  have h3 := congrArg slicePair (deriv_turnPair g (h0.isDiffAt p) i)
  rw [map_add, map_smul, ← turnTriple_slicePair, ← spinI_turnTriple] at h3
  exact (congrArg (D.pairs.cylinder.deriv i · p) (funext fun q => turnTriple_slicePair (g.1 q)
    (w q))).trans (h1.trans (h3.trans (congrArg (turnTriple (g.1 p) · + _) h2.symm)))

/-- The operator of order one over the cylinder. -/
private theorem sum_deriv_eq (p : ℝ × D.Slice) :
    ∑ i, cylinderSymbol slicePairSymbol i (D.pairs.cylinder.deriv i w p) =
      D.pairs.cylinder.deriv 0 w p +
        D.isParallelSymbol_slicePairSymbol.operator (hw.path p.1) p.2 := by
  rw [Fin.sum_univ_succ, IsParallelSymbol.operator_apply]
  exact congrArg (D.pairs.cylinder.deriv 0 w p + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (slicePairSymbol i) (MetricBundle.cylinder_deriv_succ (hw.isDiffAt p) i))

private theorem isSmooth_sum_deriv : D.pairs.cylinder.IsSmooth fun p =>
    ∑ i, cylinderSymbol slicePairSymbol i (D.pairs.cylinder.deriv i w p) :=
  (congrArg D.pairs.cylinder.IsSmooth (funext (sum_deriv_eq hw))).mpr
    (hw.cylinder_deriv_zero.add (D.isParallelSymbol_slicePairSymbol.isSmooth_operator_path hw))

/-- Gauge transformations change the operator of order one by a term of order zero. -/
private theorem sum_deriv_turn (p : ℝ × D.Slice) : ∑ i, cylinderSymbol slicePairSymbol i
    (D.pairs.cylinder.deriv i (fun q => turnTriple (g.1 q) (w q)) p) =
      turnTriple (g.1 p) (∑ i, cylinderSymbol slicePairSymbol i (D.pairs.cylinder.deriv i w p)) +
        turnField g p (turnTriple (g.1 p) (w p)) := by
  rw [turnField, combination_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_turn g hw, map_add, map_smul, cylinderSymbol_turnTriple]
  rfl

private theorem isSmooth_turnField : D.pairs.cylinder.IsSmooth fun p => turnField g p (w p) := by
  have h1 := isSmooth_turn g⁻¹ hw
  have h2 : (fun p => turnTriple (g.1 p) (turnTriple (g⁻¹.1 p) (w p))) = w :=
    funext fun p => turnTriple_turnTriple_inv _ _
  have h3 := sum_deriv_turn g h1
  rw [h2] at h3
  refine (congrArg D.pairs.cylinder.IsSmooth (funext fun p => ?_)).mpr
    ((isSmooth_sum_deriv hw).sub (isSmooth_turn g (isSmooth_sum_deriv h1)))
  exact eq_sub_of_add_eq' ((congrArg (_ + turnField g p ·) (congrFun h2 p)).symm.trans (h3 p).symm)

private theorem path_sum_deriv (t : ℝ) : (isSmooth_sum_deriv hw).path t =
    hw.cylinder_deriv_zero.path t + D.isParallelSymbol_slicePairSymbol.operator (hw.path t) :=
  DFunLike.ext _ _ fun y => sum_deriv_eq hw (t, y)

private theorem path_turn (t : ℝ) : (isSmooth_turn g hw).cylinder_deriv_zero.path t +
    D.isParallelSymbol_slicePairSymbol.operator ((isSmooth_turn g hw).path t) =
      (isSmooth_turn g (isSmooth_sum_deriv hw)).path t +
        (isSmooth_turnField g (isSmooth_turn g hw)).path t :=
  DFunLike.ext _ _ fun y => (sum_deriv_eq (isSmooth_turn g hw) (t, y)).symm.trans
    (sum_deriv_turn g hw (t, y))

end Smooth

/-- Gauge transformations over the cylinder as paths of terms. -/
private theorem exists_turnPath : ∃ B : ℝ →ᵇ D.ZeroTerm,
    (∀ w (hw : D.pairs.cylinder.IsSmooth w) t,
      B t (hw.path t) = ((isSmooth_turn g hw).path t : SmoothSection D.pairs)) ∧
    ∀ f, D.pairs.sliceTerm B f =ᵐ[D.metric.cylinder.volume] fun p => turnTriple (g.1 p) (f p) :=
  exists_path (Z := fun p => turnTriple (g.1 p))
    (continuous_const.clm_comp ((continuous_turnPair.comp g.2.1.continuous).clm_comp
      continuous_const)) zero_le_one (fun p => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun q => (norm_turnTriple (g.1 p) q).trans_le (one_mul _).ge) fun _ => isSmooth_turn g

section Slices

variable {h : D.turns} {t : ℝ} (hg : ∀ y, g.1 (t, y) = h.1 y)
include hg

private theorem path_turn_comp_snd (v : SmoothSection D.pairs) :
    (isSmooth_turn g v.isSmooth.comp_snd).path t = D.turnSection h v :=
  DFunLike.ext _ _ fun y => congrArg (fun z : Circle => turnTriple z (v y)) (hg y)

/-- The terms for a gauge transformation over a slice. -/
private theorem turnPath_eq {B : ℝ →ᵇ D.ZeroTerm} (hB : ∀ w (hw : D.pairs.cylinder.IsSmooth w) t,
      B t (hw.path t) = ((isSmooth_turn g hw).path t : SmoothSection D.pairs))
    (x : Completion (SmoothSection D.pairs)) : B t x = completionCongr (D.turnSection h) x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    exact (hB _ v.isSmooth.comp_snd t).trans
      ((congrArg _ (path_turn_comp_snd g hg v)).trans (completionCongr_coe _ _).symm)

end Slices

private theorem deriv_comp_snd (v : SmoothSection D.pairs) (p : ℝ × D.Slice) :
    D.pairs.cylinder.deriv 0 (fun p => v p.2) p = 0 :=
  (MetricBundle.cylinder_deriv_zero (v.isSmooth.comp_snd.isDiffAt p)).trans
    (deriv_const p.1 (v p.2))

private theorem path_comp_snd (v : SmoothSection D.pairs) (t : ℝ) :
    v.isSmooth.comp_snd.cylinder_deriv_zero.path t +
      D.isParallelSymbol_slicePairSymbol.operator (v.isSmooth.comp_snd.path t) =
        D.isParallelSymbol_slicePairSymbol.operator v :=
  (congrArg (· + D.isParallelSymbol_slicePairSymbol.operator v) (DFunLike.ext _ _ fun y =>
    deriv_comp_snd v (t, y))).trans (zero_add _)

section Terms

variable {g} {B c c' : ℝ →ᵇ D.ZeroTerm} (hB : ∀ w (hw : D.pairs.cylinder.IsSmooth w) t,
    B t (hw.path t) = ((isSmooth_turn g hw).path t : SmoothSection D.pairs))
  (hc : ∀ w (hw : D.pairs.cylinder.IsSmooth w) t, c' t ((isSmooth_turn g hw).path t) =
    B t (c t (hw.path t)) - (isSmooth_turnField g (isSmooth_turn g hw)).path t)
include hB hc

/-- The operators over the slices at a transform. -/
private theorem path_turn_add {w : ℝ × D.Slice → SlicePair} (hw : D.pairs.cylinder.IsSmooth w)
    (t : ℝ) : (((isSmooth_turn g hw).cylinder_deriv_zero.path t +
      D.isParallelSymbol_slicePairSymbol.operator ((isSmooth_turn g hw).path t) :
        SmoothSection D.pairs) : Completion (SmoothSection D.pairs)) +
          c' t ((isSmooth_turn g hw).path t) =
      B t (((hw.cylinder_deriv_zero.path t +
        D.isParallelSymbol_slicePairSymbol.operator (hw.path t) : SmoothSection D.pairs) :
          Completion (SmoothSection D.pairs)) + c t (hw.path t)) := by
  rw [path_turn g hw, hc _ hw, ← path_sum_deriv hw, map_add, hB, Completion.coe_add,
    add_add_sub_cancel]

/-- The operators over the cylinder at smooth pairs. -/
private theorem line_turnJets_of_isJet (hB' : ∀ f, D.pairs.sliceTerm B f
      =ᵐ[D.metric.cylinder.volume] fun p => turnTriple (g.1 p) (f p))
    {v : D.spinc.pairs.jets} {u : ℝ × D.Slice → PairSpace} (hv : D.spinc.pairs.IsJet v.1 u) :
    D.line c' (turnJets D.spinc g v) = turnLp g (D.line c v) := by
  have hw := isJet_pairJets hv
  have hw' : D.pairs.cylinder.IsJet (D.pairJets (turnJets D.spinc g v)).1
      fun p => turnTriple (g.1 p) (slicePair (u p)) :=
    (congrArg (D.pairs.cylinder.IsJet _) (funext fun p => turnTriple_slicePair _ _)).mpr
      (isJet_pairJets (isJet_turnJets g hv))
  have h1 : D.pairs.evolution slicePairSymbol c' (D.pairJets (turnJets D.spinc g v)) =
      D.pairs.sliceTerm B (D.pairs.evolution slicePairSymbol c (D.pairJets v)) := by
    refine D.pairs.sliceEquiv.injective (Lp.ext ?_)
    filter_upwards [D.isParallelSymbol_slicePairSymbol.coeFn_sliceEquiv_evolution
      inner_slicePairSymbol slicePairSymbol_slicePairSymbol (B := c') hw',
      D.isParallelSymbol_slicePairSymbol.coeFn_sliceEquiv_evolution inner_slicePairSymbol
        slicePairSymbol_slicePairSymbol (B := c) hw, D.pairs.coeFn_sliceEquiv_sliceTerm B
          (D.pairs.evolution slicePairSymbol c (D.pairJets v))] with t h1 h2 h3
    exact h1.trans ((path_turn_add hB hc hw.isSmooth t).trans (h3.trans (congrArg (B t) h2)).symm)
  have h2 : D.pairLp (turnLp g (D.line c v)) = D.pairs.sliceTerm B (D.pairLp (D.line c v)) := by
    refine Lp.ext ?_
    filter_upwards [hB' (D.pairLp (D.line c v)), coeFn_pairLp (D.line c v),
      coeFn_pairLp (turnLp g (D.line c v)), coeFn_turnLp g (D.line c v)] with p h1 h2 h3 h4
    rw [h1, h2, h3, h4, turnTriple_slicePair]
  exact D.pairLp.injective ((evolution_pairJets c' _).symm.trans
    (h1.trans ((congrArg _ (evolution_pairJets c v)).trans h2.symm)))

variable {h : D.turns} {t : ℝ} (hg : ∀ y, g.1 (t, y) = h.1 y)
include hg

private theorem sub_turnTerm_apply (v : SmoothSection D.pairs) :
    c' t (D.turnSection h v) - turnTerm h (c t) (D.turnSection h v) =
      -(((isSmooth_turn g v.isSmooth.comp_snd).cylinder_deriv_zero.path t : SmoothSection D.pairs) :
        Completion (SmoothSection D.pairs)) := by
  have h1 := path_turn_add hB hc v.isSmooth.comp_snd t
  rw [path_comp_snd, turnPath_eq g hg hB, path_turn_comp_snd g hg, Completion.coe_add] at h1
  have h2 := carriesTerm_turnTerm h (c t) v
  rw [add_comm (c t v)] at h2
  exact sub_eq_neg_of_add_eq h1 h2

/-- The terms are those of the gauge transformations of the slices, up to the derivative in the
time. -/
private theorem norm_sub_turnTerm_le {K : ℝ}
    (hK : ∀ y, |gaugeForm D.metric.cylinder (fun p => (g.1 p : ℂ)) (t, y) 0| ≤ K) :
    ‖c' t - turnTerm h (c t)‖ ≤ K := by
  refine norm_term_le ((abs_nonneg _).trans (hK (Classical.arbitrary _))) fun v => ?_
  obtain ⟨v, rfl⟩ := (D.turnSection h).surjective v
  have h1 := congrArg norm (sub_turnTerm_apply hB hc hg v)
  rw [norm_neg, Completion.norm_coe] at h1
  refine h1.trans_le (SmoothSection.norm_le_mul fun y => ?_)
  have h2 := deriv_turn g v.isSmooth.comp_snd (t, y) 0
  rw [deriv_comp_snd, map_zero, zero_add] at h2
  refine (congrArg norm h2).trans_le ((norm_smul _ _).trans_le (mul_le_mul (hK y)
    ((norm_spinI_apply_le _).trans_eq ?_) (norm_nonneg _) ((abs_nonneg _).trans (hK y))))
  exact congrArg (fun z : Circle => ‖turnTriple z (v y)‖) (hg y)

end Terms

/-- **Operators over the cylinder are carried along** by bounded gauge transformations. -/
theorem exists_line_turnJets (c : ℝ →ᵇ D.ZeroTerm) : ∃ c' : ℝ →ᵇ D.ZeroTerm,
    (∀ v, D.line c' (turnJets D.spinc g v) = turnLp g (D.line c v)) ∧
      ∀ (h : D.turns) (t C : ℝ), (∀ y, g.1 (t, y) = h.1 y) →
        (∀ y, |gaugeForm D.metric.cylinder (fun p => (g.1 p : ℂ)) (t, y) 0| ≤ C) →
          ‖c' t - turnTerm h (c t)‖ ≤ C := by
  by_contra hG
  obtain ⟨B, hB, hB'⟩ := exists_turnPath g
  obtain ⟨R, hR, -⟩ := exists_turnPath g⁻¹
  obtain ⟨C, hC⟩ := g.2.2
  obtain ⟨Q, hQ, -⟩ := exists_path (F := D.pairs) (Z := turnField g)
    ((continuous_combination _).comp (continuous_gaugeForm g)) (C := |C| * ∑ i : Fin 4,
      ‖cylinderSymbol slicePairSymbol i ∘L spinI‖) (by positivity)
    (fun p => norm_combination_le _ ((hC p).trans (le_abs_self C))) fun _ => isSmooth_turnField g
  have hc (w) (hw : D.pairs.cylinder.IsSmooth w) (t : ℝ) :
      (B * c * R - Q) t ((isSmooth_turn g hw).path t) =
        B t (c t (hw.path t)) - (isSmooth_turnField g (isSmooth_turn g hw)).path t := by
    have h1 : (isSmooth_turn g⁻¹ (isSmooth_turn g hw)).path t = hw.path t :=
      DFunLike.ext _ _ fun y => by simpa using turnTriple_turnTriple_inv (g.1 (t, y))⁻¹ (w (t, y))
    show B t (c t (R t _)) - Q t _ = _
    rw [hR, hQ, h1]
  exact hG ⟨B * c * R - Q, fun v => MetricBundle.jets_induction (P := fun v =>
    D.line (B * c * R - Q) (turnJets D.spinc g v) = turnLp g (D.line c v))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun v u _ hv => line_turnJets_of_isJet hB hc hB'
        hv) v, fun h t K hg hK => norm_sub_turnTerm_le hB hc hg hK⟩

/-- Gauge transformations for phases carry the operators over the cylinder along. -/
theorem Phase.exists_line_turnJets (η : D.Phase) (c : ℝ →ᵇ D.ZeroTerm) : ∃ c' : ℝ →ᵇ D.ZeroTerm,
    (∀ v, D.line c' (turnJets D.spinc η.gauge v) = turnLp η.gauge (D.line c v)) ∧
      ∀ t C, (∀ y, |deriv (fun s => η.toFun s y) t| ≤ C) →
        ‖c' t - turnTerm (η.turn t) (c t)‖ ≤ C := by
  obtain ⟨c', h1, h2⟩ := SliceDatum.exists_line_turnJets η.gauge c
  refine ⟨c', h1, fun t C hC => h2 (η.turn t) t C (fun _ => rfl) fun y => ?_⟩
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) (fun p : ℝ × D.Slice => η.toFun p.1 p.2)
      (t, y) := η.contMDiff.mdifferentiableAt (by simp)
  have h4 : (fun p : ℝ × D.Slice => (η.gauge.1 p : ℂ)) =
      fun p => Complex.exp (η.toFun p.1 p.2 * Complex.I) := funext fun p => Circle.coe_exp _
  rw [h4, gaugeForm_exp h3 0]
  exact (congrArg abs (frameDeriv_cylinderFrame_zero h3)).trans_le (hC y)

end SliceDatum

end MonopoleKnot

end FurtherProofs
