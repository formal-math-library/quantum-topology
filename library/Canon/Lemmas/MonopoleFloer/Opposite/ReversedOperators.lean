/-
Operators over a cylinder which is read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Reversal

/-!
# Operators over a cylinder which is read backwards

If the time of a cylinder runs backwards and the frame of the slice is the opposite one, the
operators `d/dt + D + c(t)` become the negative ones of the same kind.  Gauge transformations of the
slice and the complex structures are kept.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.sliceTerm_reverse`: terms of order zero.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.coeFn_sliceEquiv`: paths of sections.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.line_apply`: **the operators**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.jetTurns`: gauge transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.jetsI`: the complex structures.
-/

open scoped ContDiff BoundedContinuousFunction
open MeasureTheory UniformSpace WithLp
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T T' : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {P : V → V}
  {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F'}
  {b : Lp V 2 T.cylinder.volume →L[ℝ] Lp V 2 T'.cylinder.volume}
  (hU : ∀ v y, U v y = P (v y))
  (hb : ∀ (f : Lp V 2 T.cylinder.volume) (u : ℝ × N → V), F.cylinder.IsSmooth u →
    f =ᵐ[T.cylinder.volume] u → F'.cylinder.IsSmooth (fun p => P (u (-p.1, p.2))) ∧
      b f =ᵐ[T'.cylinder.volume] fun p => P (u (-p.1, p.2)))

include hU hb

/-- Paths of sections which are read backwards. -/
theorem coeFn_sliceEquiv_reverse (f : Lp V 2 T.cylinder.volume) :
    F'.sliceEquiv (b f) =ᵐ[volume] fun t => completionCongr U (F.sliceEquiv f (-t)) := by
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  let R := (Lp.compMeasurePreservingₗᵢ ℝ (E := Completion (SmoothSection F)) (p := 2) Neg.neg
    hn).toContinuousLinearMap
  let A := (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap
  have hR (g : Lp (Completion (SmoothSection F)) 2 (volume : Measure ℝ)) :
      A.compLpL 2 volume (R g) =ᵐ[volume] fun t => completionCongr U (g (-t)) := by
    filter_upwards [A.coeFn_compLpL (p := 2) (R g), Lp.coeFn_compMeasurePreserving g hn]
      with t h1 h2
    exact h1.trans (congrArg A h2)
  suffices h : F'.sliceEquiv (b f) = A.compLpL 2 volume (R (F.sliceEquiv f)) by
    rw [h]
    exact hR _
  refine ((denseRange_jetValue F.cylinder).comp denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on (p := fun f => F'.sliceEquiv (b f) =
      A.compLpL 2 volume (R (F.sliceEquiv f))) f (isClosed_eq (by fun_prop) (by fun_prop))
        fun w => Lp.ext ?_
  have hw := isJet_smoothJet w
  obtain ⟨h1, h2⟩ := hb _ _ hw.isSmooth hw.fst_ae_eq
  filter_upwards [h1.coeFn_sliceEquiv h2, hR (F.sliceEquiv (F.cylinder.jetValue
    (F.cylinder.smoothJet w))), hn.quasiMeasurePreserving.ae
      (hw.isSmooth.coeFn_sliceEquiv hw.fst_ae_eq)] with t h3 h4 h5
  refine h3.trans (Eq.trans ?_ ((congrArg (completionCongr U) h5).symm.trans h4.symm))
  refine Eq.trans (congrArg _ (DFunLike.ext _ _ fun y => ?_))
    (completionCongr_coe U (hw.isSmooth.path (-t))).symm
  exact (hU (hw.isSmooth.path (-t)) y).symm

/-- **Terms of order zero** over a cylinder which is read backwards. -/
theorem sliceTerm_reverse
    {c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {c' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    (hc : ∀ t, c' t = -termCongr U (c (-t))) (f : Lp V 2 T.cylinder.volume) :
    F'.sliceTerm c' (b f) = -b (F.sliceTerm c f) := by
  refine F'.sliceEquiv.injective (Lp.ext ?_)
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [map_neg]
  filter_upwards [coeFn_sliceEquiv_sliceTerm c' (b f), coeFn_sliceEquiv_reverse hU hb f,
    coeFn_sliceEquiv_reverse hU hb (F.sliceTerm c f), hn.quasiMeasurePreserving.ae
      (coeFn_sliceEquiv_sliceTerm c f), Lp.coeFn_neg (F'.sliceEquiv (b (F.sliceTerm c f)))]
    with t h1 h2 h3 h4 h5
  rw [h1, h2, h5, Pi.neg_apply, h3, h4, hc, neg_apply, termCongr_apply]

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Pairs over the cylinder and triples are read in the opposite frame in the same way. -/
theorem slicePair_pairReverse (q : PairSpace) :
    slicePair (pairReverse q) = slicePairReverse (slicePair q) :=
  ofLp_injective 2 (Prod.ext (map_neg (consForm 3 ℝ).symm q.fst) rfl)

/-- The symbol does not depend on the orientation. -/
private theorem pairSymbol_pairReverse (i : Fin 4) (q : PairSpace) :
    pairSymbol i (pairReverse q) = pairReverse (pairSymbol i q) :=
  ofLp_injective 2 (Prod.ext (map_neg (valueSymbol ℝ i) q.fst) rfl)

/-- The complex structure does not depend on the orientation. -/
private theorem pairI_pairReverse (q : PairSpace) :
    pairI (pairReverse q) = pairReverse (pairI q) := by
  refine slicePair.injective ?_
  rw [slicePair_pairI, slicePair_pairReverse, slicePair_pairReverse, slicePair_pairI]
  exact ofLp_injective 2 (Prod.ext (map_neg (formI ℝ) (slicePair q).fst) rfl)

namespace SliceDatum

variable {D : SliceDatum} {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs}
  {a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets}
  {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 D.opposite.metric.cylinder.volume} (h : D.IsReversal U a b)

/-- The operators over the cylinder are sums of a part of order one and one of order zero. -/
private theorem line_eq_add (D : SliceDatum) (c : ℝ →ᵇ D.ZeroTerm) (K : D.spinc.pairs.jets) :
    D.line c K = D.spinc.pairs.diracOperator pairSymbol 0 K +
      D.pairLp.symm (D.pairs.sliceTerm c (D.pairLp (D.spinc.pairs.jetValue K))) :=
  MetricBundle.diracOperator_eq_add K

include h

/-- Smooth paths of triples which are read backwards. -/
private theorem IsReversal.isSmooth_and_ae_eq {f : Lp SlicePair 2 D.metric.cylinder.volume}
    {u : ℝ × D.Slice → SlicePair} (hu : D.pairs.cylinder.IsSmooth u)
    (hf : f =ᵐ[D.metric.cylinder.volume] u) :
    D.opposite.pairs.cylinder.IsSmooth (fun p => slicePairReverse (u (-p.1, p.2))) ∧
      D.opposite.pairLp (b (D.pairLp.symm f)) =ᵐ[D.opposite.metric.cylinder.volume]
        fun p => slicePairReverse (u (-p.1, p.2)) := by
  have h0 (q : SlicePair) : slicePair (pairReverse (slicePair.symm q)) = slicePairReverse q := by
    rw [slicePair_pairReverse, slicePair.apply_symm_apply]
  constructor
  · have h1 := D.opposite.isParallel_slicePair.isSmooth
      (isSmooth_reverse (D.isParallel_slicePair.symm.isSmooth hu))
    exact (congrArg D.opposite.pairs.cylinder.IsSmooth (funext fun p => h0 _)).mp h1
  · obtain ⟨g, rfl⟩ := D.pairLp.surjective f
    rw [D.pairLp.symm_apply_apply]
    filter_upwards [coeFn_pairLp (b g), h.coeFn_lp g, ae_reverse (coeFn_pairLp g),
      ae_reverse hf] with p h1 h2 h3 h4
    rw [h1, h2, slicePair_pairReverse, ← h3, h4]

/-- **Paths of triples** which are read backwards. -/
theorem IsReversal.coeFn_sliceEquiv (f : Lp SlicePair 2 D.metric.cylinder.volume) :
    D.opposite.pairs.sliceEquiv (D.opposite.pairLp (b (D.pairLp.symm f))) =ᵐ[volume]
      fun t => completionCongr U (D.pairs.sliceEquiv f (-t)) :=
  MetricBundle.coeFn_sliceEquiv_reverse (P := slicePairReverse)
    (b := D.opposite.pairLp.toContinuousLinearMap ∘L b.toContinuousLinearMap ∘L
      D.pairLp.symm.toContinuousLinearMap) h.section_apply
        (fun _ _ hu hf => h.isSmooth_and_ae_eq hu hf) f

/-- The parts of order one. -/
private theorem IsReversal.diracOperator_apply (K : D.spinc.pairs.jets) :
    D.opposite.spinc.pairs.diracOperator pairSymbol 0 (a K) =
      -b (D.spinc.pairs.diracOperator pairSymbol 0 K) := by
  refine MetricBundle.jets_induction (P := fun K =>
    D.opposite.spinc.pairs.diracOperator pairSymbol 0 (a K) =
      -b (D.spinc.pairs.diracOperator pairSymbol 0 K)) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K u _ hu => Lp.ext ?_) K
  filter_upwards [(h.isJet hu).coeFn_diracOperator pairSymbol,
    Lp.coeFn_neg (b (D.spinc.pairs.diracOperator pairSymbol 0 K)),
    h.coeFn_lp (D.spinc.pairs.diracOperator pairSymbol 0 K),
    ae_reverse (hu.coeFn_diracOperator pairSymbol)] with p h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, h4, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_reverse hu.isSmooth, map_neg, pairSymbol_pairReverse]

/-- The parts of order zero. -/
private theorem IsReversal.sliceTerm_apply {c : ℝ →ᵇ D.ZeroTerm} {c' : ℝ →ᵇ D.opposite.ZeroTerm}
    (hc : ∀ t, c' t = -termCongr U (c (-t))) (f : Lp SlicePair 2 D.metric.cylinder.volume) :
    D.opposite.pairs.sliceTerm c' (D.opposite.pairLp (b (D.pairLp.symm f))) =
      -D.opposite.pairLp (b (D.pairLp.symm (D.pairs.sliceTerm c f))) :=
  MetricBundle.sliceTerm_reverse (P := slicePairReverse)
    (b := D.opposite.pairLp.toContinuousLinearMap ∘L b.toContinuousLinearMap ∘L
      D.pairLp.symm.toContinuousLinearMap) h.section_apply
        (fun _ _ hu hf => h.isSmooth_and_ae_eq hu hf) hc f

/-- **The operators over the cylinder** which is read backwards. -/
theorem IsReversal.line_apply {c : ℝ →ᵇ D.ZeroTerm} {c' : ℝ →ᵇ D.opposite.ZeroTerm}
    (hc : ∀ t, c' t = -termCongr U (c (-t))) (K : D.spinc.pairs.jets) :
    D.opposite.line c' (a K) = -b (D.line c K) := by
  have h1 : D.opposite.pairs.sliceTerm c' (D.opposite.pairLp (b (D.spinc.pairs.jetValue K))) =
      -D.opposite.pairLp (b (D.pairLp.symm (D.pairs.sliceTerm c
        (D.pairLp (D.spinc.pairs.jetValue K))))) :=
    (congrArg (fun f => D.opposite.pairs.sliceTerm c' (D.opposite.pairLp (b f)))
      (D.pairLp.symm_apply_apply (D.spinc.pairs.jetValue K))).symm.trans (h.sliceTerm_apply hc _)
  refine (line_eq_add D.opposite c' (a K)).trans (Eq.trans ?_
    (congrArg (fun f => -b f) (line_eq_add D c K)).symm)
  refine Eq.trans (congrArg₂ (· + ·) (h.diracOperator_apply K) ?_)
    ((neg_add _ _).symm.trans (congrArg Neg.neg (map_add b _ _).symm))
  refine (congrArg (fun f => D.opposite.pairLp.symm (D.opposite.pairs.sliceTerm c'
    (D.opposite.pairLp f))) (h.jetValue_jets K)).trans ((congrArg D.opposite.pairLp.symm h1).trans
      ((map_neg D.opposite.pairLp.symm _).trans (congrArg Neg.neg ?_)))
  exact D.opposite.pairLp.symm_apply_apply _

/-- Gauge transformations of square integrable pairs. -/
theorem IsReversal.lpTurns (g : D.turns) (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    b (D.lpTurns g f) = D.opposite.lpTurns g (b f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_lp (D.lpTurns g f), coeFn_lpTurns (N := D.opposite) g (b f),
    h.coeFn_lp f, ae_reverse (coeFn_lpTurns g f)] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

/-- Gauge transformations of pairs of class `L²_1`. -/
theorem IsReversal.jetTurns (g : D.turns) (K : D.spinc.pairs.jets) :
    a (D.jetTurns g K) = D.opposite.jetTurns g (a K) := by
  refine D.opposite.spinc.pairs.injective_jetValue ?_
  rw [h.jetValue_jets, jetValue_jetTurns, h.lpTurns, ← h.jetValue_jets]
  exact (jetValue_jetTurns (N := D.opposite) g (a K)).symm

/-- The complex structure of square integrable pairs. -/
theorem IsReversal.lpI (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    b (D.lpI f) = D.opposite.lpI (b f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_lp (D.lpI f), coeFn_lpI (b f), h.coeFn_lp f, ae_reverse (coeFn_lpI f)]
    with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, pairI_pairReverse]

/-- The complex structure of pairs of class `L²_1`. -/
theorem IsReversal.jetsI (K : D.spinc.pairs.jets) : a (D.jetsI K) = D.opposite.jetsI (a K) := by
  refine D.opposite.spinc.pairs.injective_jetValue ?_
  rw [h.jetValue_jets, jetValue_jetsI, jetValue_jetsI, h.jetValue_jets, h.lpI]

end SliceDatum

end FurtherProofs.MonopoleKnot
