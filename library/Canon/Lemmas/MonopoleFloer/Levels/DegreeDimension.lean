/-
The dimension of monopoles and the degrees of their limits.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LargeSpinors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.LargeSpinors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Neck

/-!
# The dimension and the degrees

On a four-manifold with cylindrical ends, take a field which is a large constant spinor on the ends.
The dimension at another field is the index of the linearised equations without perturbation at the
first one, plus the sum of the spectral flows from the large constant spinors to the limits of the
second field on the ends, and these flows are the degrees of the limits.  If there is a positive
spinor of length one which is constant on the ends, then the linearised equations at large multiples
of it are an isomorphism, so the index is zero.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.unperturbed`: the equations without perturbation.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.hasDimension_of_boundedFlow`: **the dimension**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.hasDimension_of_hasDegree`: the dimension if
  there is a spinor of length one.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory MonopoleFloer Module Filter
open FurtherProofs.PropertyP (IsLayered)
open FarTopology.InstantonClosed (boundedFlow diracL isFrameChange_one)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}

/-- The end without the perturbation of its slices. -/
def End.unperturbed (e : S.End) : S.End where
  datum := e.datum.unperturbed
  times := e.times
  map := e.map
  source_map := e.source_map
  isIdentification_plus := e.isIdentification_plus
  isIdentification_minus := e.isIdentification_minus
  sign := e.sign
  sign_mul_self := e.sign_mul_self
  mem_times := e.mem_times

variable (S) in
/-- **The equations without perturbation.** -/
def unperturbed : S.Family Unit where
  metric _ := 1
  isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
  core := ∅
  isCompact_core := isCompact_empty
  metric_eq_one _ _ _ := rfl
  form _ := 0
  contMDiffOn_form k := contMDiffOn_const.congr fun z _ => map_zero (S.targets.turn k z.2)
  isForm _ _ := ⟨rfl, rfl⟩
  form_eq_zero _ _ _ := rfl
  Index := Empty
  neckTerm := Empty.elim
  coefficient := Empty.elim
  contDiff_coefficient m := m.elim
  support_subset m := m.elim
  isSeparated _ _ := .inl (.of_forall fun _ => rfl)

private theorem unperturbed_term (v : M → PairSpace) : S.unperturbed.term () v = 0 :=
  funext fun _ => (zero_add _).trans (Finset.sum_eq_zero fun m _ => m.elim)

private theorem isAdapted_unperturbed (Φ : κ → S.End) :
    S.unperturbed.IsAdapted fun k => (Φ k).unperturbed := by
  refine ⟨0, fun k _ v _ _ _ => (congrFun (unperturbed_term v) _).trans (Eq.symm ?_)⟩
  rw [Neck.term]
  split_ifs
  · refine smul_eq_zero_of_right _ (norm_le_zero_iff.1
      (((Φ k).datum.norm_pathEquiv_zero_le (fun _ => 0) _).trans ?_))
    simp
  · rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {τ : M → ℝ}
  {Φ : κ → S.End} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
  {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} {u v : M → PairSpace} {R R' : ℝ}
include h

/-- Far out on the ends the linearised equations without perturbation are those of the slices. -/
private theorem isEndOperator_unperturbed (hu : S.pairs.IsSmooth u)
    (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume) :
    ∃ R' > 0, IsEndOperator τ (fun k => (Φ k).toMetricEnd)
      (fun k => (Φ k).datum.unperturbed.hessian (hx k)) R' slicePair slicePair
        (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm)) := by
  have hB : S.unperturbed.IsTermDeriv () u 0 := fun J w _ => by
    filter_upwards [Lp.coeFn_zero PairSpace 2 T.volume] with y hy
    simp only [unperturbed_term]
    rw [zero_apply, hy]
    exact hasDerivAt_const _ _
  have h1 := hB.isEndOperator (Φ := fun k => (Φ k).unperturbed) h (isAdapted_unperturbed Φ) hu hx
    hux hm
  rwa [add_zero] at h1

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype κ] {Λ Ψ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  {P : S.Family Λ} {l : Λ} {C : Λ → (M → PairSpace) → Ψ} {d : κ → ℤ}

section Constant

variable (hP : P.IsAdapted Φ) (hx : ∀ k, (Φ k).datum.IsNondegenerate (x k)) {w : M → PairSpace}
  (hw : S.pairs.IsSmooth w) {t : ℝ}
  (hwt : ∀ k s, R' < (Φ k).sign * s →
    (Φ k).time w s = 0 ∧ (Φ k).slice w s = (0, fun _ => (t : ℍ[ℝ])))
  (ht : ∀ k,
    ∀ hs : IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field (Φ k).datum.Slice),
      ∃ c > 0, IsSliceOperator ((Φ k).datum.unperturbed.hessian hs)
        ((Φ k).datum.unperturbed.hessian hs) c)
  (hd : ∀ k, boundedFlow (SeibergWitten.jetValue (Φ k).datum.isLocalFrameOn SpinorPair)
    (diracL (Φ k).datum.isLocalFrameOn sliceSymbol _ isFrameChange_one) ((Φ k).datum.zeroPart (x k))
      ((Φ k).datum.unperturbed.zeroPart (0, fun _ => (t : ℍ[ℝ]))) = d k)
  (hmw : MemLp (fun y => (pairProduct (w y)).toContinuousLinearMap) ∞ T.volume)
include hP hx hw hwt ht hd

/-- The index at a field which is constant far out. -/
private theorem Family.IsTermDeriv.index_eq (hu : S.pairs.IsSmooth u)
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} (hB : P.IsTermDeriv l u B)
    (hτ : IsLayered τ B)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume) :
    ((S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).toLinearMap.index : ℝ) =
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hmw)).toLinearMap.index -
        ∑ k, (Φ k).sign * d k := by
  have hc (k : κ) :
      IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field (Φ k).datum.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨r, hr, h4⟩ := isEndOperator_unperturbed h hw hc hwt hmw
  obtain ⟨r', hr', h5⟩ := hB.isEndOperator h hP hu (fun k => (hx k).1.smooth) hux hm
  choose K hK using fun k =>
    SliceDatum.exists_isExtension_hessian (D := (Φ k).datum.unperturbed) (hc k)
  choose K' hK' using fun k => SliceDatum.exists_isExtension_hessian (hx k).1.smooth
  choose c hc0 hD using fun k => ht k (hc k)
  choose c' hc' hD' using fun k => SliceDatum.exists_isSliceOperator_hessian (hx k).1 (hx k).2
  obtain ⟨b, ⟨hb, hb'⟩, hb0⟩ := (((eventually_all.2 fun k => Ioo_mem_nhdsGT (hc0 k)).and
    (eventually_all.2 fun k => Ioo_mem_nhdsGT (hc' k))).and self_mem_nhdsWithin).exists
  have h6 := S.isParallelSymbol_pairSymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_pairSymbol h (fun k => (Φ k).isSliceBundle_pairs)
    (fun k => (Φ k).isSliceBundle_targets) (fun p => congrArg slicePair (pairSymbol_zero p))
    (fun k => (Φ k).datum.isParallelSymbol_slicePairSymbol)
    (fun i p => (slicePairSymbol_slicePair i p).symm)
    (PropertyP.isLayered_fieldMulL hmw τ) ((PropertyP.isLayered_fieldMulL hm τ).add hτ)
    (R := max r r')
    (fun J v hJ hv hs k hv' => (h4 J v hJ hv (fun y hy => (le_max_left r r').trans_lt (hs hy)) k
      hv').mono fun p hp hr => hp ((le_max_left _ _).trans_lt hr))
    (fun J v hJ hv hs k hv' => (h5 J v hJ hv (fun y hy => (le_max_right r r').trans_lt (hs hy)) k
      hv').mono fun p hp hr => hp ((le_max_right _ _).trans_lt hr))
    (lt_max_of_lt_left hr) (fun k => (hD k).mono (le_of_lt hb0) (hb k).2.le)
    (fun k => (hD' k).mono (le_of_lt hb0) (hb' k).2.le) hb0 hK hK'
  rw [Int.cast_sub] at h6
  refine (sub_eq_iff_eq_add'.1 h6).trans ((congrArg _ ((Finset.sum_congr rfl fun k _ => ?_).trans
    (Finset.sum_neg_distrib _))).trans (sub_eq_add_neg _ _).symm)
  have h7 := (SliceDatum.boundedFlow_eq_neg (hx k).1.smooth (hc k) (hK k) (hK' k)).trans
    (congrArg Neg.neg (hd k))
  rw [← mul_neg, ← Int.cast_neg]
  exact congrArg (fun n : ℤ => (Φ k).sign * (n : ℝ)) h7

/-- **The dimension** at a field is the index at a field which is a large constant spinor on the
ends, plus the sum of the degrees of the limits, with signs. -/
theorem Family.hasDimension_of_boundedFlow [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
    (hl : ∀ y, ((P.metric l).toFun y).PosDef) (hC : S.theory.IsCondition C)
    (hv : IsAsymptotic Φ v x) {n : ℤ} (hn : (n : ℝ) =
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hmw)).toLinearMap.index -
        ∑ k, (Φ k).sign * d k) :
    (P.problem C).HasDimension (l, v) (n + finrank ℝ Λ - finrank ℝ Ψ) := by
  have hxs (k) := (hx k).1.smooth
  obtain ⟨u, R, hu, hux⟩ := S.exists_isSmooth_eq h hxs
  have hua (k) : ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ :=
    ⟨R, 1, one_pos, End.isAsymptotic_of_eq (hux k) 1⟩
  refine hasDimension_of_isAsymptotic (C := C) h (fun k => (hx k).1) (fun k => (hx k).2) hP hl hP hl
    hu hua hC hv.1 hv.2 ?_
  have hu₀ : S.theory.IsField u := ⟨hu, S.exists_norm_le_of_isAsymptotic h hu hxs hua⟩
  obtain ⟨B, hB, hτ⟩ := Family.exists_isTermDeriv h hP l hu hxs hua
  have hm := memLp_pairProduct hu₀
  obtain ⟨L, hL⟩ := Family.exists_isLinearization hC hu₀ hB
  obtain ⟨h1, h2⟩ := Family.IsLinearization.isFredholm_index_eq h hP hP hl hu hu hxs hua hua hB hm
    (hB.isFredholm h (fun k => (hx k).1) (fun k => (hx k).2) hP hu hux hτ hm) hL
  refine ⟨L, hL, h1, h2.trans ?_⟩
  rw [Int.cast_injective (α := ℝ)
    ((hB.index_eq h hP hx hw hwt ht hd hmw hu hux hτ hm).trans hn.symm)]

end Constant

/-- **The dimension** at a field is the sum of the degrees of its limits, with signs, if there is a
spinor of length one which is constant on the ends. -/
theorem Family.hasDimension_of_hasDegree [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
    {φ : M → ℍ[ℝ]} (hφ : S.plus.IsSmooth φ) (hφ1 : ∀ y, ‖φ y‖ = 1)
    (hφx : ∀ k t, R' < (Φ k).sign * t → ∀ y, spinorPair (φ ((Φ k).map (t, y))) =
      (Φ k).datum.pathEquiv (0, fun _ => (0, fun _ => 1)) (t, y))
    (hP : P.IsAdapted Φ) (hx : ∀ k, (Φ k).datum.IsNondegenerate (x k))
    (hd : ∀ k, (Φ k).datum.HasDegree (x k) (d k)) (hl : ∀ y, ((P.metric l).toFun y).PosDef)
    (hC : S.theory.IsCondition C) (hv : IsAsymptotic Φ v x) {n : ℤ}
    (hn : (n : ℝ) = -∑ k, (Φ k).sign * d k) :
    (P.problem C).HasDimension (l, v) (n + finrank ℝ Λ - finrank ℝ Ψ) := by
  have hc (k : κ) (t : ℝ) :
      IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field (Φ k).datum.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have h1 (t : ℝ) (k) (s) (hs : R' < (Φ k).sign * s) :
      (Φ k).time (fun y => spinorPair (t • φ y)) s = 0 ∧
        (Φ k).slice (fun y => spinorPair (t • φ y)) s = (0, fun _ => (t : ℍ[ℝ])) := by
    refine (Φ k).time_slice_eq (c := 0) (z := fun _ => (0, fun _ => (t : ℍ[ℝ]))) fun y => ?_
    rw [map_smul, hφx k s hs]
    have h2 : t • ((0, fun _ => 1) : MonopoleFloer.Field (Φ k).datum.Slice) =
        (0, fun _ => (t : ℍ[ℝ])) := Prod.ext (smul_zero t)
      (funext fun _ => (Quaternion.coe_mul_eq_smul t 1).symm.trans (mul_one _))
    have h3 := toPath_smul (Φ k).datum.isLocalFrameOn (Φ k).datum.contMDiff_field
      (Φ k).datum.field_ne_zero 0 (fun _ => (0, fun _ => 1)) (s, y) fun _ => t
    simp only [h2, Pi.zero_apply, smul_zero] at h3
    exact h3.symm
  have hs (t : ℝ) : S.pairs.IsSmooth fun y => spinorPair (t • φ y) :=
    isParallel_spinorPair.isSmooth (hφ.const_smul t)
  have hb : S.plus.IsBounded φ := by
    have h2 := isBounded_of_forall_eq h (hs 1) (fun k => hc k 1) (h1 1)
    simp only [one_smul] at h2
    exact (MetricBundle.isBounded_prod.1 h2).2
  obtain ⟨t₀, h2⟩ := exists_forall_isInvertible h hb hφ1
  choose t₁ h3 using fun k => (Φ k).datum.exists_forall_isSliceOperator_unperturbed
  obtain ⟨t, ⟨ht, ht1⟩, htd⟩ := (((eventually_ge_atTop t₀).and (eventually_all.2 fun k =>
    eventually_ge_atTop (t₁ k))).and (eventually_all.2 hd)).exists
  have hm := memLp_pairProduct (S := S) (u := fun y => spinorPair (t • φ y)) ⟨hs t,
    (isBounded_of_forall_eq h (hs t) (fun k => hc k t) (h1 t)).exists_bound.imp
      fun C hC y => (hC y).1⟩
  refine hasDimension_of_boundedFlow h hP hx (hs t) (h1 t) (fun k => h3 k t (ht1 k)) htd hm hl hC hv
    (hn.trans ?_)
  rw [(isFredholm_of_isInvertible (h2 t ht hm)).2, Int.cast_zero, zero_sub]

end FurtherProofs.MonopoleKnot.SpincBundle
