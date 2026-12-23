/-
The complex structure of pairs in the frames of a metric.
-/
import Canon.Lemmas.MonopoleFloer.Signs.ComplexSign
import Canon.Lemmas.MonopoleFloer.Signs.EndFields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexLabels

/-!
# The complex structure of pairs

Let the complex structure of pairs over a cylinder carry smooth pairs on a four-manifold with ends
to smooth pairs.  Then it acts on the pairs of class `L²_1`, in the frames of each metric.  The
linearised monopole equations with complex linear limits are complex linear up to limits of
operators of finite rank.

## Main definition

* `FurtherProofs.MonopoleKnot.framePairI`: the complex structure in the frames which a matrix
  gives.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isPairI`: **the complex structure** for each
  metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isAlmostComplex_of_mem_operators`: complex linear
  limits.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The symbol is complex linear. -/
theorem pairSymbol_pairI (i : Fin 4) (p : PairSpace) :
    pairSymbol i (pairI p) = pairI (pairSymbol i p) := by
  refine slicePair.injective ?_
  rw [slicePair_pairI, cylinderSymbol_slicePairSymbol, cylinderSymbol_slicePairSymbol,
    slicePair_pairI]
  refine Fin.cases rfl (fun i => ?_) i
  show slicePairSymbol i (slicePairI (slicePair p)) = slicePairI (slicePairSymbol i (slicePair p))
  rw [slicePairSymbol_apply, slicePairSymbol_apply]
  refine ofLp_injective 2 (Prod.ext (formI_hessianMap i _).symm ?_)
  exact (mul_assoc _ _ _).symm

/-- The complex structure of pairs in the frames which the matrix `m` gives. -/
def framePairI (m : Matrix (Fin 4) (Fin 4) ℝ) : PairSpace →L[ℝ] PairSpace :=
  matrixMap m⁻¹ ∘L pairI ∘L matrixMap m

theorem framePairI_one : framePairI 1 = pairI := by
  rw [framePairI, inv_one, matrixMap_one]
  rfl

section Matrix

variable {m : Matrix (Fin 4) (Fin 4) ℝ} (hm : IsUnit m.det)
include hm

theorem matrixMap_inv_matrixMap (p : PairSpace) : matrixMap m⁻¹ (matrixMap m p) = p := by
  rw [matrixMap_mul, Matrix.nonsing_inv_mul _ hm, matrixMap_one]
  rfl

theorem matrixMap_matrixMap_inv (p : PairSpace) : matrixMap m (matrixMap m⁻¹ p) = p := by
  rw [matrixMap_mul, Matrix.mul_nonsing_inv _ hm, matrixMap_one]
  rfl

theorem matrixMap_framePairI (p : PairSpace) :
    matrixMap m (framePairI m p) = pairI (matrixMap m p) :=
  matrixMap_matrixMap_inv hm _

theorem framePairI_framePairI (p : PairSpace) : framePairI m (framePairI m p) = -p := by
  show matrixMap m⁻¹ (pairI (matrixMap m (framePairI m p))) = -p
  rw [matrixMap_framePairI hm, pairI_pairI, map_neg, matrixMap_inv_matrixMap hm]

/-- The symbol for a metric is complex linear. -/
theorem metricSymbol_framePairI (v : PiLp 2 fun _ : Fin 4 => PairSpace) :
    metricSymbol m (toLp 2 fun i => framePairI m (v i)) = pairI (metricSymbol m v) := by
  rw [metricSymbol, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, symbolMap_apply,
    symbolMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MetricBundle.gradientMap_apply, MetricBundle.gradientMap_apply, ← pairSymbol_pairI,
    map_sum pairI]
  simp only [matrixMap_framePairI hm, map_smul]

end Matrix

/-- The complex structure of pairs over a cylinder is smooth. -/
theorem SliceDatum.isSmooth_pairI {N : SliceDatum} {u : ℝ × N.Slice → PairSpace}
    (hu : N.spinc.pairs.IsSmooth u) : N.spinc.pairs.IsSmooth fun p => pairI (u p) :=
  MetricBundle.isSmooth_iff.2 fun p => by
    obtain ⟨θ, hθ, hc, h1⟩ :=
      N.metric.cylinder.exists_isBoundedCutoff (isCompact_singleton (x := p))
    have h2 : N.pairs.cylinder.IsSmooth fun q => slicePair (θ q • u q) :=
      N.isParallel_slicePair.isSmooth (hu.smul hθ.contMDiff)
    obtain ⟨K, hK⟩ := h2.exists_isJet (hc.mono fun q hq h => hq (by simp [h]))
    have h3 := N.isParallel_slicePair.symm.isSmooth (N.isComplexField.isJet_jetsI hK).isSmooth
    refine (h3.isSmoothAt p).congr_of_eventuallyEq ((h1 p rfl).mono fun q hq => ?_)
    show pairI (u q) = pairI (θ q • u q)
    rw [hq, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

theorem SpincBundle.isSmooth_matrixMap_iff (G : T.Stretch) {u : M → PairSpace} :
    S.pairs.IsSmooth (fun x => matrixMap (G.toFun x) (u x)) ↔ S.pairs.IsSmooth u := by
  simp only [matrixMap_apply]
  exact MetricBundle.isSmooth_prod.trans ((and_congr_left' ((MetricBundle.trivial T
    ℝ).isSmooth_components G)).trans MetricBundle.isSmooth_prod.symm)

omit [FiniteDimensional ℝ E] in
private theorem exists_norm_matrixMap_le {K : Set M} (hK : IsCompact K) (G : T.Stretch)
    (hG : ∀ x ∉ K, G.toFun x = 1) : ∃ B, ∀ x, ‖matrixMap (G.toFun x)‖ ≤ B := by
  obtain ⟨C, hC, h⟩ := SpincBundle.exists_isCompact_mem hK hG
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (f := matrixMap)
    continuous_matrixMap.continuousOn
  exact ⟨B, fun x => hB _ (h x)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

namespace SpincBundle.IsPairI

variable {G : T.Metric} {A A' : S.pairs.jets →L[ℝ] S.pairs.jets} (h : S.IsPairI G A)
include h

theorem coeFn_jetValue (u : S.pairs.jets) : S.pairs.jetValue (A u) =ᵐ[T.volume]
    fun x => framePairI (G.toFun x) (S.pairs.jetValue u x) := by
  filter_upwards [h u] with x hx
  rw [framePairI, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hx,
    matrixMap_inv_matrixMap (G.det_pos x).ne'.isUnit]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- There is only one complex structure for each metric. -/
theorem eq (h' : S.IsPairI G A') : A = A' := ContinuousLinearMap.ext fun u =>
  S.pairs.injective_jetValue (Lp.ext ((h.coeFn_jetValue u).trans (h'.coeFn_jetValue u).symm))

theorem comp_self : A ∘L A = -.id ℝ S.pairs.jets := by
  refine ContinuousLinearMap.ext fun u => S.pairs.injective_jetValue (Lp.ext ?_)
  have h1 := Lp.coeFn_neg (S.pairs.jetValue u)
  rw [← map_neg] at h1
  filter_upwards [h.coeFn_jetValue (A u), h.coeFn_jetValue u, h1] with x h2 h3 h4
  exact h2.trans ((congrArg _ h3).trans ((framePairI_framePairI (G.det_pos x).ne'.isUnit _).trans
    h4.symm))

end SpincBundle.IsPairI

namespace SpincBundle.Ends

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)
include W

/-- **Fields of matrices** which are one far out act on the pairs of class `L²_1`. -/
theorem exists_jetValue_eq_matrixMap {T' : MetricFrame I M 4} {G : T'.Stretch} {K : Set M}
    (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1)
    (h : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => matrixMap (G.toFun x) (u x)) :
    ∃ A : S.pairs.jets →L[ℝ] S.pairs.jets, ∀ u, S.pairs.jetValue (A u) =ᵐ[T.volume]
      fun x => matrixMap (G.toFun x) (S.pairs.jetValue u x) := by
  obtain ⟨B, hB⟩ := exists_norm_matrixMap_le hK G hG
  exact W.isEndSystem.exists_jetValue_eq (F := S.pairs) (F' := fun k => (N k).spinc.pairs)
    (L := .id ℝ PairSpace) (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn
      (N k).contMDiff_field (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) h hB (fun k u hu => hu) hK
    fun x hx => by rw [hG x hx, matrixMap_one]

omit [Fintype κ] in
/-- Pairs are cut far out on an end by complex linear maps. -/
theorem eventually_isComplex {G : T.Metric} {A : S.pairs.jets →L[ℝ] S.pairs.jets}
    (hA : S.IsPairI G A) (k : κ) :
    ∀ᶠ r in atTop, (W.pieces k r).IsComplex A (pairI.compLpL 2 T.volume) (A.prodMap (N k).jetsI)
      ((pairI.compLpL 2 T.volume).prodMap (N k).lpI) := by
  obtain ⟨C, hC, hG⟩ := G.exists_isCompact
  have h1 := W.isEndSystem.eventually_isComplex (F := S.pairs) (F' := fun k => (N k).spinc.pairs)
    (L := pairI) (A' := pairI) (A₀ := fun k => (N k).jetsI)
    (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) hC
    (fun x hx => by rw [hG x hx, framePairI_one]) hA.coeFn_jetValue
  exact h1 (fun k u => SliceDatum.coeFn_jetValue_jetsI u) hA.comp_self
    (ContinuousLinearMap.ext pairI_pairI) (fun k => SliceDatum.jetsI_comp_jetsI) k

section Structure

variable (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x)) (G : T.Metric)
include hI

omit W [BoundarylessManifold I M] [Fintype κ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] in
private theorem isSmooth_framePairI (u : M → PairSpace) (hu : S.pairs.IsSmooth u) :
    S.pairs.IsSmooth fun x => framePairI (G.toFun x) (u x) := by
  rw [← isSmooth_matrixMap_iff G.toStretch]
  simp only [matrixMap_framePairI (G.det_pos _).ne'.isUnit]
  exact hI _ ((isSmooth_matrixMap_iff G.toStretch).2 hu)

omit W [BoundarylessManifold I M] [Fintype κ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E] hI in
private theorem exists_norm_framePairI_le : ∃ B, ∀ x, ‖framePairI (G.toFun x)‖ ≤ B := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  obtain ⟨B, hB⟩ := exists_norm_matrixMap_le hK G.toStretch hG
  obtain ⟨B', hB'⟩ := exists_norm_matrixMap_le hK G.toStretch.inv
    fun x hx => (congrArg (·⁻¹) (hG x hx)).trans inv_one
  exact ⟨B' * (‖pairI‖ * B), fun x => (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hB' x) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))) (norm_nonneg _)
        ((norm_nonneg (matrixMap (G.inv.toFun x))).trans (hB' x)))⟩

/-- **The complex structure of pairs** exists in the frames of each metric. -/
theorem exists_isPairI : ∃ A, S.IsPairI G A := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  obtain ⟨B, hB⟩ := exists_norm_framePairI_le G
  obtain ⟨A, hA⟩ := W.isEndSystem.exists_jetValue_eq (F := S.pairs)
    (F' := fun k => (N k).spinc.pairs) (L := pairI) (fun k c => isIdentification_pairs
      ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
        (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) (isSmooth_framePairI hI G) hB
    (fun k u hu => SliceDatum.isSmooth_pairI hu) hK fun x hx => by rw [hG x hx, framePairI_one]
  refine ⟨A, fun u => ?_⟩
  filter_upwards [hA u] with x hx
  rw [hx, matrixMap_framePairI (G.det_pos x).ne'.isUnit]

variable {G} {A : S.pairs.jets →L[ℝ] S.pairs.jets} {x : ∀ k, (N k).ComplexTerm}
  {K : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}

/-- **The linearised equations with complex linear limits** are complex linear up to limits of
operators of finite rank. -/
theorem isAlmostComplex_of_mem_operators (hA : S.IsPairI G A)
    (hK : K ∈ W.operators (fun k => .inr (x k)) G) :
    PropertyP.IsAlmostComplex A (pairI.compLpL 2 T.volume) K := by
  obtain ⟨C, hC, hG⟩ := G.exists_isCompact
  obtain ⟨B, hB⟩ := exists_norm_framePairI_le G
  have h1 (k : κ) : SliceDatum.Label.operator (N := N k) (.inr (x k)) ∘L (N k).jetsI =
      pairI.compLpL 2 (N k).metric.cylinder.volume ∘L
        SliceDatum.Label.operator (N := N k) (.inr (x k)) := SliceDatum.line_comp_jetsI (x k).2.1
  have h2 := W.isEndSystem.isAlmostComplex_of_field (F := S.pairs)
    (F' := fun k => (N k).spinc.pairs) (L := pairI) (W := PairSpace) (A₀ := fun k => (N k).jetsI)
    (a := metricSymbol) (A' := pairI) (R := K)
    (S := fun k => SliceDatum.Label.operator (N := N k) (.inr (x k)))
    (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) (isSmooth_framePairI hI G) hB
    (fun k u hu => SliceDatum.isSmooth_pairI hu) hC (fun x hx => by rw [hG x hx, framePairI_one])
    hA.coeFn_jetValue
  exact h2 (fun k u => SliceDatum.coeFn_jetValue_jetsI u) hA.comp_self
    (ContinuousLinearMap.ext pairI_pairI) (fun k => SliceDatum.jetsI_comp_jetsI)
    continuous_metricSymbol G (fun x => metricSymbol_framePairI (G.det_pos x).ne'.isUnit) h1 hK

end Structure

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
