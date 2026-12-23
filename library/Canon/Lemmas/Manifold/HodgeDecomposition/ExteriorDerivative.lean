/-
The exterior derivative of forms of all degrees in the frames of the charts.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Charts
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# The exterior derivative in the frames

In the coordinates of a chart the exterior derivative of forms of all degrees is the sum of the
wedges with the coordinate covectors composed with the partial derivatives. In a positive
orthonormal frame it is a first order operator whose symbol is made of the wedges with the
covectors of the frame.

## Main definitions

* `Manifold.totalD s`: the exterior derivative of forms of all degrees.
* `Manifold.derivSymbol`, `Manifold.derivZero`: its symbol and its term of order zero.
* `Manifold.readingExtDeriv`: the operator on functions that read forms in a frame.

## Main results

* `Manifold.reading_totalD`: the exterior derivative in a frame.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The exterior derivative of forms of all degrees. -/
def totalD (s : ∀ x : M, FormsAt n x) (x : M) : FormsAt n x
  | 0 => 0
  | j + 1 => extDeriv (𝓡 n) (fun y => s y j) x

/-- The exterior derivative of smooth forms of all degrees is smooth. -/
theorem isSmoothForm_totalD {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) :
    ∀ q, IsSmoothForm (𝓡 n) fun x => totalD s x q
  | 0 => isSmoothForm_zero
  | j + 1 => (hs j).extDeriv

/-- **The exterior derivative in the coordinates of a chart.** -/
theorem chartCoeff_totalD {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    chartCoeff c (totalD s) z =
      ∑ i, FormCoeff.wedge i (fderiv ℝ (chartCoeff c s) z (FormCoeff.stdBasis n i)) := by
  refine PiLp.ext fun S => ?_
  simp only [WithLp.ofLp_sum, Finset.sum_apply, FormCoeff.wedge_apply]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.sum_eq_zero fun i _ => if_neg (by simp [Finset.card_eq_zero.1 h0]), chartCoeff,
      FormCoeff.formCoeff_apply h0]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
  set η := formInChartB (𝓡 n) c fun x => s x k
  have hη : DifferentiableAt ℝ η z :=
    ((hs k c).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target c).mem_nhds hz)
  have hlhs : chartCoeff c (totalD s) z S = _root_.extDeriv η z
      (FormCoeff.stdBasis n ∘ S.orderEmbOfFin hk) := by
    rw [chartCoeff, FormCoeff.formCoeff_apply hk,
      show formInChartB (𝓡 n) c (fun x => totalD s x (k + 1)) z =
        formInChartB (𝓡 n) c (extDeriv (𝓡 n) fun x => s x k) z from rfl,
      formInChart_extDeriv (hs k) c hz, ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  rw [hlhs, _root_.extDeriv_apply hη]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans ((FormCoeff.sum_neg_one_pow_removeNth hk
    fun a f => fderiv ℝ (fun y => η y (FormCoeff.stdBasis n ∘ f)) z
      (FormCoeff.stdBasis n a)).trans ?_)
  · rw [zsmul_eq_mul]
    push_cast
    rfl
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · have hcard : (S.erase a).card = k := by rw [Finset.card_erase_of_mem ha, hk]; rfl
    have hd : DifferentiableAt ℝ (chartCoeff c s) z := by
      refine (differentiableAt_euclidean).2 fun T => ?_
      exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (FormCoeff.stdBasis n ∘ FormCoeff.enum T)).contDiff.comp_contDiffOn
          (hs T.card c)).differentiableOn (by simp) |>.differentiableAt
            ((isOpen_extChartAt_target c).mem_nhds hz)
    congr 1
    have hproj : fderiv ℝ (fun y => chartCoeff c s y (S.erase a)) z =
        (EuclideanSpace.proj (S.erase a)).comp (fderiv ℝ (chartCoeff c s) z) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (S.erase a)).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    rw [show (fun y => η y (FormCoeff.stdBasis n ∘ (S.erase a).orderEmbOfFin hcard)) =
      fun y => chartCoeff c s y (S.erase a) from funext fun y =>
        (FormCoeff.formCoeff_apply hcard
          fun q => formInChartB (𝓡 n) c (fun x => s x q) y).symm, hproj]
    rfl
  · rfl

variable [NeZero n]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- The symbol of the exterior derivative in a frame. -/
def derivSymbol (c : M) (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    FormCoeff.Coeff n →L[ℝ] FormCoeff.Coeff n :=
  ∑ k, positiveFrameInChart g o c z (FormCoeff.stdBasis n k) i • FormCoeff.wedge k

/-- The term of order zero of the exterior derivative in a frame. -/
def derivZero (c : M) (z : EuclideanSpace ℝ (Fin n)) :
    FormCoeff.Coeff n →L[ℝ] FormCoeff.Coeff n :=
  ∑ i, (FormCoeff.pull (positiveFrameInChart g o c z)).comp ((FormCoeff.wedge i).comp
    (fderiv ℝ (fun y => FormCoeff.pull (positiveFrameInChart g o c y).inverse) z
      (FormCoeff.stdBasis n i)))

variable {g o}

/-- The pullback along the inverse frame is smooth. -/
theorem contDiffOn_pull_inverse (c : M) :
    ContDiffOn ℝ ∞ (fun y => FormCoeff.pull (positiveFrameInChart g o c y).inverse)
      (extChartAt (𝓡 n) c).target :=
  FormCoeff.contDiff_pull.comp_contDiffOn fun z hz =>
    (isInvertible_positiveFrameInChart hz).contDiffAt_map_inverse.comp_contDiffWithinAt z
      (contDiffOn_positiveFrameInChart c z hz)

/-- The term of order zero is smooth. -/
theorem contDiffOn_derivZero (c : M) :
    ContDiffOn ℝ ∞ (derivZero g o c) (extChartAt (𝓡 n) c).target :=
  ContDiffOn.sum fun _ _ =>
    (FormCoeff.contDiff_pull.comp_contDiffOn (contDiffOn_positiveFrameInChart c)).clm_comp
      (contDiffOn_const.clm_comp (((contDiffOn_pull_inverse c).fderiv_of_isOpen
        (isOpen_extChartAt_target c) le_rfl).clm_apply contDiffOn_const))

variable (g o) in
/-- The exterior derivative on functions that read forms in a frame. -/
def readingExtDeriv (c : M) (u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n)
    (z : EuclideanSpace ℝ (Fin n)) : FormCoeff.Coeff n :=
  (∑ i, derivSymbol g o c i z (fderiv ℝ u z (FormCoeff.stdBasis n i))) + derivZero g o c z (u z)

/-- The operator in a frame is the pullback of that in the coordinates. -/
theorem readingExtDeriv_eq {c : M} {u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (hu : DifferentiableAt ℝ u z) :
    readingExtDeriv g o c u z = FormCoeff.pull (positiveFrameInChart g o c z)
      (∑ i, FormCoeff.wedge i
        (fderiv ℝ (fun y => FormCoeff.pull (positiveFrameInChart g o c y).inverse (u y)) z
          (FormCoeff.stdBasis n i))) := by
  have hP : DifferentiableAt ℝ
      (fun y => FormCoeff.pull (positiveFrameInChart g o c y).inverse) z :=
    ((contDiffOn_pull_inverse c).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target c).mem_nhds hz)
  have hinv : (positiveFrameInChart g o c z).inverse.comp (positiveFrameInChart g o c z) =
      ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => (isInvertible_positiveFrameInChart hz).inverse_apply_eq.2 rfl
  rw [readingExtDeriv, map_sum, derivZero, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_clm_apply hP hu]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add]
  congr 1
  rw [FormCoeff.pull_wedge, derivSymbol, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FormCoeff.pull_pull, hinv, FormCoeff.pull_id]
  rfl

/-- **The exterior derivative in a frame.** -/
theorem reading_totalD {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (formCharts g o).reading c (totalD s) z =
      readingExtDeriv g o c ((formCharts g o).reading c s) z := by
  have hu : DifferentiableAt ℝ ((formCharts g o).reading c s) z :=
    (((mem_sections_formCharts_iff g o s).2 hs).2 c).differentiableOn (by simp) |>.differentiableAt
      ((isOpen_extChartAt_target c).mem_nhds hz)
  have hev : chartCoeff c s =ᶠ[𝓝 z] fun y =>
      FormCoeff.pull (positiveFrameInChart g o c y).inverse ((formCharts g o).reading c s y) :=
    ((isOpen_extChartAt_target c).eventually_mem hz).mono fun y hy => chartCoeff_eq c s hy
  rw [readingExtDeriv_eq hz hu, reading_formCharts c _ hz, chartCoeff_totalD hs c hz, hev.fderiv_eq]

end Manifold

end
