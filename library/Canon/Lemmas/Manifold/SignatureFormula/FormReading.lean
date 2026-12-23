/-
The Hodge-de Rham operator of an immersed four-manifold read in its charts.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Symmetry
import Canon.Lemmas.Manifold.SignatureFormula.ImmersedManifold
import Canon.Lemmas.Riemannian.Weitzenbock.FrameVolume
import Canon.Lemmas.Riemannian.Weitzenbock.LocalIndex

/-!
# The Hodge–de Rham operator in charts

On a closed oriented four-manifold which is isometrically immersed in a Euclidean space, the
operator `d + δ` on forms of all degrees is read in every chart as the Dirac operator of the frame
data of forms.  The charts of the partition of unity form an atlas of readings.

## Main results

* `Supplements.IsIsometricImmersion.dirac_eq`: the operator in a chart.
* `Supplements.IsIsometricImmersion.isSmoothReading`: the reading of a chart.
* `Supplements.IsIsometricImmersion.isReadingAtlas`: the atlas.
-/

open Set MeasureTheory Module Riemannian.Weitzenbock Manifold
open DiracSystem.SectionCharts (tsupport_chartPartition)
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Supplements

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- The coordinates of the support of the weight of a chart. -/
def weightSupport (c : M) : Set (EuclideanSpace ℝ (Fin 4)) :=
  extChartAt (𝓡 4) c '' tsupport ((chartPartition (𝓡 4) M).1 c)

/-- The weight of a chart in its coordinates. -/
def chartWeight (c : M) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (chartPartition (𝓡 4) M).1 c ((extChartAt (𝓡 4) c).symm y)

/-- The coordinates of the support of a weight are a compact part of the chart. -/
theorem isCompact_weightSupport (c : M) :
    IsCompact (weightSupport c) ∧ weightSupport c ⊆ (extChartAt (𝓡 4) c).target :=
  ⟨(isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := 𝓡 4) c).mono (tsupport_chartPartition c)),
    image_subset_iff.mpr fun _ hx =>
      (extChartAt (𝓡 4) c).map_source (tsupport_chartPartition c hx)⟩

/-- A weighted integral over a chart is an integral over the support of the weight. -/
theorem chartIntegral_eq_setIntegral (c : M) (D : M → ℝ) :
    chartIntegral (𝓡 4) volume D c ((chartPartition (𝓡 4) M).1 c) =
      ∫ y in weightSupport c, chartWeight c y * chartJac (𝓡 4) c ((extChartAt (𝓡 4) c).symm y) *
        D ((extChartAt (𝓡 4) c).symm y) := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target (𝓡 4) c) (isCompact_weightSupport c).2 fun y hy => ?_
  have h0 : (chartPartition (𝓡 4) M).1 c ((extChartAt (𝓡 4) c).symm y) = 0 := by_contra fun h =>
    hy.2 ⟨_, subset_tsupport _ h, (extChartAt (𝓡 4) c).right_inv hy.1⟩
  rw [h0, zero_mul, zero_smul]

end

namespace IsIsometricImmersion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)} {f : M → F} (h : IsIsometricImmersion g f)
  (o : Manifold.Orientation (𝓡 4) M)
include h

/-- **The Dirac operator of the data of a chart** is the system of `d + δ`. -/
theorem dirac_eq {c : M} {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (extChartAt (𝓡 4) c).target)
    (ψ : EuclideanSpace ℝ (Fin 4) → FormCoeff.Coeff 4) :
    (chartFormFrame g o f c).dirac ψ z =
      (∑ i, operatorSymbol g o c i z (fderiv ℝ ψ z (FormCoeff.stdBasis 4 i))) +
        operatorZero g o c z (ψ z) := by
  set P := positiveFrameInChart g o c with hP
  set φ := f ∘ (extChartAt (𝓡 4) c).symm with hφ
  have hI : IsImmersedFrame φ P (extChartAt (𝓡 4) c).target := h.isImmersedFrame o c
  have hd : DifferentiableAt ℝ P z :=
    (hI.contDiffOn_frame.contDiffAt (hI.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hi : (P z).IsInvertible := isInvertible_positiveFrameInChart hz
  have hsym : ∀ k j l,
      fderiv ℝ (fun y => (P y).inverse) z (P z (FormCoeff.stdBasis 4 k))
          (P z (FormCoeff.stdBasis 4 j)) l +
            frameConnection φ P z (P z (FormCoeff.stdBasis 4 k)) (FormCoeff.stdBasis 4 j) l =
        fderiv ℝ (fun y => (P y).inverse) z (P z (FormCoeff.stdBasis 4 j))
          (P z (FormCoeff.stdBasis 4 k)) l +
            frameConnection φ P z (P z (FormCoeff.stdBasis 4 j)) (FormCoeff.stdBasis 4 k) l := by
    intro k j l
    have ht := hI.torsion_free hz (FormCoeff.stdBasis 4 k) (FormCoeff.stdBasis 4 j)
    have e := congrArg (fun w => (P z).inverse w l) ht
    simp only [hi.inverse_apply_self, map_sub, PiLp.sub_apply] at e
    rw [FormCoeff.fderiv_inverse_apply hd hi, FormCoeff.fderiv_inverse_apply hd hi, PiLp.neg_apply,
      PiLp.neg_apply]
    linarith
  have h0 : operatorZero g o c z = _ :=
    FormCoeff.zeroTerm_eq hd hi (hI.frameConnection_skew hz) hsym
  have hs : ∀ (G : EuclideanSpace ℝ (Fin 4) →L[ℝ] FormCoeff.Coeff 4) (k : Fin 4),
      ∑ i, P z (FormCoeff.stdBasis 4 k) i • FormCoeff.clifford k (G (FormCoeff.stdBasis 4 i)) =
        FormCoeff.clifford k (G (P z (FormCoeff.stdBasis 4 k))) := fun G k => by
    conv_rhs => rw [← (FormCoeff.stdBasis 4).sum_repr (P z (FormCoeff.stdBasis 4 k))]
    simp only [map_sum, map_smul]
    rfl
  let G : EuclideanSpace ℝ (Fin 4) →L[ℝ] FormCoeff.Coeff 4 :=
    (derivationMap.comp (frameConnection φ P z)).flip (ψ z)
  have hG : ∀ v, FormCoeff.derivation (frameConnection φ P z v) (ψ z) = G v := fun v => rfl
  rw [h0]
  simp only [operatorSymbol, ← hP, neg_apply, _root_.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, hG]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => P z (FormCoeff.stdBasis 4 k) i •
    FormCoeff.clifford k (G (FormCoeff.stdBasis 4 i)))]
  simp only [hs]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show FormCoeff.clifford k (fderiv ℝ ψ z (P z (FormCoeff.stdBasis 4 k)) + -G _) = _
  rw [map_add, map_neg, sub_eq_add_neg]

variable [T2Space M] [CompactSpace M]

/-- **The operator is read in every chart.** -/
theorem isSmoothReading (c : M) :
    letI := (formCharts g o).normedAddCommGroup volume
    letI := (formCharts g o).innerProductSpace volume
    IsSmoothReading (totalOperator g o : End ℝ (formCharts g o).SmoothSection)
      ((formCharts g o).readingLinear c) (chartFormFrame g o f c) FormCoeff.clifford
      ((formCharts g o).chartDensity c) volume := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have hI : IsImmersedFrame (f ∘ (extChartAt (𝓡 4) c).symm) (positiveFrameInChart g o c)
    (extChartAt (𝓡 4) c).target := h.isImmersedFrame o c
  exact
    { continuousOn_read := fun s => (s.2.2 c).continuousOn
      continuousOn_density := ((formCharts g o).contDiffOn_density c).continuousOn
      density_pos := fun y hy =>
        (formCharts g o).density_pos c _ ((extChartAt (𝓡 4) c).map_target hy)
      exists_put := fun ψ hψ hs hU => ⟨⟨_, (formCharts g o).ofReading_mem c hψ hs hU⟩,
        fun p => (formCharts g o).sectionInner_ofReading volume p c hψ hs hU,
        fun y hy => (formCharts g o).reading_ofReading c ψ hy⟩
      map_put := fun ψ s hψ hs hU hp p => by
        have e : ∫ y, (formCharts g o).chartDensity c y * ⟪(formCharts g o).readingLinear c
            (totalOperator g o p) y, ψ y⟫ = ∫ y, (formCharts g o).chartDensity c y *
              ⟪(formCharts g o).readingLinear c p y, (chartFormFrame g o f c).dirac ψ y⟫ := by
          refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
            ((integral_inner_operator_symm (g := g) (o := o) c (p.2.2 c) hψ hs hU).trans
              (integral_congr_ae (ae_of_all _ fun y => ?_)))
          · by_cases hy : y ∈ (extChartAt (𝓡 4) c).target
            · exact congrArg (fun w => (formCharts g o).chartDensity c y * ⟪w, ψ y⟫)
                (reading_totalOperator c p hy)
            · simp [image_eq_zero_of_notMem_tsupport fun hm => hy (hU hm)]
          · by_cases hy : y ∈ (extChartAt (𝓡 4) c).target
            · exact congrArg (fun w => (formCharts g o).chartDensity c y *
                ⟪(formCharts g o).reading c p.1 y, w⟫) (h.dirac_eq o hy ψ).symm
            · have hn : y ∉ tsupport ψ := fun hm => hy (hU hm)
              simp [DiracFrame.dirac, DiracFrame.nabla, DiracFrame.dv,
                fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]
        rw [← e, ← hp (totalOperator g o p)]
        exact ((isDirac_totalOperator g o).isSymmetric p s).symm
      isDiracFrame := hI.isDiracFrame
      contDiffOn_vec := hI.contDiffOn_vec
      contDiffOn_coeff := hI.contDiffOn_coeff
      contDiffOn_conn := hI.contDiffOn_conn
      cliff_eq := fun _ _ _ => rfl
      map_frameMap := fun y hy => by
        obtain ⟨-, hne⟩ := contDiffOn_det_positiveFrameInChart (g := g) (o := o) c
        have hdet : (Matrix.of fun b a => (chartFormFrame g o f c).vec a y b).det =
            (positiveFrameInChart g o c y).det := by
          rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (FormCoeff.stdBasis 4)]
          congr 1
          ext b a
          simp [LinearMap.toMatrix_apply, chartFormFrame, formFrame]
        rw [chartDensity_formCharts c hy, ← hdet]
        exact map_frameMap_volume _ y (hdet ▸ hne y hy) }

/-- **The charts of the partition of unity are an atlas of readings.** -/
theorem isReadingAtlas :
    letI := (formCharts g o).normedAddCommGroup volume
    letI := (formCharts g o).innerProductSpace volume
    IsReadingAtlas (J := DiracSystem.SectionCharts.chartIndex (𝓡 4) M)
      (totalOperator g o : End ℝ (formCharts g o).SmoothSection)
      (fun c => (formCharts g o).readingLinear (c : M))
      (fun c => chartFormFrame g o f (c : M)) FormCoeff.clifford
      (fun c => (formCharts g o).chartDensity (c : M)) (fun c => chartWeight (c : M))
      (fun c => weightSupport (c : M)) volume := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  exact
    { chart := fun c => h.isSmoothReading o c
      isCompact := fun c => (isCompact_weightSupport (c : M)).1
      subset := fun c => (isCompact_weightSupport (c : M)).2
      continuousOn_weight := fun c =>
        (((chartPartition (𝓡 4) M).1 c).contMDiff.continuous.comp_continuousOn
          (continuousOn_extChartAt_symm (I := 𝓡 4) (c : M))).mono
            (isCompact_weightSupport (c : M)).2
      weight_nonneg := fun c y _ => (chartPartition (𝓡 4) M).1.nonneg c _
      norm_sq := fun s => by
        rw [← real_inner_self_eq_norm_sq]
        show (formCharts g o).sectionInner volume s.1 s.1 = _
        rw [DiracSystem.SectionCharts.sectionInner, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [chartIntegral_eq_setIntegral]
        refine setIntegral_congr_fun (isCompact_weightSupport (c : M)).1.measurableSet
          fun y hy => ?_
        have hx := (extChartAt (𝓡 4) (c : M)).map_target ((isCompact_weightSupport (c : M)).2 hy)
        simp only [(formCharts g o).innerDensity_eq s.2.1 s.2.1 hx, real_inner_self_eq_norm_sq]
        simp only [DiracSystem.SectionCharts.chartDensity, DiracSystem.SectionCharts.readingLinear,
          DiracSystem.SectionCharts.reading, LinearMap.coe_mk, AddHom.coe_mk]
        ring }

end IsIsometricImmersion

end Supplements
