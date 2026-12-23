/-
The standard solution in the coordinates of the standard cap.
-/
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.RicciFlow.MaximalFlow
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitFlow
import Canon.Lemmas.Riemannian.Surgery.Shi.InitialTime
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapManifold
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Slice
import Canon.Published3.RicciFlow.StandardSolution

/-!
# Standard solutions

* `Published3.RicciFlow.isStandardInitialMetric_capMetric`: the standard cap is a standard initial
  metric.
* `Published3.RicciFlow.isStandardSolution_iff`: the standard solutions of the library are those
  that start from this cap and have non-negative curvature. A bound of the curvature bounds all its
  derivatives.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Riemannian.Coord

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian (sectionalCurvature)
open _root_.Riemannian.StandardCap (capMetric capCoord)

/-- The standard cap is a standard initial metric. -/
theorem isStandardInitialMetric_capMetric (n : ℕ) : IsStandardInitialMetric (capMetric n) where
  inner_map A x u v := _root_.Riemannian.StandardCap.capCoord_rotate A x u v
  sectionalCurvature_nonneg x u v :=
    _root_.Riemannian.StandardCap.sectionalCurvature_capCoord_nonneg x u v
  exists_inner_eq := ⟨1, fun x hx => by
    have h (u v : EuclideanSpace ℝ (Fin n)) : capCoord x u v = roundCylinder x u v := by
      simp [_root_.Riemannian.StandardCap.capCoord_of_one_le hx, roundCylinder,
        innerSL_apply_apply ℝ]
    exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (h u)⟩

variable {n : ℕ}

/-- **Derivative estimates.** Along a flow from the standard cap a bound of the curvature bounds all
its derivatives. -/
theorem exists_derivSq_le {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {τ B : ℝ} (hτ : 0 < τ)
    (hG : IsFlowOn G (Icc 0 τ) univ) (h0 : G 0 = capCoord)
    (hB : ∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ B) (k : ℕ) :
    ∃ C, ∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) k y ≤ C := by
  choose D hD using fun j => _root_.Riemannian.StandardCap.exists_derivSq_capCoord_le (n := n) j
  obtain ⟨C, hC⟩ := exists_derivSq_le_of_initial n k B 3 hτ D
  have hpos (y v : Space n) : 0 ≤ capCoord y v v := by
    obtain rfl | hv := eq_or_ne v 0
    · simp
    · exact (_root_.Riemannian.StandardCap.isMetricOn_capCoord.pos y (mem_univ y) v hv).le
  refine ⟨C, fun t ht y => hC G univ _root_.Riemannian.StandardCap.radius
    (_root_.Riemannian.StandardCap.radius y) τ hτ le_rfl hG
    _root_.Riemannian.StandardCap.contDiff_radius.contDiffOn (fun c _ => ?_) (fun z _ v => ?_)
    (fun z _ v => ?_) (fun j _ z _ _ => h0 ▸ hD j z) (fun t ht z _ _ => hB t ht z) t ht y
    (mem_univ y) le_rfl⟩
  · simpa using _root_.Riemannian.StandardCap.isCompact_radius_le (n := n) c
  · rw [h0]
    linarith [_root_.Riemannian.StandardCap.sq_fderiv_radius_le z v, hpos z v]
  · rw [h0]
    exact _root_.Riemannian.StandardCap.abs_sum_hess_radius_le z v

/-- A standard solution that starts from the standard cap and has non-negative curvature, in the
coordinates of the cap. -/
theorem IsStandardSolution.isStandardSolution
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)} {T : ℝ}
    (h : IsStandardSolution g T) (h0 : g 0 = capMetric n)
    (hK : ∀ t ∈ Ico 0 T, ∀ x u v : EuclideanSpace ℝ (Fin n),
      0 ≤ sectionalCurvature (g t).inner x u v) :
    _root_.Riemannian.IsStandardSolution (fun t => (g t).inner) T := by
  have hflow {I : Set ℝ} (hI : _root_.Riemannian.IsRicciFlowOn g I) :
      IsFlowOn (fun t => (g t).inner) I (univ : Set (Space n)) := by
    have := hI.isFlowOn_chart (chart_mem_atlas (Space n) (0 : Space n))
    rwa [show (fun t => _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric
      (g t).inner (chartAt (Space n) (0 : Space n))) = fun t => (g t).inner from funext fun t =>
      (_root_.Riemannian.Global.chartG_eq_of_inner (g := g t) (fun _ => rfl) 0).1,
      chartAt_self_eq] at this
  have hT : 0 < T := by
    obtain ⟨t, ht⟩ := h.isRicciFlowOn.nontrivial.nonempty
    exact ht.1.trans_lt ht.2
  refine ⟨hT, hflow h.isRicciFlowOn, congrArg _ h0, fun t ht y u v =>
    ((hflow h.isRicciFlowOn).isMetricOn t).apply_curvature_nonneg (mem_univ y)
      (fun u v _ => hK t ht y u v) u v, fun τ hτ k => ?_⟩
  obtain ⟨τ', hτ', hτT⟩ := exists_between (max_lt hτ hT)
  have h0' : 0 < τ' := (le_max_right _ _).trans_lt hτ'
  obtain ⟨B, hB⟩ := h.hasBoundedCurvature _ (Icc_subset_Ico_right hτT) isCompact_Icc
  have hB' : ∀ t ∈ Icc 0 τ', ∀ y : Space n, derivSq (g t).inner 0 y ≤ B ^ 2 := fun t ht y => by
    have h1 := hB t ht y
    obtain ⟨h2, h3⟩ := _root_.Riemannian.Global.chartG_eq_of_inner (g := g t) (fun _ => rfl) y
    rw [_root_.Riemannian.Global.curvatureNorm_eq_sqrt_derivSq_zero,
      _root_.Riemannian.Global.derivSq, h2, h3] at h1
    exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h1)).1 h1
  obtain ⟨C, hC⟩ := exists_derivSq_le h0' (hflow (h.isRicciFlowOn.mono (Icc_subset_Ico_right hτT)
    ordConnected_Icc ⟨0, ⟨le_rfl, h0'.le⟩, τ', ⟨h0'.le, le_rfl⟩, h0'.ne⟩)) (congrArg _ h0) hB' k
  exact ⟨C, fun t ht y => hC t ⟨ht.1, ht.2.trans ((le_max_left _ _).trans hτ'.le)⟩ y⟩

/-- The sectional curvature is non-negative where the curvature form is. -/
private theorem sectionalCurvature_nonneg {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} (hg : _root_.Riemannian.IsMetricOn g U) {y : Space n} (hy : y ∈ U)
    {u v : Space n} (h : 0 ≤ g y (_root_.Riemannian.curvature g y u v v) u) :
    0 ≤ sectionalCurvature g y u v := by
  have hpos (w : Space n) : 0 ≤ g y w w := by
    obtain rfl | hw := eq_or_ne w 0
    · simp
    · exact (hg.pos y hy w hw).le
  have h1 := discrim_le_zero (a := g y u u) (b := 2 * g y u v) (c := g y v v) fun x => by
    have := hpos (x • u + v)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg.symm y v u] at this
    linarith
  rw [discrim] at h1
  rw [sectionalCurvature]
  refine div_nonneg ?_ (by linarith)
  rwa [hg.apply_curvature_swap hy, neg_neg]

/-- **The standard solutions of the library** are those that start from the standard cap and have
non-negative curvature. -/
theorem isStandardSolution_iff
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)} {T : ℝ} :
    _root_.Riemannian.IsStandardSolution (fun t => (g t).inner) T ↔
      IsStandardSolution g T ∧ g 0 = capMetric n ∧
        ∀ t ∈ Ico 0 T, ∀ x u v : EuclideanSpace ℝ (Fin n),
          0 ≤ sectionalCurvature (g t).inner x u v := by
  refine ⟨fun h => ?_, fun h => h.1.isStandardSolution h.2.1 h.2.2⟩
  have h0 : g 0 = capMetric n := _root_.Riemannian.ContMDiffRiemannianMetric.ext_inner fun x v w =>
    congrArg (fun L : Space n →L[ℝ] Space n →L[ℝ] ℝ => L v w) (congrFun h.initial x)
  refine ⟨⟨?_, h0 ▸ isStandardInitialMetric_capMetric n, fun J hJ hJc => ?_⟩, h0, fun t ht x u v =>
    sectionalCurvature_nonneg (h.isFlowOn.isMetricOn t) (mem_univ x) (h.nonneg t ht x u v)⟩
  · obtain ⟨g', hg', hG⟩ := _root_.Riemannian.exists_isRicciFlowOn_of_charts (κ := Unit)
      (P := fun _ => OpenPartialHomeomorph.refl (Space n)) (I := Ico 0 T)
      (fun _ => by simp [chartedSpaceSelf_atlas]) (by simp [iUnion_const])
      (fun _ t => (g t).inner) ordConnected_Ico ⟨0, ⟨le_rfl, h.pos⟩, T / 2,
        ⟨by linarith [h.pos], by linarith [h.pos]⟩, by linarith [h.pos]⟩
      (fun _ => by simpa using h.isFlowOn) fun t _ _ _ y _ _ =>
        Filter.Eventually.of_forall fun z u v => by simp; rfl
    refine hg'.congr fun t ht =>
      _root_.Riemannian.ContMDiffRiemannianMetric.ext_inner fun x v w => ?_
    have h1 := hG t ht () x (mem_univ x)
    have h2 := (_root_.Riemannian.Global.chartG_eq_of_inner (g := g' t) (fun _ => rfl) x).1
    rw [_root_.Riemannian.Global.chartG, chartAt_self_eq] at h2
    exact congrArg (fun L : Space n →L[ℝ] Space n →L[ℝ] ℝ => L v w) (h1.symm.trans (congrFun h2 x))
  · obtain rfl | hJ' := J.eq_empty_or_nonempty
    · exact ⟨0, fun t ht => ht.elim⟩
    obtain ⟨C, hC⟩ := h.bounded (sSup J) (hJ (hJc.sSup_mem hJ')).2 0
    refine ⟨√C, fun t ht x => ?_⟩
    obtain ⟨h2, h3⟩ := _root_.Riemannian.Global.chartG_eq_of_inner (g := g t) (fun _ => rfl) x
    rw [_root_.Riemannian.Global.curvatureNorm_eq_sqrt_derivSq_zero,
      _root_.Riemannian.Global.derivSq, h2, h3]
    exact Real.sqrt_le_sqrt (hC t ⟨(hJ ht).1, le_csSup hJc.bddAbove ht⟩ x)

end Published3.RicciFlow
