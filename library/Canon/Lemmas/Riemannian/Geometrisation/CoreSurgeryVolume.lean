/-
The metric of a manifold in which a piece is replaced by a tube, and its volume.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CoreSurgeryAtlas
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeVolume
import Canon.Lemmas.Riemannian.Geometrisation.ParamMetric
import Canon.Lemmas.Riemannian.Geometrisation.WarpedScalar
import Canon.Lemmas.Riemannian.Global.ImageVolume

/-!
# The metric and volume after replacing a piece by a tube

* `Riemannian.CoreSurgery.exists_metric`: the space of a replacement carries a metric with scalar
  curvature bounded below as on the part that is kept and on the tube, whose volume is at most
  that of the part plus that of the tube.
-/

open Bundle Set Metric Topology MeasureTheory Riemannian Hyperbolic
open scoped Manifold ContDiff ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

namespace CoreSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
  {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] (P : CoreSurgery g N)

/-- The metrics of the atlas are metrics on their domains. -/
theorem isMetricOn_atlas (a : P.atlas.ι) : IsMetricOn (P.atlas.metric a) (P.atlas.dom a) := by
  refine ⟨P.atlas.isOpen_dom a, P.atlas.contDiffOn_metric a, ?_,
    fun z hz u hu => P.atlas.pos a z hz u hu⟩
  rcases a with a | u | u
  · exact (isMetricOn_chartMetric g (P.mem_atlas a)).symm
  · exact P.isMetricOn_tubeMetric.symm
  · exact fun z v w => warpedMetric_comm Real.exp Real.exp z v w

/-- The scalar curvature of the atlas. -/
theorem le_scal_atlas {s : ℝ} (hs : s ≤ -6) (hscal : ∀ x ∈ P.part, s ≤ Global.scal g x)
    (hric : ∀ r, 0 < r → deriv (deriv P.f) r / P.f r + deriv (deriv P.h) r / P.h r +
      deriv P.f r * deriv P.h r / (P.f r * P.h r) ≤ 3)
    (a : P.atlas.ι) {y : E3} (hy : y ∈ P.atlas.dom a) :
    s ≤ Coord.scal (P.atlas.metric a) y := by
  rcases a with a | u | u
  · have hy' : y ∈ P.pieceDom a := hy
    have h := Global.scal_eq g (P.mem_atlas a) ((P.chart a).map_target hy'.1)
    rw [(P.chart a).right_inv hy'.1] at h
    exact (hscal _ hy'.2).trans_eq h
  · have hy0 : 0 < y 0 := hy.1
    have hc := P.tube.c_pos
    have hf := P.f_pos _ hy0
    have hh := P.h_pos (y 0)
    refine hs.trans (Coord.neg_six_le_scal_warpedMetric (f := fun r => P.tube.c * P.f r)
      (h := fun r => P.tube.c * P.h r)
      (contDiff_const.mul (P.contDiff_f.of_le (by norm_cast))).contDiffAt
      (contDiff_const.mul (P.contDiff_h.of_le (by norm_cast))).contDiffAt
      (mul_pos hc hf).ne' (mul_pos hc hh).ne' ?_)
    simp only [deriv_const_mul_field']
    refine le_of_eq_of_le ?_ (hric _ hy0)
    field_simp
  · refine hs.trans_eq (Eq.symm ?_)
    show Coord.scal (warpedMetric Real.exp Real.exp) y = -6
    simpa only [one_mul] using
      Coord.scal_warpedMetric_of_forall_mul_exp (A := 1) (B := 1) one_ne_zero one_ne_zero y

/-- **The metric after replacing a piece by a tube.** -/
theorem exists_metric [T2Space M] [MeasurableSpace M] [BorelSpace M] [T2Space N] [Countable P.idx]
    {s : ℝ} (hs : s ≤ -6) (hscal : ∀ x ∈ P.part, s ≤ Global.scal g x)
    (hric : ∀ r, 0 < r → deriv (deriv P.f) r / P.f r + deriv (deriv P.h) r / P.h r +
      deriv P.f r * deriv P.h r / (P.f r * P.h r) ≤ 3) :
    ∃ (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N)
      (G : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)),
      (∀ x, s ≤ Global.scal G x) ∧ Riemannian.volume G ≤
        Riemannian.volumeMeasure g P.part + ENNReal.ofReal
          (P.tube.c * (2 * Real.pi * |P.tube.height|) *
            ∫ r in (0 : ℝ)..P.tube.R, P.f r * P.h r) := by
  obtain ⟨cs, m, G, hG⟩ := P.atlas.exists_metric
  refine ⟨cs, m, G, fun x => ?_, ?_⟩
  · obtain ⟨a, y, hy, rfl⟩ := P.atlas.cover x
    exact (P.le_scal_atlas hs hscal hric a hy).trans_eq
      ((hG a).2.2 y hy (P.isMetricOn_atlas a)).symm
  let _ : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  have : Countable P.atlas.ι := inferInstanceAs (Countable (P.idx ⊕ (Unit ⊕ Unit)))
  have : SecondCountableTopology N := P.atlas.secondCountableTopology
  -- the part that is kept
  have hpart : Riemannian.volumeMeasure G (P.incl '' P.part) ≤
      Riemannian.volumeMeasure g P.part := by
    rcases P.part.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    have : Nonempty P.idx := ⟨(P.exists_mem_source x hx).choose⟩
    obtain ⟨e, he⟩ := exists_surjective_nat P.idx
    let A : ℕ → Set M := disjointed fun k => P.part ∩ (P.chart (e k)).source
    have hA : ∀ k, MeasurableSet (A k) := fun k => MeasurableSet.disjointed
      (fun k => (P.isOpen_part.inter (P.chart (e k)).open_source).measurableSet) k
    have hAsub : ∀ k, A k ⊆ P.part ∩ (P.chart (e k)).source := fun k => disjointed_subset _ k
    have hAU : ⋃ k, A k = P.part := by
      rw [iUnion_disjointed, ← inter_iUnion]
      refine inter_eq_left.2 fun y hy => ?_
      obtain ⟨a, ha⟩ := P.exists_mem_source y hy
      obtain ⟨k, rfl⟩ := he a
      exact mem_iUnion.2 ⟨k, ha⟩
    rw [← hAU, image_iUnion, measure_iUnion (disjoint_disjointed _) hA]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => le_of_eq ?_)
    set c := P.chart (e k)
    have hc := P.mem_atlas (e k)
    have hB : MeasurableSet (c '' A k) := by
      rw [c.image_eq_target_inter_inv_preimage ((hAsub k).trans inter_subset_right), inter_comm]
      exact measurableSet_symm_preimage_inter_target (hA k) c
    have hBd : c '' A k ⊆ P.pieceDom (e k) := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨c.map_source (hAsub k hy).2, ?_⟩
      show c.symm (c y) ∈ P.part
      rw [c.left_inv (hAsub k hy).2]
      exact (hAsub k hy).1
    have e1 : P.pieceParam (e k) '' (c '' A k) = P.incl '' A k := by
      rw [image_image]
      exact image_congr fun y hy => congrArg P.incl (c.left_inv (hAsub k hy).2)
    have e2 : c.symm '' (c '' A k) = A k :=
      c.symm_image_image_of_subset_source ((hAsub k).trans inter_subset_right)
    calc Riemannian.volumeMeasure G (P.incl '' A k)
        = ∫⁻ y in c '' A k, gramDensity (chartMetric g.inner c y) := by
          rw [← e1]
          exact volumeMeasure_image_eq_lintegral_gramDensity (P.isOpen_pieceDom (e k))
            (hG (.inl (e k))).1 (hG (.inl (e k))).2.1 hB hBd fun y hy z hz h =>
              c.symm.injOn (hBd hy).1 (hBd hz).1 (P.injOn_incl (hBd hy).2 (hBd hz).2 h)
      _ = Riemannian.volumeMeasure g (A k) := by
          conv_rhs => rw [← e2]
          exact (volumeMeasure_image_eq_lintegral_gramDensity c.open_target
            (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc))
            (fun y _ a b => rfl) hB (fun y hy => (hBd hy).1)
            fun y hy z hz h => c.symm.injOn (hBd hy).1 (hBd hz).1 h).symm
  -- the tube
  obtain ⟨D, hD, hDvol, hDex, hDuniq⟩ := exists_lattice_fundamental_set (τ := P.tube.shear)
    (div_pos Real.two_pi_pos P.tube.c_pos) P.tube.height_ne
  let S : Set E3 := {z : E3 | z 0 ∈ Ioc 0 P.tube.R ∧ (⟨z 1, z 2⟩ : ℂ) ∈ D}
  have hsub : S ⊆ P.tube.dom := fun z hz => ⟨hz.1.1, hz.1.2.trans_lt P.tube.lt_reach⟩
  have hfm : Measurable fun r => P.tube.c * P.f r :=
    (continuous_const.mul P.contDiff_f.continuous).measurable
  have hhm : Measurable fun r => P.tube.c * P.h r :=
    (continuous_const.mul P.contDiff_h.continuous).measurable
  have htube : Riemannian.volumeMeasure G (P.tube.param '' S) = ENNReal.ofReal
      (P.tube.c * (2 * Real.pi * |P.tube.height|) *
        ∫ r in (0 : ℝ)..P.tube.R, P.f r * P.h r) := by
    rw [volumeMeasure_image_eq_lintegral_gramDensity (φ := P.tube.param) (G := P.tubeMetric)
      P.tube.isOpen_dom (hG (.inr (.inl ()))).1 (hG (.inr (.inl ()))).2.1
      (lintegral_gramDensity_warpedMetric hfm hhm measurableSet_Ioc hD).1 hsub
      fun z hz z' hz' h => by
        obtain ⟨h0, k, n, h1, h2⟩ := P.tube.eq_of_param_eq (hsub hz) (hsub hz') h
        obtain ⟨e1, e2⟩ := hDuniq z z' k n hz.2 hz'.2 h1 h2
        ext j
        fin_cases j <;> simp [h0, e1, e2],
      tubeMetric, (lintegral_gramDensity_warpedMetric hfm hhm measurableSet_Ioc hD).2, hDvol]
    have hi : IntegrableOn (fun r => P.tube.c ^ 2 * (P.f r * P.h r)) (Ioc 0 P.tube.R) :=
      ((continuous_const.mul (P.contDiff_f.continuous.mul
        P.contDiff_h.continuous)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
    have hc := P.tube.c_pos
    have h1 : ∫⁻ r in Ioc 0 P.tube.R,
        ENNReal.ofReal |P.tube.c * P.f r * (P.tube.c * P.h r)| =
        ENNReal.ofReal (P.tube.c ^ 2 * ∫ r in (0 : ℝ)..P.tube.R, P.f r * P.h r) := by
      rw [intervalIntegral.integral_of_le P.tube.R_pos.le, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).2
          (Filter.Eventually.of_forall fun r hr =>
            mul_nonneg (sq_nonneg _) (mul_pos (P.f_pos r hr.1) (P.h_pos r)).le))]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      show ENNReal.ofReal |P.tube.c * P.f r * (P.tube.c * P.h r)| = _
      rw [abs_of_pos (mul_pos (mul_pos hc (P.f_pos r hr.1)) (mul_pos hc (P.h_pos r)))]
      congr 1
      ring
    rw [h1, ← ENNReal.ofReal_mul' (by positivity)]
    congr 1
    field_simp
  -- the core circle
  let circ : Set E3 := {y | (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0}
  have hcirc : Riemannian.volumeMeasure G (P.tube.coreParam '' circ) = 0 := by
    have hW := PinchedFilling.isOpen_domCore P.tube.core
    obtain ⟨C, hCW, hC, hCinj, hCimg⟩ :=
      exists_measurableSet_injOn_image_eq hW P.tube.isLocalHomeomorphOn_coreParam
    have hcd : circ ⊆ PinchedFilling.domCore P.tube.core := fun y hy => by
      show ‖_‖ < P.tube.core
      rw [show (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0 from hy, norm_zero]
      exact P.tube.core_pos
    have hclosed : IsClosed circ := isClosed_eq
      (continuous_fst.comp (Tube.fermiHomeomorph.symm.continuous.comp
        UpperHalfSpace.horo.symm.continuous)) continuous_const
    refine measure_mono_null (t := P.tube.coreParam '' (C ∩ circ)) ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, hc, hce⟩ := hCimg.ge ⟨y, hcd hy, rfl⟩
      refine ⟨c, ⟨hc, ?_⟩, hce⟩
      have hn := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖)
        (P.tube.injective_inside hce)
      rw [Tube.norm_core_fst P.tube.R_pos ((le_of_lt (hCW hc)).trans P.tube.core_le),
        Tube.norm_core_fst P.tube.R_pos ((le_of_lt (hcd hy)).trans P.tube.core_le),
        show (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0 from hy, norm_zero,
        zero_div, div_eq_zero_iff] at hn
      exact norm_eq_zero.1 (hn.resolve_right P.tube.R_pos.ne')
    · rw [volumeMeasure_image_eq_lintegral_gramDensity (φ := P.tube.coreParam)
        (G := warpedMetric Real.exp Real.exp) hW (hG (.inr (.inr ()))).1
        (hG (.inr (.inr ()))).2.1 (hC.inter hclosed.measurableSet)
        (inter_subset_left.trans hCW) (hCinj.mono inter_subset_left)]
      exact setLIntegral_measure_zero _ _
        (measure_mono_null inter_subset_right volume_coreCircle_eq_zero)
  rw [← volumeMeasure_univ]
  have hcov : (univ : Set N) ⊆
      P.incl '' P.part ∪ (P.tube.param '' S ∪ P.tube.coreParam '' circ) := by
    intro p _
    rcases P.exists_eq p with ⟨a, y, hy, rfl⟩ | ⟨z, h0, h1, rfl⟩ | ⟨y, hy, rfl⟩
    · exact .inl ⟨_, hy.2, rfl⟩
    · obtain ⟨k, n, hkn⟩ := hDex z
      refine .inr (.inl ⟨_, ⟨?_, ?_⟩, P.tube.param_add k n (h1.trans_lt P.tube.lt_reach)⟩)
      · simpa using ⟨h0, h1⟩
      · simpa [add_assoc] using hkn
    · exact .inr (.inr ⟨y, hy, rfl⟩)
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add hpart ?_))
  refine (measure_union_le _ _).trans ?_
  rw [hcirc, htube, add_zero]

end CoreSurgery

end Riemannian
