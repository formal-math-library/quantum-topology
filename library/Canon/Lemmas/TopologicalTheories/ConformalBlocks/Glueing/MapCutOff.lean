/-
Closed real forms cut off near finitely many points and pulled back along a collapse.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearTheta
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy

/-!
# Cut-off forms on a glued surface

A closed real form differs by an exact form of small energy from one which vanishes near given
points: a local primitive which vanishes at a point is multiplied by a cut-off function of small
radius, and the derivative of the product stays bounded while the area of its support tends to
zero.  A closed field which vanishes near the two points of a glueing pulls back along the
collapse to a closed field.

## Main results

* `FarTopology.ConformalBlocks.exists_cutOff_realClosedForm`: the exact form of small energy.
* `FarTopology.ConformalBlocks.exists_cutOff_realField`: harmonic forms cut off.
* `FarTopology.ConformalBlocks.exists_isClosedField_collapse`: the pull-back along the collapse.
-/

open Set Filter AlgebraicTopology BordismB MeasureTheory StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

section Plane

/-- A real function which vanishes at the centre of a disc agrees near the centre with a test
function of the disc whose `∂̄` has small energy. -/
theorem exists_contDiff_cutOff {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ ∞ u (Metric.ball c R)) (hu0 : u c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℂ → ℝ, ∃ r : ℝ, 0 < r ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.ball c R ∧ r ≤ R ∧ (∀ z ∈ Metric.ball c r, ψ z = u z) ∧
      ∫ z, Complex.normSq (wirtingerBar (fun w => (ψ w : ℂ)) z) ≤ ε := by
  set B := Metric.closedBall c (R / 2)
  have hBR : B ⊆ Metric.ball c R := Metric.closedBall_subset_ball (half_lt_self hR)
  have hud : ∀ z ∈ Metric.ball c R, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  obtain ⟨L, hL⟩ := (isCompact_closedBall c (R / 2)).exists_bound_of_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hBR)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL c (Metric.mem_closedBall_self (by linarith)))
  have hgrow : ∀ z ∈ B, |u z| ≤ L * ‖z - c‖ := fun z hz => by
    simpa [hu0] using (convex_closedBall c (R / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hud w (hBR hw)) hL (Metric.mem_closedBall_self (by linarith)) hz
  set uC : ℂ → ℂ := fun z => (u z : ℂ) with huC
  have huCd : ∀ z ∈ Metric.ball c R, DifferentiableAt ℝ uC z := fun z hz =>
    Complex.ofRealCLM.differentiableAt.comp z (hud z hz)
  obtain ⟨L', hL'⟩ := (isCompact_closedBall c (R / 2)).exists_bound_of_continuousOn
    ((contDiffOn_wirtinger Metric.isOpen_ball
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hu)).2.continuousOn.mono hBR)
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set bC : ℂ → ℂ := fun w => (b w : ℂ) with hbC
  have hbd : ContDiff ℝ ∞ bC := Complex.ofRealCLM.contDiff.comp b.contDiff
  obtain ⟨M, hM⟩ := (contDiff_wirtinger hbd).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger (b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ))
      Complex.ofReal_zero)).2
  set K : ℝ := M * (2 * L) + L'
  obtain ⟨r, hr, hrR, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r ≤ R ∧ K ^ 2 * (4 * r ^ 2 * Real.pi) ≤ ε := by
    have hc : Continuous fun r : ℝ => K ^ 2 * (4 * r ^ 2 * Real.pi) := by fun_prop
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), K ^ 2 * (4 * r ^ 2 * Real.pi) ≤ ε :=
      (hc.tendsto' 0 0 (by simp)).eventually (eventually_le_nhds hε)
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), 4 * r ≤ R :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
        (eventually_le_nhds hR)
    obtain ⟨r, ⟨h, h'⟩, hr⟩ := (((h2.and h1).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), _).exists
    exact ⟨r, hr, h, h'⟩
  have h2r : Metric.closedBall c (2 * r) ⊆ B := Metric.closedBall_subset_closedBall (by linarith)
  set w : ℂ → ℂ := fun z => (z - c) / (r : ℂ) with hw
  have hwn : ∀ z, ‖w z‖ = ‖z - c‖ / r := fun z => by simp [hw, abs_of_pos hr]
  set χ : ℂ → ℝ := fun z => b (w z) with hχ
  have hχd : ContDiff ℝ ∞ χ := b.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have hχ0 : ∀ z ∉ Metric.closedBall c (2 * r), χ z = 0 := fun z hz => by
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, hwn, le_div_iff₀ hr]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    show (2 : ℝ) * r ≤ _
    linarith
  set ψ : ℂ → ℝ := fun z => χ z * u z with hψ
  have hts : tsupport ψ ⊆ Metric.closedBall c (2 * r) := closure_minimal
    (fun z hz => by_contra fun h => hz (by simp [hψ, hχ0 z h])) Metric.isClosed_closedBall
  have hψd : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ Metric.closedBall c (2 * r)
    · exact hχd.contDiffAt.mul
        (hu.contDiffAt (Metric.isOpen_ball.mem_nhds (hBR (h2r hz))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      simp [hψ, hχ0 y hy]
  refine ⟨ψ, r, hr, hψd, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall c (2 * r)) (subset_tsupport ψ |>.trans hts),
    hts.trans (h2r.trans hBR), by linarith, fun z hz => ?_, ?_⟩
  · have : χ z = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, hwn, div_le_iff₀ hr]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      show _ ≤ (1 : ℝ) * r
      linarith)
    simp [hψ, this]
  · have hbound : ∀ z ∈ Metric.closedBall c (2 * r),
        ‖wirtingerBar (fun y => (ψ y : ℂ)) z‖ ≤ K := by
      intro z hz
      have hzR := hBR (h2r hz)
      have hwd : DifferentiableAt ℂ w z := by fun_prop
      have hχC : DifferentiableAt ℝ (bC ∘ w) z :=
        ((hbd.differentiable (by simp)).differentiableAt).comp z (hwd.restrictScalars ℝ)
      have he : (fun y => (ψ y : ℂ)) = fun y => (bC ∘ w) y * uC y := funext fun y => by
        simp [hψ, hbC, huC, hχ]
      rw [he, (wirtinger_mul hχC (huCd z hzR)).2,
        (wirtinger_comp_holomorphic (hbd.differentiable (by simp)).differentiableAt hwd).2,
        show deriv w z = 1 / (r : ℂ) by
          rw [hw, deriv_div_const, deriv_sub_const, deriv_id'']]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_conj, norm_div, norm_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, one_div]
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
        have hzc : ‖z - c‖ ≤ 2 * r := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
        calc ‖wirtingerBar bC (w z)‖ * r⁻¹ * |u z| ≤ M * r⁻¹ * (L * (2 * r)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (by positivity))
                ((hgrow z (h2r hz)).trans (mul_le_mul_of_nonneg_left hzc hL0)) (abs_nonneg _)
                (by positivity)
          _ = M * (2 * L) := by field_simp
      · rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hL' z (h2r hz))
        simp [hbC, abs_of_nonneg b.nonneg, b.le_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall c (2 * r))
      fun z hz => by
        simp [(wirtinger_of_notMem_tsupport (f := fun w => (ψ w : ℂ)) fun h =>
          hz (hts (tsupport_comp_subset Complex.ofReal_zero ψ h))).2]]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine ((norm_setIntegral_le_of_norm_le_const
      (C := K ^ 2) measure_closedBall_lt_top fun z hz => ?_).trans ?_)
    · rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) 2
    · refine le_trans (le_of_eq ?_) hrε
      rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * r), ENNReal.coe_toReal,
        NNReal.coe_real_pi]
      ring

end Plane

section Curve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {a : atlas ℂ X → ℂ → ℂ}

/-- A closed real form is cancelled near a point by an exact form of small energy, with support
near the point. -/
theorem exists_cutOff_point (ha : a ∈ realClosedForms X) {W : Set X} (hW : IsOpen W) {x : X}
    (hx : x ∈ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Set X) (F : X → ℝ), IsOpen N ∧ x ∈ N ∧
      IsSmoothFunction (fun y => (F y : ℂ)) ∧ tsupport (fun y => (F y : ℂ)) ⊆ W ∧
      formEnergy (dbar fun y => (F y : ℂ)) ≤ ε ∧
      ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ N →
        a e z + del (fun y => (F y : ℂ)) e z = 0 := by
  obtain ⟨U, g, hxU, hg⟩ := ha.2 x
  let e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hxe : x ∈ e.1.source := mem_chart_source ℂ x
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    (e.1.isOpen_inter_preimage_symm (hg.isOpen.inter hW)) (e.1 x)
    ⟨e.1.map_source hxe, by rw [mem_preimage, e.1.left_inv hxe]; exact ⟨hxU, hx⟩⟩
  have hu : ContDiffOn ℝ ∞ (fun z => g x - g (e.1.symm z)) (Metric.ball (e.1 x) R) := fun z hz =>
    (contDiffAt_const.sub (contDiffAt_chartReading hg.isOpen hg.contMDiffOn e.2 (hball hz).1
      (hball hz).2.1).1).contDiffWithinAt
  obtain ⟨ψ, r, hr, hψd, hψc, hψs, hrR, hψu, hψE⟩ :=
    exists_contDiff_cutOff hR hu (by simp [e.1.left_inv hxe]) hε
  let φ : ℂ → ℂ := fun z => (ψ z : ℂ)
  have hts : tsupport φ ⊆ tsupport ψ := tsupport_comp_subset Complex.ofReal_zero ψ
  have hφd : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hψd
  have hφc : HasCompactSupport φ := hψc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hsub : tsupport φ ⊆ e.1.target := fun z hz => (hball (hψs (hts hz))).1
  have hF : (fun y => ((e.1.source.indicator (ψ ∘ e.1) y : ℝ) : ℂ)) =
      e.1.source.indicator (φ ∘ e.1) :=
    funext fun y => by by_cases hy : y ∈ e.1.source <;> simp [hy, φ]
  obtain ⟨hs, hsupp⟩ := isSmoothFunction_indicator e hφd hφc hsub
  refine ⟨e.1.source ∩ e.1 ⁻¹' Metric.ball (e.1 x) r, e.1.source.indicator (ψ ∘ e.1),
    e.1.isOpen_inter_preimage Metric.isOpen_ball, ⟨hxe, Metric.mem_ball_self hr⟩, hF ▸ hs, ?_, ?_,
    fun e' z hz hzN => ?_⟩
  · rw [hF]
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := hsupp hy
    exact (hball (hψs (hts hz))).2.2
  · rw [hF, dbar_indicator_eq e hφd hφc hsub, formEnergy_chartForm e (contDiff_wirtinger hφd).2
      (hasCompactSupport_wirtinger hφc).2 ((closure_minimal (fun y (hy : wirtingerBar φ y ≠ 0) =>
        by_contra fun h => hy (wirtinger_of_notMem_tsupport h).2) (isClosed_tsupport φ)).trans
          hsub)]
    exact hψE
  · have hzb := Metric.ball_subset_ball hrR hzN.2
    have hU : e'.1.symm z ∈ U := by
      simpa [e.1.left_inv hzN.1] using (hball hzb).2.1
    have hev : ∀ᶠ y in 𝓝 (e'.1.symm z),
        e.1.source.indicator (ψ ∘ e.1) y - (fun y => (-1 : ℝ) * g y) y = g x := by
      filter_upwards [(e.1.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds hzN] with y hy
      rw [indicator_of_mem hy.1, Function.comp_apply, hψu _ hy.2, e.1.left_inv hy.1]
      ring
    have hneg := hg.const_smul (-1 : ℝ)
    rw [del, indicator_of_mem hz]
    change a e' z + wirtinger (chartReading (e.1.source.indicator (ψ ∘ e.1)) e'.1) z = 0
    rw [wirtinger_chartReading_congr hz hev
      (contDiffAt_chartReading hneg.isOpen hneg.contMDiffOn e'.2 hz hU).2,
      ← hneg.eq_wirtinger e' z hz hU]
    simp

/-- **A closed real form is cancelled near finitely many points** by an exact form of small
energy, with support near the points. -/
theorem exists_cutOff_realClosedForm (ha : a ∈ realClosedForms X) (Q : Finset X) {W : Set X}
    (hW : IsOpen W) (hQ : ↑Q ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Set X) (F : X → ℝ), IsOpen N ∧ ↑Q ⊆ N ∧
      IsSmoothFunction (fun y => (F y : ℂ)) ∧ tsupport (fun y => (F y : ℂ)) ⊆ W ∧
      formEnergy (dbar fun y => (F y : ℂ)) ≤ ε ∧
      ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ N →
        a e z + del (fun y => (F y : ℂ)) e z = 0 := by
  classical
  induction Q using Finset.induction_on generalizing W ε with
  | empty =>
    refine ⟨∅, fun _ => 0, isOpen_empty, by simp, isSmoothFunction_const _, by simp [tsupport],
      ?_, fun _ _ _ h => h.elim⟩
    simp only [Complex.ofReal_zero, dbar_const]
    simpa [formEnergy, integralForm, Cutoffs.integral] using hε.le
  | insert x Q hxQ ih =>
    obtain ⟨V, V', hV, hV', hxV, hQV, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := x)) Q.finite_toSet.isCompact (by simpa using hxQ)
    rw [Finset.coe_insert, Set.insert_subset_iff] at hQ
    obtain ⟨N₁, F₁, hN₁, hxN₁, hF₁, hS₁, hE₁, h₁⟩ := exists_cutOff_point ha (hW.inter hV)
      (x := x) ⟨hQ.1, hxV rfl⟩ (ε := ε / 4) (by linarith)
    obtain ⟨N₂, F₂, hN₂, hQN₂, hF₂, hS₂, hE₂, h₂⟩ := ih (hW.inter hV')
      (Set.subset_inter hQ.2 hQV) (ε := ε / 4) (by linarith)
    have he : (fun y => ((F₁ y + F₂ y : ℝ) : ℂ)) =
        (fun y => (F₁ y : ℂ)) + fun y => (F₂ y : ℂ) := funext fun y => by simp
    refine ⟨N₁ ∩ V ∪ N₂ ∩ V', fun y => F₁ y + F₂ y, (hN₁.inter hV).union (hN₂.inter hV'), ?_,
      he ▸ hF₁.add hF₂, ?_, ?_, fun e z hz hzN => ?_⟩
    · rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Or.inl ⟨hxN₁, hxV rfl⟩, fun y hy => Or.inr ⟨hQN₂ hy, hQV hy⟩⟩
    · rw [he]
      exact (tsupport_add _ _).trans (Set.union_subset (hS₁.trans Set.inter_subset_left)
        (hS₂.trans Set.inter_subset_left))
    · have h := formEnergy_sub_le (dbar_mem hF₁) (neg_mem (dbar_mem hF₂))
      have hn : formEnergy (-dbar fun y => (F₂ y : ℂ)) = formEnergy (dbar fun y => (F₂ y : ℂ)) := by
        simp [formEnergy, Complex.normSq_neg]
      rw [sub_neg_eq_add, hn] at h
      rw [he, (dbar_add hF₁ hF₂).1]
      linarith
    · rw [he, (dbar_add hF₁ hF₂).2, Pi.add_apply, Pi.add_apply]
      rcases hzN with ⟨h, hm⟩ | ⟨h, hm⟩
      · rw [(dbar_eq_zero_of_notMem e fun h' => Set.disjoint_left.1 hdisj hm (hS₂ h').2).1,
          add_zero]
        exact h₁ e z hz h
      · rw [(dbar_eq_zero_of_notMem e fun h' => Set.disjoint_left.1 hdisj (hS₁ h').2 hm).1,
          zero_add]
        exact h₂ e z hz h

end Curve

section Field

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

/-- **Cut-off of a harmonic form near finitely many points.**  The real field of a holomorphic
family differs by an exact field of small energy from a closed field zero near the points. -/
theorem exists_cutOff_realField (Q : Finset S.carrier) {ε : ℝ} (hε : 0 < ε) :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ θ ∈ RiemannSurface.holomorphicOneForms S.carrier,
      ∃ (N : Set S.carrier) (F : S.carrier → ℝ) (η : CovectorField S.carrier),
        IsOpen N ∧ ↑Q ⊆ N ∧ IsSmoothFunction (fun x => (F x : ℂ)) ∧ IsClosedField η ∧
        (∀ x ∈ N, η x = 0) ∧ η = realField θ + realField (del fun x => (F x : ℂ)) ∧
        formEnergy (dbar fun x => (F x : ℂ)) ≤ ε := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro θ hθ
  obtain ⟨N, F, hN, hQN, hF, -, hE, h⟩ := exists_cutOff_realClosedForm
    (holomorphicOneForms_le_realClosedForms hθ) Q isOpen_univ (subset_univ _) hε
  have hFs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F := by
    simpa [Function.comp_def] using Complex.reCLM.contMDiff.comp (contMDiff_of_isSmoothFunction hF)
  refine ⟨N, F, _, hN, hQN, hF, ?_, fun x hx => ?_, rfl, hE⟩
  · obtain ⟨hc, -⟩ := isClosedField_realField C.hasRegularCharts C.contMDiffOn_chart hθ
    exact hc.add fun x => ⟨univ, _, mem_univ x,
      isPrimitiveOn_realField_del C.hasRegularCharts C.contMDiffOn_chart hFs⟩
  · rw [← map_add]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [realField_apply]
    have hx' : (chartAt ℂ x).symm (chartAt ℂ x x) ∈ N := by
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    show ((2 * ((θ + del fun y => (F y : ℂ)) (chartMem x) (chartAt ℂ x x) *
      coordinateDifferential (chartAt ℂ x) x v).re : ℝ) : ℂ) = 0
    rw [Pi.add_apply, Pi.add_apply, h (chartMem x) _ (mem_chart_target ℂ x) hx']
    simp

end Field

section Collapse

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- A closed field vanishing near `p` and `q` pulls back along the collapse. -/
theorem exists_isClosedField_collapse (G : S.Glueing p q g S')
    {η : CovectorField S.surface.carrier} (hη : IsClosedField η)
    (hp : ∀ᶠ y in 𝓝 (p : S.surface.carrier), η y = 0)
    (hq : ∀ᶠ y in 𝓝 (q : S.surface.carrier), η y = 0) :
    ∃ η' : CovectorField S'.surface.carrier, IsClosedField η' ∧
      (∀ y ∉ range G.seam, η' y = (η (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y)) ∧
      ∀ y ∈ range G.seam, η' y = 0 := by
  classical
  obtain ⟨Dp, hDp, hDpo, hpD⟩ := eventually_nhds_iff.1 hp
  obtain ⟨Dq, hDq, hDqo, hqD⟩ := eventually_nhds_iff.1 hq
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier)
  set N := n '' (Dp ∪ Dq)
  have hNo : IsOpen N :=
    isOpen_image_pinchMap (hDpo.union hDqo) (iff_of_true (Or.inl hpD) (Or.inr hqD))
  let η' : CovectorField S'.surface.carrier := fun y =>
    if y ∈ range G.seam then 0 else (η (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y)
  refine ⟨η', fun y => ?_, fun y hy => if_neg hy, fun y hy => if_pos hy⟩
  by_cases hy : y ∈ range G.seam
  · refine ⟨(fun z => n (G.collapse z)) ⁻¹' N, fun _ => 0, ?_,
      hNo.preimage G.continuous_pinch, contMDiffOn_const, fun z hz => ?_⟩
    · show n (G.collapse y) ∈ N
      rw [(G.mem_range_seam_iff y).1 hy]
      exact mem_image_of_mem n (Or.inl hpD)
    · refine Eq.trans ?_ mfderiv_const.symm
      by_cases hzs : z ∈ range G.seam
      · exact if_pos hzs
      · refine (if_neg hzs).trans ?_
        obtain ⟨x, hx, he⟩ := hz
        have h0 : η (G.collapse z) = 0 := by
          rcases (pinchMap_eq_iff _ _ x (G.collapse z)).1 he with rfl | ⟨-, h⟩ | ⟨-, h⟩
          · exact hx.elim (hDp _) (hDq _)
          · exact h ▸ hDq _ hqD
          · exact h ▸ hDp _ hpD
        rw [h0]
        rfl
  · obtain ⟨U, f, hxU, hf⟩ := hη (G.collapse y)
    refine ⟨(range G.seam)ᶜ ∩ G.collapse ⁻¹' U, f ∘ G.collapse, ⟨hy, hxU⟩,
      G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
        G.isClosed_range_seam.isOpen_compl hf.isOpen,
      hf.smooth.comp (G.contMDiffOn_collapse.mono inter_subset_left) fun z hz => hz.2,
      fun z hz => ?_⟩
    refine (if_neg hz.1).trans ?_
    rw [hf.eq_differential _ hz.2]
    exact (mfderiv_comp z (hf.mdifferentiableAt hz.2)
      ((G.contMDiffAt_collapse hz.1).mdifferentiableAt (by simp))).symm

end Collapse

end FarTopology.ConformalBlocks

end
