/-
Gluing approximations of the two charts to approximations by maps of the sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BochnerLimit
import Canon.Lemmas.Riemannian.Surgery.Width.ChartTransfer

/-!
# Approximation by maps of the sphere

A map of the sphere whose halves are limits with two derivatives on the discs of radii `2 r` and
`r⁻¹` is such a limit, on the discs of radii `r` and `r⁻¹`, of smooth maps of the sphere: the
approximations are glued by a cut-off in `r < |z| < 2 r`, where limits of derivatives are
determined by the limits of the maps.

## Main results

* `Riemannian.Width.exists_isSphereJetLimit`: the glued approximations.
* `Riemannian.Width.isEnergyDensities_of_tendsto`: the energy and curvature densities of the first
  chart are those of the sphere.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first derivative at `1 / w` of a map read in the chart at infinity, from that at `w`. -/
def inverseFst (w : ℂ) (P : ℂ →L[ℝ] E) : ℂ →L[ℝ] E :=
  P.comp (ContinuousLinearMap.mul ℝ ℂ (-w ^ 2))

/-- The second derivative at `1 / w` of a map read in the chart at infinity, from those at `w`. -/
def inverseSnd (w : ℂ) (P : ℂ →L[ℝ] E) (H : ℂ →L[ℝ] ℂ →L[ℝ] E) : ℂ →L[ℝ] ℂ →L[ℝ] E :=
  H.bilinearComp (ContinuousLinearMap.mul ℝ ℂ (-w ^ 2)) (ContinuousLinearMap.mul ℝ ℂ (-w ^ 2)) +
    (ContinuousLinearMap.compL ℝ ℂ ℂ E P).comp
      ((ContinuousLinearMap.mul ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ (2 * w ^ 3)))

omit [FiniteDimensional ℝ E] in
/-- The two derivatives of a smooth map read in the chart at infinity. -/
theorem fderiv_comp_inv_eq_inverse {a : ℂ → E} (ha : ContDiff ℝ ∞ a) {w : ℂ} (hw : w ≠ 0) :
    fderiv ℝ (fun z => a z⁻¹) w = inverseFst w⁻¹ (fderiv ℝ a w⁻¹) ∧
      fderiv ℝ (fderiv ℝ fun z => a z⁻¹) w =
        inverseSnd w⁻¹ (fderiv ℝ a w⁻¹) (fderiv ℝ (fderiv ℝ a) w⁻¹) := by
  have hJ := isJetInverse_of_eq (u := fun z => a z⁻¹) (ha.of_le (WithTop.coe_le_coe.2 le_top))
    (fun z _ => rfl) (inv_ne_zero hw)
  simp only [inv_inv] at hJ
  refine ⟨ContinuousLinearMap.ext fun x => ?_,
    ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_⟩
  · simp [inverseFst, hJ.first, mul_comm]
  · simp [inverseSnd, hJ.second, mul_comm, mul_left_comm, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- Where `|w| ≤ M` the transformations are bounded. -/
theorem norm_inverse_sub_le {w : ℂ} {M : ℝ} (hM : 1 ≤ M) (hw : ‖w‖ ≤ M) (P P₀ : ℂ →L[ℝ] E)
    (H H₀ : ℂ →L[ℝ] ℂ →L[ℝ] E) :
    ‖inverseFst w P - inverseFst w P₀‖ ≤ M ^ 2 * ‖P - P₀‖ ∧
      ‖inverseSnd w P H - inverseSnd w P₀ H₀‖ ≤ 2 * M ^ 4 * (‖H - H₀‖ + ‖P - P₀‖) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h1 : ∀ x : ℂ, ‖(-w ^ 2) * x‖ ≤ M ^ 2 * ‖x‖ := fun x => by
    rw [norm_mul, norm_neg, norm_pow]
    gcongr
  have h3 : ‖2 * w ^ 3‖ ≤ 2 * M ^ 4 := by
    rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg w) hw 3).trans
      (pow_le_pow_right₀ hM (by norm_num))) zero_le_two
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_,
    ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_⟩
  · rw [show (inverseFst w P - inverseFst w P₀) x = (P - P₀) (-w ^ 2 * x) by simp [inverseFst]]
    refine ((P - P₀).le_opNorm _).trans ?_
    calc ‖P - P₀‖ * ‖-w ^ 2 * x‖ ≤ ‖P - P₀‖ * (M ^ 2 * ‖x‖) := by gcongr; exact h1 x
      _ = _ := by ring
  · rw [show (inverseSnd w P H - inverseSnd w P₀ H₀) x y =
        (H - H₀) (-w ^ 2 * x) (-w ^ 2 * y) + (P - P₀) (2 * w ^ 3 * x * y) by
      simp [inverseSnd]; abel]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(H - H₀) (-w ^ 2 * x) (-w ^ 2 * y)‖ ≤
        ‖H - H₀‖ * (M ^ 2 * ‖x‖) * (M ^ 2 * ‖y‖) :=
      ((H - H₀).le_opNorm₂ _ _).trans (by gcongr <;> exact h1 _)
    have e2 : ‖(P - P₀) (2 * w ^ 3 * x * y)‖ ≤ ‖P - P₀‖ * (2 * M ^ 4 * ‖x‖ * ‖y‖) :=
      ((P - P₀).le_opNorm _).trans (by rw [norm_mul (2 * w ^ 3 * x) y, norm_mul]; gcongr)
    refine (add_le_add e1 e2).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (H - H₀)) (pow_nonneg hM0 4))
      (norm_nonneg x)) (norm_nonneg y)]

/-- Measurability on the disc of radius `2 r` passes to the annulus by inversion. -/
theorem aestronglyMeasurable_comp_inv {r : ℝ} (hr : 1 ≤ r) {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {f : ℂ → X}
    (hf : AEStronglyMeasurable f (volume.restrict (ball (0 : ℂ) (2 * r)))) :
    AEStronglyMeasurable (fun z => f z⁻¹) (volume.restrict (innerAnnulus r)) := by
  refine ⟨fun z => hf.mk f z⁻¹, hf.stronglyMeasurable_mk.comp_measurable measurable_inv, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' (isOpen_innerAnnulus r).measurableSet]
  filter_upwards [ae_comp_inv ((ae_restrict_iff' measurableSet_ball).1 hf.ae_eq_mk)] with z hz hzS
  exact hz (inv_mem_ball_of_mem_innerAnnulus hr hzS).2.1

omit [FiniteDimensional ℝ E] in
/-- The transformations are continuous. -/
theorem continuous_inverse :
    (Continuous fun p : ℂ × (ℂ →L[ℝ] E) => inverseFst p.1 p.2) ∧
      Continuous fun p : ℂ × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
        inverseSnd p.1 p.2.1 p.2.2 := by
  refine ⟨by unfold inverseFst; fun_prop, ?_⟩
  refine continuous_clm_apply.2 fun x => continuous_clm_apply.2 fun y => ?_
  simp only [inverseSnd, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply']
  fun_prop

/-- The limit of a sequence of continuous fields in a norm of a bounded set is integrable. -/
theorem memLp_one_of_tendsto {X : Type*} [NormedAddCommGroup X] {S : Set ℂ}
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) {T : ℕ → ℂ → X} {L : ℂ → X} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hT : ∀ n, Continuous (T n)) (hL : AEStronglyMeasurable L (volume.restrict S))
    (hlim : Tendsto (fun n => eLpNorm (fun z => T n z - L z) q (volume.restrict S)) atTop (𝓝 0)) :
    MemLp L 1 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds ENNReal.zero_lt_top)).exists
  have hTn : MemLp (T n) q (volume.restrict S) := by
    obtain ⟨M, hM⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn (hT n).continuousOn
    refine MemLp.of_bound (hT n).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hS] with z hz
    exact hM z (subset_closure hz)
  have hd : MemLp (fun z => T n z - L z) q (volume.restrict S) :=
    ⟨(hT n).aestronglyMeasurable.sub hL, hn⟩
  refine MemLp.congr_norm ((hTn.sub hd).mono_exponent hq) hL (ae_of_all _ fun z => ?_)
  simp

variable {a b : ℕ → ℂ → E} {f g : ℂ → E} {P Q : ℂ → ℂ →L[ℝ] E}
  {H H' : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E} {η : ℂ → ℝ} {r : ℝ}

/-- In the annulus the first approximation, read in the other chart, tends with two derivatives
to the transformed jet. -/
theorem tendsto_comp_inv (hr : 1 ≤ r) (ha : IsJetLimit (2 * r) a f P H) (hfg : ∀ z ≠ 0, f z = g z⁻¹)
    (hη : ContDiff ℝ ∞ η) (hη0 : η =ᶠ[𝓝 0] 0) (hη1 : ∀ z ∈ innerAnnulus r, η z = 1) :
    (∃ B, ∀ n, ∀ᵐ z ∂volume.restrict (innerAnnulus r), ‖η z • a n z⁻¹‖ ≤ B) ∧
    (∀ᵐ z ∂volume.restrict (innerAnnulus r),
        Tendsto (fun n => η z • a n z⁻¹) atTop (𝓝 (g z))) ∧
    ∃ (P' : ℂ → ℂ →L[ℝ] E) (H'' : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E),
      AEStronglyMeasurable P' (volume.restrict (innerAnnulus r)) ∧
      AEStronglyMeasurable H'' (volume.restrict (innerAnnulus r)) ∧
      Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (fun y => η y • a n y⁻¹) z - P' z) 4
        (volume.restrict (innerAnnulus r))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun z =>
          fderiv ℝ (fderiv ℝ fun y => η y • a n y⁻¹) z - H'' z) 2
        (volume.restrict (innerAnnulus r))) atTop (𝓝 0) := by
  set S := innerAnnulus r
  have hS : IsOpen S := (isOpen_innerAnnulus r)
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) (2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set c : ℕ → ℂ → E := fun n z => η z • a n z⁻¹
  have hc : ∀ n, ContDiff ℝ ∞ (c n) := fun n => contDiff_smul_comp_inv hη hη0 (ha.contDiff n)
  -- the jets of `c n` in the annulus
  have hjet : ∀ n, ∀ z ∈ S, c n z = a n z⁻¹ ∧
      fderiv ℝ (c n) z = inverseFst z⁻¹ (fderiv ℝ (a n) z⁻¹) ∧
      fderiv ℝ (fderiv ℝ (c n)) z =
        inverseSnd z⁻¹ (fderiv ℝ (a n) z⁻¹) (fderiv ℝ (fderiv ℝ (a n)) z⁻¹) := by
    intro n z hz
    have he : c n =ᶠ[𝓝 z] fun y => a n y⁻¹ :=
      eventually_of_mem (hS.mem_nhds hz) fun y hy => by simp [c, hη1 y hy]
    obtain ⟨h1, h2⟩ :=
      fderiv_comp_inv_eq_inverse (ha.contDiff n) (inv_mem_ball_of_mem_innerAnnulus hr hz).1
    exact ⟨he.eq_of_nhds, he.fderiv_eq.trans h1, he.fderiv.fderiv_eq.trans h2⟩
  have hw2 : ∀ z ∈ S, ‖z⁻¹‖ ≤ 2 * r := fun z hz =>
    (mem_ball_zero_iff.1 (inv_mem_ball_of_mem_innerAnnulus hr hz).2.1).le
  -- the values
  have hcg : ∀ᵐ z ∂volume.restrict S, Tendsto (fun n => c n z) atTop (𝓝 (g z)) := by
    rw [ae_restrict_iff' hS.measurableSet]
    filter_upwards [ae_comp_inv ((ae_restrict_iff' measurableSet_ball).1 ha.ae_tendsto)]
      with z hz hzS
    obtain ⟨h0, h2, -⟩ := inv_mem_ball_of_mem_innerAnnulus hr hzS
    simp only [(hjet _ z hzS).1]
    simpa [hfg _ (inv_ne_zero h0)] using hz h2
  obtain ⟨K, hK, haK⟩ := ha.exists_isCompact
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hcB : ∀ n, ∀ᵐ z ∂volume.restrict S, ‖c n z‖ ≤ B := fun n => by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    rw [(hjet n z hz).1]
    exact hB _ (haK n _ (inv_mem_ball_of_mem_innerAnnulus hr hz).2.1)
  -- the derivatives
  have hd1 : ∀ {w : ℕ → ℂ → E}, (∀ n, ContDiff ℝ ∞ (w n)) →
      ∀ n, ContDiff ℝ 1 (fderiv ℝ (w n)) := fun hw n =>
    ((hw n).fderiv_right (m := ∞) (by simp)).of_le (WithTop.coe_le_coe.2 le_top)
  set P' := fun z => inverseFst z⁻¹ (P z⁻¹)
  set H'' := fun z => inverseSnd z⁻¹ (P z⁻¹) (H z⁻¹)
  obtain ⟨hfstc, hsndc⟩ := continuous_inverse (E := E)
  have hi : AEStronglyMeasurable (fun z : ℂ => z⁻¹) (volume.restrict S) :=
    measurable_inv.aestronglyMeasurable
  have hPm : AEStronglyMeasurable P' (volume.restrict S) := by
    have h : AEStronglyMeasurable (fun z => (z⁻¹, P z⁻¹)) (volume.restrict S) :=
      hi.prodMk (aestronglyMeasurable_comp_inv hr ha.memLp_fst.aestronglyMeasurable)
    have h' := hfstc.comp_aestronglyMeasurable (g := fun p : ℂ × (ℂ →L[ℝ] E) =>
      inverseFst p.1 p.2) h
    simpa only [P'] using h'
  have hHm : AEStronglyMeasurable H'' (volume.restrict S) := by
    have h : AEStronglyMeasurable (fun z => (z⁻¹, P z⁻¹, H z⁻¹)) (volume.restrict S) :=
      hi.prodMk ((aestronglyMeasurable_comp_inv hr ha.memLp_fst.aestronglyMeasurable).prodMk
        (aestronglyMeasurable_comp_inv hr ha.memLp_snd.aestronglyMeasurable))
    have h' := hsndc.comp_aestronglyMeasurable
      (g := fun p : ℂ × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => inverseSnd p.1 p.2.1 p.2.2) h
    simpa only [H''] using h'
  have hDm : ∀ n, AEStronglyMeasurable (fderiv ℝ (a n) - P) (volume.restrict (ball (0 : ℂ) (2 * r))) :=
    fun n => ((ha.contDiff n).continuous_fderiv (by simp)).aestronglyMeasurable.sub
      ha.memLp_fst.aestronglyMeasurable
  have hcP : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (c n) z - P' z) 4 (volume.restrict S))
      atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := (2 * r) ^ 2)
      (g := fun n z => (fderiv ℝ (a n) - P) z⁻¹) (h := fun _ _ => (0 : E))
      (fun n => aestronglyMeasurable_comp_inv hr (hDm n)) (fun n => aestronglyMeasurable_const)
      (fun n => ?_) ?_ (by simp [eLpNorm_zero'])
    · filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
      rw [norm_zero, add_zero, (hjet n z hz).2.1]
      exact (norm_inverse_sub_le (M := 2 * r) (by linarith) (hw2 z hz) _ _ 0 0).1
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha.tendsto_fst
        (fun _ => zero_le) fun n =>
          eLpNorm_comp_inv_le hr (by norm_num) (by norm_num) (fderiv ℝ (a n) - P)
  have hcH : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (fderiv ℝ (c n)) z - H'' z) 2
      (volume.restrict S)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 2 * (2 * r) ^ 4)
      (g := fun n z => (fderiv ℝ (fderiv ℝ (a n)) - H) z⁻¹)
      (h := fun n z => (fderiv ℝ (a n) - P) z⁻¹)
      (fun n => aestronglyMeasurable_comp_inv hr ((hd1 ha.contDiff n).continuous_fderiv
        one_ne_zero |>.aestronglyMeasurable.sub ha.memLp_snd.aestronglyMeasurable))
      (fun n => aestronglyMeasurable_comp_inv hr (hDm n)) (fun n => ?_) ?_ ?_
    · filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
      rw [(hjet n z hz).2.2]
      exact (norm_inverse_sub_le (M := 2 * r) (by linarith) (hw2 z hz) _ _ _ _).2
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha.tendsto_snd
        (fun _ => zero_le) fun n =>
          eLpNorm_comp_inv_le hr (by norm_num) (by norm_num) (fderiv ℝ (fderiv ℝ (a n)) - H)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num) hDm ha.tendsto_fst)
        (fun _ => zero_le) fun n =>
          eLpNorm_comp_inv_le hr (by norm_num) (by norm_num) (fderiv ℝ (a n) - P)
  exact ⟨⟨B, hcB⟩, hcg, P', H'', hPm, hHm, hcP, hcH⟩

/-- **The two approximations agree in the annulus**, with two derivatives. -/
theorem tendsto_sub_comp_inv (hr : 1 ≤ r) (ha : IsJetLimit (2 * r) a f P H)
    (hb : IsJetLimit r⁻¹ b g Q H')
    (hfg : ∀ z ≠ 0, f z = g z⁻¹) (hη : ContDiff ℝ ∞ η) (hη0 : η =ᶠ[𝓝 0] 0)
    (hη1 : ∀ z ∈ innerAnnulus r, η z = 1) :
    (∀ᵐ z ∂volume.restrict (innerAnnulus r),
        Tendsto (fun n => η z • a n z⁻¹) atTop (𝓝 (g z))) ∧
    Tendsto (fun n => eLpNorm (fun z => η z • a n z⁻¹ - b n z) 4 (volume.restrict (innerAnnulus r)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ fun z => η z • a n z⁻¹ - b n z) 4
        (volume.restrict (innerAnnulus r))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (fderiv ℝ fun z => η z • a n z⁻¹ - b n z)) 2
        (volume.restrict (innerAnnulus r))) atTop (𝓝 0) := by
  set S := innerAnnulus r
  have hS : IsOpen S := (isOpen_innerAnnulus r)
  have hSb : Bornology.IsBounded S := isBounded_ball.subset sdiff_subset
  have hS2 : S ⊆ ball 0 r⁻¹ := sdiff_subset
  have hle : volume.restrict S ≤ volume.restrict (ball (0 : ℂ) r⁻¹) :=
    Measure.restrict_mono hS2 le_rfl
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) (2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set c : ℕ → ℂ → E := fun n z => η z • a n z⁻¹
  have hc : ∀ n, ContDiff ℝ ∞ (c n) := fun n => contDiff_smul_comp_inv hη hη0 (ha.contDiff n)
  obtain ⟨⟨B, hcB⟩, hcg, P', H'', hPm, hHm, hcP, hcH⟩ := tendsto_comp_inv hr ha hfg hη hη0 hη1
  have hg : ∀ᵐ z ∂volume.restrict S, Tendsto (fun n => b n z) atTop (𝓝 (g z)) :=
    ae_mono hle hb.ae_tendsto
  obtain ⟨K', hK', hbK⟩ := hb.exists_isCompact
  obtain ⟨B', hB'⟩ := hK'.isBounded.exists_norm_le
  have hbB : ∀ n, ∀ᵐ z ∂volume.restrict S, ‖b n z‖ ≤ B' := fun n => by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact hB' _ (hbK n _ (hS2 hz))
  have hgm : AEStronglyMeasurable g (volume.restrict S) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hb.contDiff n).continuous.aestronglyMeasurable) hg
  have hval : ∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ⊤ →
      Tendsto (fun n => eLpNorm (fun z => c n z - g z) q (volume.restrict S)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun z => b n z - g z) q (volume.restrict S)) atTop (𝓝 0) :=
    fun q h0 ht =>
      ⟨tendsto_eLpNorm_of_bounded h0 ht (fun n => (hc n).continuous.aestronglyMeasurable) hcB hcg,
        tendsto_eLpNorm_of_bounded h0 ht
          (fun n => (hb.contDiff n).continuous.aestronglyMeasurable) hbB hg⟩
  have hd1 : ∀ {w : ℕ → ℂ → E}, (∀ n, ContDiff ℝ ∞ (w n)) →
      ∀ n, ContDiff ℝ 1 (fderiv ℝ (w n)) := fun hw n =>
    ((hw n).fderiv_right (m := ∞) (by simp)).of_le (WithTop.coe_le_coe.2 le_top)
  have hcc : ∀ n, Continuous (fderiv ℝ (c n)) := fun n => (hc n).continuous_fderiv (by simp)
  have hbc : ∀ n, Continuous (fderiv ℝ (b n)) := fun n =>
    (hb.contDiff n).continuous_fderiv (by simp)
  have hQm : AEStronglyMeasurable Q (volume.restrict S) :=
    hb.memLp_fst.aestronglyMeasurable.mono_measure hle
  have hH'm : AEStronglyMeasurable H' (volume.restrict S) :=
    hb.memLp_snd.aestronglyMeasurable.mono_measure hle
  have hbQ : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (b n) z - Q z) 4 (volume.restrict S))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb.tendsto_fst
      (fun _ => zero_le) fun n => eLpNorm_mono_measure _ hle
  have hbH : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (fderiv ℝ (b n)) z - H' z) 2
      (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb.tendsto_snd
      (fun _ => zero_le) fun n => eLpNorm_mono_measure _ hle
  have hPQ : P' =ᵐ[volume.restrict S] Q :=
    ae_eq_of_tendsto_fderiv hS hSb (fun n => (hc n).of_le (by simp))
      (fun n => (hb.contDiff n).of_le (by simp)) hgm (hval 1 (by norm_num) (by norm_num)).1
      (hval 1 (by norm_num) (by norm_num)).2 (memLp_one_of_tendsto hS.measurableSet hSb (by norm_num) hcc hPm hcP)
      (memLp_one_of_tendsto hS.measurableSet hSb (by norm_num) hbc hQm hbQ)
      (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num)
        (fun n => (hcc n).aestronglyMeasurable.sub hPm) hcP)
      (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num)
        (fun n => (hbc n).aestronglyMeasurable.sub hQm) hbQ)
  have hcQ : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (c n) z - Q z) 4 (volume.restrict S))
      atTop (𝓝 0) :=
    hcP.congr fun n => eLpNorm_congr_ae (hPQ.mono fun z hz => by simp only [hz, c])
  have hcc2 : ∀ n, Continuous (fderiv ℝ (fderiv ℝ (c n))) := fun n =>
    (hd1 hc n).continuous_fderiv one_ne_zero
  have hbc2 : ∀ n, Continuous (fderiv ℝ (fderiv ℝ (b n))) := fun n =>
    (hd1 hb.contDiff n).continuous_fderiv one_ne_zero
  have hHH : H'' =ᵐ[volume.restrict S] H' :=
    ae_eq_of_tendsto_fderiv hS hSb (hd1 hc) (hd1 hb.contDiff) hQm
      (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num)
        (fun n => (hcc n).aestronglyMeasurable.sub hQm) hcQ)
      (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num)
        (fun n => (hbc n).aestronglyMeasurable.sub hQm) hbQ)
      (memLp_one_of_tendsto hS.measurableSet hSb (by norm_num) hcc2 hHm hcH) (memLp_one_of_tendsto hS.measurableSet hSb (by norm_num) hbc2 hH'm hbH)
      (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num)
        (fun n => (hcc2 n).aestronglyMeasurable.sub hHm) hcH)
      (tendsto_eLpNorm_of_exponent_le (by norm_num) (by norm_num)
        (fun n => (hbc2 n).aestronglyMeasurable.sub hH'm) hbH)
  have hsub : ∀ n z, fderiv ℝ (fun y => c n y - b n y) z = fderiv ℝ (c n) z - fderiv ℝ (b n) z :=
    fun n z => fderiv_fun_sub ((hc n).differentiable (by simp) z)
      ((hb.contDiff n).differentiable (by simp) z)
  refine ⟨hcg, ?_, ?_, ?_⟩
  · refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 1)
      (fun n => (hc n).continuous.aestronglyMeasurable.sub hgm)
      (fun n => (hb.contDiff n).continuous.aestronglyMeasurable.sub hgm)
      (fun n => ae_of_all _ fun z => ?_) (hval 4 (by norm_num) (by norm_num)).1
      (hval 4 (by norm_num) (by norm_num)).2
    rw [one_mul]
    calc ‖c n z - b n z‖ = ‖(c n z - g z) - (b n z - g z)‖ := by abel_nf
      _ ≤ _ := norm_sub_le _ _
  · refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 1)
      (fun n => (hcc n).aestronglyMeasurable.sub hQm)
      (fun n => (hbc n).aestronglyMeasurable.sub hQm)
      (fun n => ae_of_all _ fun z => ?_) hcQ hbQ
    rw [one_mul, hsub n z]
    calc ‖fderiv ℝ (c n) z - fderiv ℝ (b n) z‖
        = ‖(fderiv ℝ (c n) z - Q z) - (fderiv ℝ (b n) z - Q z)‖ := by abel_nf
      _ ≤ _ := norm_sub_le _ _
  · refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 1)
      (fun n => (hcc2 n).aestronglyMeasurable.sub hH'm)
      (fun n => (hbc2 n).aestronglyMeasurable.sub hH'm)
      (fun n => ae_of_all _ fun z => ?_)
      (hcH.congr fun n => eLpNorm_congr_ae (hHH.mono fun z hz => by simp only [hz, c, Pi.sub_apply])) hbH
    rw [one_mul, show (fderiv ℝ fun y => c n y - b n y) =
      fun y => fderiv ℝ (c n) y - fderiv ℝ (b n) y from funext (hsub n),
      fderiv_fun_sub ((hd1 hc n).differentiable one_ne_zero z)
        ((hd1 hb.contDiff n).differentiable one_ne_zero z)]
    calc ‖fderiv ℝ (fderiv ℝ (c n)) z - fderiv ℝ (fderiv ℝ (b n)) z‖
        = ‖(fderiv ℝ (fderiv ℝ (c n)) z - H' z) - (fderiv ℝ (fderiv ℝ (b n)) z - H' z)‖ := by
          abel_nf
      _ ≤ _ := norm_sub_le _ _

/-- A field that vanishes inside the annulus has the norm on the disc that it has on the
annulus. -/
theorem eLpNorm_disc_le {X : Type*} [NormedAddCommGroup X] {r : ℝ} {h : ℂ → X} {p : ℝ≥0∞}
    (h0 : ∀ z ∈ closedBall (0 : ℂ) (2 * r)⁻¹, h z = 0) :
    eLpNorm h p (volume.restrict (ball (0 : ℂ) r⁻¹)) ≤
      eLpNorm h p (volume.restrict (innerAnnulus r)) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_innerAnnulus r).measurableSet]
  refine (eLpNorm_congr_ae (ae_of_all _ fun z => ?_)).le
  by_cases hz : z ∈ ball (0 : ℂ) r⁻¹
  · by_cases hz' : z ∈ closedBall (0 : ℂ) (2 * r)⁻¹
    · rw [indicator_of_mem hz, h0 z hz',
        indicator_of_notMem fun h : z ∈ innerAnnulus r => h.2 hz']
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ innerAnnulus r from ⟨hz, hz'⟩)]
  · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz h.1]

omit [FiniteDimensional ℝ E] in
/-- A limit with two derivatives on a disc is one on every smaller disc. -/
theorem IsJetLimit.mono {R : ℝ} (h : IsJetLimit R a f P H) (hr : r ≤ R) :
    IsJetLimit r a f P H := by
  have hle : volume.restrict (ball (0 : ℂ) r) ≤ volume.restrict (ball (0 : ℂ) R) :=
    Measure.restrict_mono (ball_subset_ball hr) le_rfl
  obtain ⟨K, hK, haK⟩ := h.exists_isCompact
  exact ⟨h.contDiff, ⟨K, hK, fun n z hz => haK n z (ball_subset_ball hr hz)⟩,
    ae_mono hle h.ae_tendsto, h.memLp_fst.mono_measure hle, h.memLp_snd.mono_measure hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_fst (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_snd (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle⟩

/-- **Approximation by maps of the sphere.** -/
theorem exists_isSphereJetLimit (hr : 1 ≤ r) (ha : IsJetLimit (2 * r) a f P H)
    (hb : IsJetLimit r⁻¹ b g Q H') (hfg : ∀ z ≠ 0, f z = g z⁻¹) :
    ∃ v v' : ℕ → ℂ → E, IsSphereJetLimit r v v' f g P Q H H' := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h4 : (4 * r)⁻¹ < (2 * r)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
  have h32 : (2 * r)⁻¹ < (3 / 2 * r)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
  let B₁ : ContDiffBump (0 : ℂ) := ⟨r, 3 / 2 * r, hr0, by linarith⟩
  let B₂ : ContDiffBump (0 : ℂ) := ⟨(4 * r)⁻¹, (2 * r)⁻¹, by positivity, h4⟩
  set η : ℂ → ℝ := fun z => 1 - B₂ z with hηdef
  have hη : ContDiff ℝ ∞ η := contDiff_const.sub B₂.contDiff
  have hη0 : η =ᶠ[𝓝 0] 0 := B₂.eventuallyEq_one.mono fun z hz => by simp [η, hz]
  have hη1 : ∀ z : ℂ, (2 * r)⁻¹ ≤ ‖z‖ → η z = 1 := fun z hz => by
    simp [η, B₂.zero_of_le_dist (by simpa [B₂] using hz)]
  set ψ : ℂ → ℝ := fun z => η z * B₁ z⁻¹ with hψdef
  have hψ : ContDiff ℝ ∞ ψ := contDiff_smul_comp_inv (F := ℝ) hη hη0 B₁.contDiff
  have hψz : ∀ z : ℂ, ‖z‖ ≤ (3 / 2 * r)⁻¹ → ψ z = 0 := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · simp [ψ, hη0.eq_of_nhds]
    · have h1 : 3 / 2 * r ≤ ‖z⁻¹‖ := by
        rw [norm_inv, ← inv_inv (3 / 2 * r)]
        exact inv_anti₀ (norm_pos_iff.2 h0) hz
      have : B₁ z⁻¹ = 0 := B₁.zero_of_le_dist (by simpa [B₁, norm_inv] using h1)
      simp [ψ, this]
  set c : ℕ → ℂ → E := fun n z => η z • a n z⁻¹ with hcdef
  have hc : ∀ n, ContDiff ℝ ∞ (c n) := fun n => contDiff_smul_comp_inv hη hη0 (ha.contDiff n)
  set v : ℕ → ℂ → E := fun n z => B₁ z • a n z + (1 - B₁ z) • b n z⁻¹ with hv
  set d : ℕ → ℂ → E := fun n z => c n z - b n z with hddef
  set v' : ℕ → ℂ → E := fun n z => b n z + ψ z • d n z with hv'
  have hd : ∀ n, ContDiff ℝ ∞ (d n) := fun n => (hc n).sub (hb.contDiff n)
  have h11 : ∀ z ∈ innerAnnulus r, η z = 1 := fun z hz =>
    hη1 z (not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)).le
  obtain ⟨hcg, hd4, hd4', hd2⟩ := tendsto_sub_comp_inv hr ha hb hfg hη hη0 h11
  have hsub : ball (0 : ℂ) r ⊆ ball 0 (2 * r) := ball_subset_ball (by linarith)
  have hle : volume.restrict (ball (0 : ℂ) r) ≤ volume.restrict (ball (0 : ℂ) (2 * r)) :=
    Measure.restrict_mono hsub le_rfl
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r⁻¹)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (innerAnnulus r)) :=
    isFiniteMeasure_restrict.2 (isBounded_ball.subset sdiff_subset).measure_lt_top.ne
  refine ⟨v, v', hr0, fun n z hz => ?_, ⟨fun n => ?_, ?_, ?_, ha.memLp_fst.mono_measure hle,
    ha.memLp_snd.mono_measure hle, ?_, ?_⟩, ?_⟩
  · -- the two halves
    simp only [v, v', d, c, ψ, inv_inv]
    by_cases h : B₁ z = 0
    · simp [h]
    · have : η z⁻¹ = 1 := hη1 _ (by
        rw [norm_inv]
        refine inv_anti₀ (norm_pos_iff.2 hz) (le_of_not_gt fun h2 => h (B₁.zero_of_le_dist ?_))
        simp only [B₁, dist_zero_right]
        linarith)
      simp only [this, one_mul, one_smul]
      module
  · refine (B₁.contDiff.smul (ha.contDiff n)).add (contDiff_smul_comp_inv
      (contDiff_const.sub B₁.contDiff) (B₁.eventuallyEq_one.mono fun z hz => ?_) (hb.contDiff n))
    simp [hz]
  · obtain ⟨K, hK, haK⟩ := ha.exists_isCompact
    refine ⟨K, hK, fun n z hz => ?_⟩
    simpa [v, B₁.one_of_mem_closedBall (ball_subset_closedBall hz : z ∈ closedBall (0 : ℂ) B₁.rIn)]
      using haK n z (hsub hz)
  · filter_upwards [ae_mono hle ha.ae_tendsto, ae_restrict_mem measurableSet_ball] with z hz hzb
    simpa [v, B₁.one_of_mem_closedBall (ball_subset_closedBall hzb : z ∈ closedBall (0 : ℂ) B₁.rIn)]
      using hz
  all_goals try
    have heq : ∀ n, ∀ z ∈ ball (0 : ℂ) r, v n =ᶠ[𝓝 z] a n := fun n z hz =>
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => by
        simp [v, B₁.one_of_mem_closedBall
          (ball_subset_closedBall hy : y ∈ closedBall (0 : ℂ) B₁.rIn)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha.tendsto_fst
      (fun _ => zero_le) fun n => le_trans (eLpNorm_congr_ae ?_).le (eLpNorm_mono_measure _ hle)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simp [(heq n z hz).fderiv_eq]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha.tendsto_snd
      (fun _ => zero_le) fun n => le_trans (eLpNorm_congr_ae ?_).le (eLpNorm_mono_measure _ hle)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simp [(heq n z hz).fderiv.fderiv_eq]
  -- the chart at infinity
  have hψd : ∀ n, ContDiff ℝ ∞ fun y => ψ y • d n y := fun n => hψ.smul (hd n)
  have hv's : ∀ n, ContDiff ℝ ∞ (v' n) := fun n => (hb.contDiff n).add (hψd n)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r⁻¹).exists_bound_of_continuousOn
    (((hψ.continuous.abs.add (hψ.continuous_fderiv (by simp)).norm).add
      ((hψ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).norm).continuousOn)
  have hzero : ∀ n, ∀ z ∈ closedBall (0 : ℂ) (2 * r)⁻¹, fderiv ℝ (fun y => ψ y • d n y) z = 0 ∧
      fderiv ℝ (fderiv ℝ fun y => ψ y • d n y) z = 0 := fun n z hz => by
    have h : (fun y => ψ y • d n y) =ᶠ[𝓝 z] fun _ => (0 : E) := by
      refine eventually_of_mem (isOpen_ball.mem_nhds (?_ : z ∈ ball (0 : ℂ) (3 / 2 * r)⁻¹))
        fun y hy => by simp [hψz y (mem_ball_zero_iff.1 hy).le]
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      exact hz.trans_lt h32
    exact ⟨h.fderiv_eq.trans (by simp), h.fderiv.fderiv_eq.trans (by simp)⟩
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hd2' : ∀ n, ContDiff ℝ 2 (d n) := fun n => (hd n).of_le (WithTop.coe_le_coe.2 le_top)
  have hdc : ∀ n, Continuous (fderiv ℝ (d n)) := fun n => (hd n).continuous_fderiv (by simp)
  have hCz : ∀ z ∈ innerAnnulus r,
      |ψ z| + ‖fderiv ℝ ψ z‖ + ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ C := fun z hz =>
    (le_abs_self _).trans (hC z (ball_subset_closedBall hz.1))
  have h1 : Tendsto (fun n => eLpNorm (fderiv ℝ fun y => ψ y • d n y) 4
      (volume.restrict (ball (0 : ℂ) r⁻¹))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun n => eLpNorm_disc_le fun z hz => (hzero n z hz).1
    refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := C)
      (fun n => (hdc n).aestronglyMeasurable) (fun n => (hd n).continuous.aestronglyMeasurable)
      (fun n => ?_) hd4' hd4
    filter_upwards [ae_restrict_mem (isOpen_innerAnnulus r).measurableSet] with z hz
    refine (norm_fderiv_smul_le hψ2 (hd2' n) z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [hCz z hz, norm_nonneg (fderiv ℝ (fderiv ℝ ψ) z)]
  have h2 : Tendsto (fun n => eLpNorm (fderiv ℝ (fderiv ℝ fun y => ψ y • d n y)) 2
      (volume.restrict (ball (0 : ℂ) r⁻¹))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun n => eLpNorm_disc_le fun z hz => (hzero n z hz).2
    refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 2 * C)
      (g := fun n => fderiv ℝ (fderiv ℝ (d n)))
      (h := fun n z => ‖fderiv ℝ (d n) z‖ + ‖d n z‖)
      (fun n => (((hd n).fderiv_right (m := ∞) (by simp)).continuous_fderiv
        (by simp)).aestronglyMeasurable)
      (fun n => ((hdc n).norm.add (hd n).continuous.norm).aestronglyMeasurable)
      (fun n => ?_) hd2 ?_
    · filter_upwards [ae_restrict_mem (isOpen_innerAnnulus r).measurableSet] with z hz
      refine (norm_fderiv_fderiv_smul_le hψ2 (hd2' n) z).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖fderiv ℝ (d n) z‖ + ‖d n z‖ by positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCz z hz) zero_le_two)
        (by positivity)
    · refine tendsto_eLpNorm_of_exponent_le (p := 4) (by norm_num) (by norm_num)
        (fun n => ((hdc n).norm.add (hd n).continuous.norm).aestronglyMeasurable) ?_
      refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 1)
        (fun n => (hdc n).aestronglyMeasurable) (fun n => (hd n).continuous.aestronglyMeasurable)
        (fun n => ae_of_all _ fun z => ?_) hd4' hd4
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨hv's, ?_, ?_, hb.memLp_fst, hb.memLp_snd, ?_, ?_⟩
  · obtain ⟨K, hK, haK⟩ := ha.exists_isCompact
    obtain ⟨K', hK', hbK⟩ := hb.exists_isCompact
    obtain ⟨A, hA⟩ := hK.isBounded.exists_norm_le
    obtain ⟨A', hA'⟩ := hK'.isBounded.exists_norm_le
    refine ⟨closedBall 0 (|A'| + (|A| + |A'|)), isCompact_closedBall _ _, fun n z hz => ?_⟩
    rw [mem_closedBall_zero_iff]
    have hb' := (hA' _ (hbK n z hz)).trans (le_abs_self A')
    refine (norm_add_le _ _).trans (add_le_add hb' ?_)
    rcases le_or_gt ‖z‖ (3 / 2 * r)⁻¹ with h | h
    · rw [hψz z h, zero_smul, norm_zero]
      positivity
    · have hS : z ∈ innerAnnulus r := ⟨hz, fun h' => by
        rw [mem_closedBall_zero_iff] at h'; linarith⟩
      have hψ1 : |ψ z| ≤ 1 := by
        simp only [ψ, h11 z hS, one_mul]
        rw [abs_of_nonneg B₁.nonneg]
        exact B₁.le_one
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) hψ1).trans ((norm_sub_le _ _).trans
        (add_le_add ?_ hb'))
      simp only [c, h11 z hS, one_smul]
      exact (hA _ (haK n _ (inv_mem_ball_of_mem_innerAnnulus hr hS).2.1)).trans (le_abs_self A)
  · have hcg' := (ae_restrict_iff' (isOpen_innerAnnulus r).measurableSet).1 hcg
    filter_upwards [hb.ae_tendsto, ae_restrict_of_ae hcg',
      ae_restrict_mem measurableSet_ball] with z hz hzc hzb
    by_cases h : ‖z‖ ≤ (3 / 2 * r)⁻¹
    · simpa [v', hψz z h] using hz
    · have hS : z ∈ innerAnnulus r := ⟨hzb, fun h' => h (by
        rw [mem_closedBall_zero_iff] at h'; linarith)⟩
      simpa [v', d] using hz.add (((hzc hS).sub hz).const_smul (ψ z))
  · refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 1)
      (g := fun n => fderiv ℝ (b n) - Q) (h := fun n => fderiv ℝ fun y => ψ y • d n y)
      (fun n => ((hb.contDiff n).continuous_fderiv (by simp)).aestronglyMeasurable.sub
        hb.memLp_fst.aestronglyMeasurable)
      (fun n => ((hψd n).continuous_fderiv (by simp)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun z => ?_)
      hb.tendsto_fst h1
    rw [one_mul, Pi.sub_apply, Pi.sub_apply, show v' n = fun y => b n y + (fun x => ψ x • d n x) y
      from rfl, fderiv_fun_add ((hb.contDiff n).differentiable (by simp) z)
      ((hψd n).differentiable (by simp) z), add_sub_right_comm]
    exact norm_add_le _ _
  · refine tendsto_eLpNorm_of_norm_le (by norm_num) (C := 1)
      (g := fun n => fderiv ℝ (fderiv ℝ (b n)) - H')
      (h := fun n => fderiv ℝ (fderiv ℝ fun y => ψ y • d n y))
      (fun n => (((hb.contDiff n).fderiv_right (m := ∞) (by simp)).continuous_fderiv
        (by simp)).aestronglyMeasurable.sub
        hb.memLp_snd.aestronglyMeasurable)
      (fun n => (((hψd n).fderiv_right (m := ∞) (by simp)).continuous_fderiv
        (by simp)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun z => ?_)
      hb.tendsto_snd h2
    rw [one_mul, Pi.sub_apply, Pi.sub_apply, show fderiv ℝ (v' n) =
        fun y => fderiv ℝ (b n) y + fderiv ℝ (fun x => ψ x • d n x) y from funext fun y =>
      fderiv_fun_add ((hb.contDiff n).differentiable (by simp) y)
        ((hψd n).differentiable (by simp) y),
      fderiv_fun_add (((hb.contDiff n).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
        (((hψd n).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z),
      add_sub_right_comm]
    exact norm_add_le _ _

/-- **The densities of the first chart are those of the sphere.** -/
theorem isEnergyDensities_of_tendsto {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hG : IsMetricOn G univ)
    {u v : ℕ → ℂ → E} (hv : ∀ n, ContDiff ℝ 2 (v n)) (huv : ∀ n, ∀ z ≠ 0, u n z = v n z⁻¹)
    (hfg : ∀ z ≠ 0, f z = g z⁻¹)
    (hP : ∀ᵐ z, Tendsto (fun n => fderiv ℝ (u n) z) atTop (𝓝 (P z)))
    (hQ : ∀ᵐ z, Tendsto (fun n => fderiv ℝ (v n) z) atTop (𝓝 (Q z))) (r : ℝ) :
    IsEnergyDensities G r f g P Q (fun z => jetEnergy G z (f z) (P z))
      fun z => jetCurvature G (f z) (P z) / roundDensity z ^ 2 := by
  refine ⟨ae_of_all _ fun z _ => ⟨rfl, rfl⟩, ?_⟩
  filter_upwards [hP, ae_comp_inv hQ, ae_ne_zero] with z hz hz' hz0 _
  have hw : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have hfst : ∀ x, P z x = Q z⁻¹ (x * -z⁻¹ ^ 2) := fun x => by
    refine tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _).comp hz)
      ((((ContinuousLinearMap.apply ℝ E (x * -z⁻¹ ^ 2)).continuous.tendsto _).comp hz').congr
        fun n => ?_)
    have h := (isJetInverse_of_eq (hv n) (huv n) hw).first x
    rw [inv_inv] at h
    exact h.symm
  have he := jetEnergy_inv (G := G) (hG.symm (g z⁻¹)) hw hfst
  have hc := jetCurvature_inv hG (mem_univ (g z⁻¹)) hfst
  have hr := roundDensity_inv_sq hw
  rw [inv_inv] at he hr
  refine ⟨by rw [hfg z hz0, he], ?_⟩
  rw [hfg z hz0, hc, hr, mul_pow, mul_div_mul_left _ _
    (pow_ne_zero 2 (normSq_pos.2 (by simpa using hz0)).ne')]

end Riemannian.Width

end
