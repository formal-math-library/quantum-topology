/-
Limits of gauge equivalent configurations.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.QuotientTopology
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.SeibergWitten.Four.Gauge.Topology

/-!
# Limits of gauge equivalent configurations

If `c n` and `c' n` are gauge equivalent and converge to `c` and `c'`, a subsequence of the gauge
transformations converges pointwise on a connected manifold to a gauge transformation between `c`
and `c'`: on a coordinate ball the logarithmic derivatives of the transformations converge
uniformly, so the transformations converge on the whole ball as soon as they do at one point.
Hence the moduli space and its irreducible part are Hausdorff.

## Main results

* `Manifold.SpincStructureFour.exists_limit_phase`: limits of circle-valued functions with
  converging logarithmic derivatives.
* `Manifold.SpincStructureFour.Configuration.GaugeEquivalent.of_tendsto`.
* `Manifold.SpincStructureFour.t2Space_moduliSpace`.
* `Manifold.SpincStructureFour.t2Space_irreducibleModuliSpace`.
-/

open Set Filter Metric Topology Bundle Matrix
open scoped Manifold ContDiff Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

/-- Functions to the circle whose logarithmic derivatives converge uniformly on a ball and which
converge at one point of it converge on the ball to a smooth function with the limit logarithmic
derivative. -/
theorem exists_limit_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {r : ℝ}
    {β : ℕ → E → E →L[ℝ] ℝ} {b : E → E →L[ℝ] ℝ} {w : ℕ → E → ℂ}
    (hw : ∀ n, ∀ z ∈ ball p r,
      HasFDerivAt (w n) ((β n z).smulRight (w n z * Complex.I)) z)
    (h1 : ∀ n, ∀ z ∈ ball p r, ‖w n z‖ = 1) (hb : ContDiffOn ℝ ∞ b (ball p r))
    {C : ℝ} (hC : ∀ z ∈ ball p r, ‖b z‖ ≤ C) (hβ : TendstoUniformlyOn β b atTop (ball p r))
    {z₀ : E} (hz₀ : z₀ ∈ ball p r) {a : ℂ} (ha : Tendsto (fun n => w n z₀) atTop (𝓝 a)) :
    ∃ v : E → ℂ, (∀ z ∈ ball p r, Tendsto (fun n => w n z) atTop (𝓝 (v z))) ∧
      ContDiffOn ℝ ∞ v (ball p r) ∧
      ∀ z ∈ ball p r, HasFDerivAt v ((b z).smulRight (v z * Complex.I)) z := by
  have hr : 0 < r := nonempty_ball.1 ⟨z₀, hz₀⟩
  have hcauchy : UniformCauchySeqOn w atTop (ball p r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (ε / 2) (half_pos hε)
    have hδ : 0 < ε / (16 * r) := by positivity
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hβ _ hδ)
    refine ⟨max N₁ N₂, fun m hm n hn z hz => ?_⟩
    let f : E → ℂ := fun y => w m y * conj (w n y)
    have hf : ∀ y ∈ ball p r, HasFDerivAt f
        ((β m y - β n y).smulRight (f y * Complex.I)) y := fun y hy => by
      have h := (hw m y hy).mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y
        (hw n y hy))
      refine h.congr_fderiv ?_
      ext h'
      simp [f]
      ring
    have hbd : ∀ y ∈ ball p r, ‖(β m y - β n y).smulRight (f y * Complex.I)‖ ≤ ε / (8 * r) := by
      intro y hy
      have hm' := hN₂ m (le_of_max_le_right hm) y hy
      have hn' := hN₂ n (le_of_max_le_right hn) y hy
      rw [dist_eq_norm] at hm' hn'
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_mul, Complex.norm_I, mul_one]
      simp only [f, norm_mul, Complex.norm_conj, h1 _ y hy, mul_one]
      calc ‖β m y - β n y‖ = ‖(b y - β n y) - (b y - β m y)‖ := by congr 1; abel
        _ ≤ ‖b y - β n y‖ + ‖b y - β m y‖ := norm_sub_le _ _
        _ ≤ ε / (16 * r) + ε / (16 * r) := add_le_add hn'.le hm'.le
        _ = ε / (8 * r) := by ring
    have hmove := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hf y hy).hasFDerivWithinAt) hbd hz₀ hz
    have hdist : ‖z - z₀‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      exact (dist_triangle_right z z₀ p).trans (by linarith [mem_ball.1 hz, mem_ball.1 hz₀])
    have hcancel : ∀ y ∈ ball p r, w m y - w n y = (f y - 1) * w n y := fun y hy => by
      have h : conj (w n y) * w n y = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1 n y hy]
        simp
      simp only [f]
      linear_combination (-(w m y)) * h
    have h0 : ‖f z₀ - 1‖ < ε / 2 := by
      have h := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
      rwa [dist_eq_norm, hcancel z₀ hz₀, norm_mul, h1 n z₀ hz₀, mul_one] at h
    rw [dist_eq_norm, hcancel z hz, norm_mul, h1 n z hz, mul_one]
    calc ‖f z - 1‖ ≤ ‖f z - f z₀‖ + ‖f z₀ - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / (8 * r) * (2 * r) + ε / 2 :=
          add_lt_add_of_le_of_lt (hmove.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) h0
      _ ≤ ε := by
          rw [show ε / (8 * r) * (2 * r) = ε / 4 by field_simp; ring]
          linarith
  have hex : ∀ z ∈ ball p r, ∃ v, Tendsto (fun n => w n z) atTop (𝓝 v) := fun z hz =>
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
  choose! v hv using hex
  have hunif : TendstoUniformlyOn w v atTop (ball p r) :=
    hcauchy.tendstoUniformlyOn_of_tendsto hv
  have hder : ∀ z ∈ ball p r, HasFDerivAt v ((b z).smulRight (v z * Complex.I)) z := by
    intro z hz
    refine hasFDerivAt_of_tendstoUniformlyOn (f := w)
      (f' := fun n y => (β n y).smulRight (w n y * Complex.I))
      (g' := fun y => (b y).smulRight (v y * Complex.I)) isOpen_ball ?_
      (fun n => hw n) hv hz
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC z₀ hz₀)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hβ (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.1 hunif (ε / (2 * (C + 1))) (by positivity)] with n hn hn' y hy
    have hn1 := hn y hy
    have hn2 := hn' y hy
    rw [dist_eq_norm] at hn1 hn2 ⊢
    have hsplit : (b y).smulRight (v y * Complex.I) - (β n y).smulRight (w n y * Complex.I) =
        (b y).smulRight ((v y - w n y) * Complex.I) +
          (b y - β n y).smulRight (w n y * Complex.I) := by
      ext h
      simp
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      norm_mul, norm_mul, Complex.norm_I, h1 n y hy, mul_one, one_mul, mul_one]
    have : ‖b y‖ * ‖v y - w n y‖ ≤ (C + 1) * (ε / (2 * (C + 1))) :=
      mul_le_mul ((hC y hy).trans (by linarith)) hn2.le (norm_nonneg _) (by positivity)
    rw [show (C + 1) * (ε / (2 * (C + 1))) = ε / 2 by field_simp] at this
    linarith
  refine ⟨v, hv, contDiffOn_infty.2 fun k => ?_, hder⟩
  induction k with
  | zero =>
    exact contDiffOn_zero.2 fun z hz => (hder z hz).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (hder z hz).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    exact ((hb.of_le (by exact_mod_cast le_top)).smulRight (ih.mul contDiffOn_const)).congr
      fun z hz => (hder z hz).fderiv

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- One-forms on the model space as linear maps. -/
abbrev linearForm :
    (EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- A circle-valued function read in a chart has `2 π` times its angular form as logarithmic
derivative. -/
theorem hasFDerivAt_comp_extChartAt_symm {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
    (h1 : ∀ x, ‖u x‖ = 1) {x₀ : M} {z : E4} (hz : z ∈ (extChartAt (𝓡 4) x₀).target) :
    HasFDerivAt (u ∘ (extChartAt (𝓡 4) x₀).symm)
      (((2 * Real.pi) • linearForm (formInChartB (𝓡 4) x₀ (angularForm (𝓡 4) u) z)).smulRight
        (u ((extChartAt (𝓡 4) x₀).symm z) * Complex.I)) z := by
  set y := (extChartAt (𝓡 4) x₀).symm z
  have hd : DifferentiableAt ℝ (u ∘ (extChartAt (𝓡 4) x₀).symm) z :=
    ((contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      ).differentiableOn (by simp) z hz).differentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext h
  have h' := fderivWithin_writtenInExtChartAt (I' := 𝓘(ℝ, ℂ)) (x₀ := x₀) hz
    (by rw [extChartAt_model_space_eq_id]; trivial) (hu.mdifferentiableAt (by simp))
  rw [show writtenInExtChartAt (𝓡 4) 𝓘(ℝ, ℂ) x₀ u = u ∘ (extChartAt (𝓡 4) x₀).symm by
      funext y; simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]; rfl,
    ModelWithCorners.range_eq_univ, fderivWithin_univ] at h'
  rw [h']
  simp only [ContinuousLinearMap.comp_apply]
  refine (tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) (by simp)).trans ?_
  refine (mfderiv_eq_mul_angularForm hu h1 _ _).trans ?_
  rw [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
    Complex.real_smul]
  show _ = ((2 * Real.pi * formInChartB (𝓡 4) x₀ (angularForm (𝓡 4) u) z (fun _ => h) : ℝ) : ℂ) * _
  rw [formInChart_apply, mul_left_comm]
  congr 4
  funext k
  fin_cases k
  rfl

namespace Configuration

variable {c c' : Configuration S}

/-- Connection forms read in a chart converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_formRead {F : ℕ → Configuration S} (h : Tendsto F atTop (𝓝 c))
    {i : S.Index} {x₀ : M} {K : Set E4} (hK : IsCompact K) (hKd : K ⊆ S.chartDomain i x₀) :
    TendstoUniformlyOn (fun n => (F n).formRead i x₀) (c.formRead i x₀) atTop K := by
  have h' := (continuousMultilinearCurryFin0 ℝ E4
    (E4 [⋀^Fin 1]→L[ℝ] ℝ)).isometry.uniformContinuous.comp_tendstoUniformlyOn
    (tendsto_nhds_iff_readings.1 h i x₀ 0 K hK hKd).1
  have he : ∀ f : E4 → E4 [⋀^Fin 1]→L[ℝ] ℝ, (continuousMultilinearCurryFin0 ℝ E4
      (E4 [⋀^Fin 1]→L[ℝ] ℝ) ∘ iteratedFDerivWithin ℝ 0 f (S.chartDomain i x₀)) = f := fun f =>
    funext fun z => by simp [continuousMultilinearCurryFin0_apply]
  exact (h'.congr (Eventually.of_forall fun n z _ => congrFun (he _) z)).congr_right
    fun z _ => congrFun (he _) z

/-- Spinor coordinates converge pointwise. -/
theorem tendsto_plusCoord {F : ℕ → Configuration S} (h : Tendsto F atTop (𝓝 c)) {i : S.Index}
    {x : M} (hx : x ∈ S.baseSet i) :
    Tendsto (fun n => S.plusCoord i (F n).spinor.1 x) atTop
      (𝓝 (S.plusCoord i c.spinor.1 x)) := by
  have hp : extChartAt (𝓡 4) x x ∈ S.chartDomain i x :=
    extChartAt_mem_chartDomain (mem_extChartAt_source x) hx
  have h' := (continuousMultilinearCurryFin0 ℝ E4 (Fin 2 → ℂ)).continuous.tendsto _ |>.comp
    ((tendsto_nhds_iff_readings.1 h i x 0 {extChartAt (𝓡 4) x x} isCompact_singleton
      (singleton_subset_iff.2 hp)).2.tendsto_at rfl)
  simpa [Function.comp_def, continuousMultilinearCurryFin0_apply, spinorRead,
    extChartAt_to_inv] using h'

/-- The connection forms of configurations related by a gauge transformation, read in a chart. -/
theorem linearForm_formRead_gaugeTransform {u : M → ℂ} {hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u}
    {h1 : ∀ x, ‖u x‖ = 1} (h : Agree (c.gaugeTransform u hu h1) c') {i : S.Index} {x₀ : M}
    {z : E4} (hz : z ∈ S.chartDomain i x₀) :
    (2 : ℝ)⁻¹ • linearForm (c'.formRead i x₀ z - c.formRead i x₀ z) =
      (2 * Real.pi) • linearForm (formInChartB (𝓡 4) x₀ (angularForm (𝓡 4) u) z) := by
  rw [← map_smul, ← map_smul]
  congr 1
  ext v
  show (2 : ℝ)⁻¹ * (formInChartB (𝓡 4) x₀ (c'.connection.form i) z v -
      formInChartB (𝓡 4) x₀ (c.connection.form i) z v) =
    (2 * Real.pi) * formInChartB (𝓡 4) x₀ (angularForm (𝓡 4) u) z v
  rw [formInChart_apply, formInChart_apply, formInChart_apply, ← h.2 i _ hz.2]
  have key : ∀ (A B : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) x₀).symm z) [⋀^Fin 1]→L[ℝ] ℝ) (t : ℝ)
      (w : Fin 1 → TangentSpace (𝓡 4) ((extChartAt (𝓡 4) x₀).symm z)),
      (A + t • B) w = A w + t * B w := fun _ _ _ _ => rfl
  rw [gaugeTransform_form_apply]
  erw [key]
  ring_nf

/-- **Limits of gauge equivalent configurations are gauge equivalent** on a connected
manifold. -/
theorem GaugeEquivalent.of_tendsto [PreconnectedSpace M] {a a' : ℕ → Configuration S}
    (h : ∀ n, GaugeEquivalent (a n) (a' n)) (ha : Tendsto a atTop (𝓝 c))
    (ha' : Tendsto a' atTop (𝓝 c')) : GaugeEquivalent c c' := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 1, contMDiff_const, fun _ => norm_one, fun x => isEmptyElim x,
      fun i x => isEmptyElim x⟩
  choose u hu h1 hag using fun n => (h n).exists_gaugeTransform
  obtain ⟨a₀, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (x := fun n => u n x₀) fun n => by simp [h1]
  have hba := ha.comp hφ.tendsto_atTop
  have hba' := ha'.comp hφ.tendsto_atTop
  -- convergence at one point of a small ball gives convergence on the ball
  have hloc : ∀ i, ∀ x ∈ S.baseSet i, ∃ O ∈ 𝓝 x, O ⊆ (extChartAt (𝓡 4) x).source ∧
      ∀ y ∈ O, (∃ l, Tendsto (fun n => u (φ n) y) atTop (𝓝 l)) →
        ∃ v : E4 → ℂ, (∀ y' ∈ O,
            Tendsto (fun n => u (φ n) y') atTop (𝓝 (v (extChartAt (𝓡 4) x y')))) ∧
          ContDiffAt ℝ ∞ v (extChartAt (𝓡 4) x x) ∧
          HasFDerivAt v (((2 : ℝ)⁻¹ • linearForm (c'.formRead i x (extChartAt (𝓡 4) x x) -
              c.formRead i x (extChartAt (𝓡 4) x x))).smulRight
            (v (extChartAt (𝓡 4) x x) * Complex.I)) (extChartAt (𝓡 4) x x) := by
    intro i x hx
    set e := extChartAt (𝓡 4) x
    obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 ((S.isOpen_chartDomain i x).mem_nhds
      (extChartAt_mem_chartDomain (mem_extChartAt_source x) hx))
    refine ⟨e.source ∩ e ⁻¹' ball (e x) r,
      (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source x, mem_ball_self hr⟩, inter_subset_left,
      fun y hy ⟨l, hl⟩ => ?_⟩
    have hsub : ball (e x) r ⊆ S.chartDomain i x := ball_subset_closedBall.trans hrs
    let b : E4 → E4 →L[ℝ] ℝ := fun z =>
      (2 : ℝ)⁻¹ • linearForm (c'.formRead i x z - c.formRead i x z)
    have hb : ContDiffOn ℝ ∞ b (S.chartDomain i x) :=
      ((linearForm.contDiff (n := ∞)).comp_contDiffOn
        ((c'.contDiffOn_formRead i x).sub (c.contDiffOn_formRead i x))).const_smul (2 : ℝ)⁻¹
    obtain ⟨C, hC⟩ := (isCompact_closedBall (e x) r).exists_bound_of_continuousOn
      (hb.continuousOn.mono hrs)
    have hβ := ((((2 : ℝ)⁻¹ • linearForm).uniformContinuous).comp_tendstoUniformlyOn
      ((tendstoUniformlyOn_formRead hba' (isCompact_closedBall _ _) hrs).sub
        (tendstoUniformlyOn_formRead hba (isCompact_closedBall _ _) hrs))).mono
      (ball_subset_closedBall (x := e x) (ε := r))
    obtain ⟨v, hv, hvs, hvd⟩ := exists_limit_phase (b := b)
      (β := fun n z =>
        (2 : ℝ)⁻¹ • linearForm ((a' (φ n)).formRead i x z - (a (φ n)).formRead i x z))
      (w := fun n => u (φ n) ∘ e.symm) (a := l) (z₀ := e y)
      (fun n z hz => by
        rw [linearForm_formRead_gaugeTransform (hag (φ n)) (hsub hz)]
        exact hasFDerivAt_comp_extChartAt_symm (hu _) (h1 _) (hsub hz).1)
      (fun n z _ => h1 _ _) (hb.mono hsub) (fun z hz => hC z (ball_subset_closedBall hz)) hβ hy.2
      (by simpa [Function.comp_apply, e.left_inv hy.1] using hl)
    refine ⟨v, fun y' hy' => ?_, hvs.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr)),
      hvd _ (mem_ball_self hr)⟩
    simpa [Function.comp_apply, e.left_inv hy'.1] using hv _ hy'.2
  have hall : ∀ x, ∃ l, Tendsto (fun n => u (φ n) x) atTop (𝓝 l) := by
    have hclopen : IsClopen {x | ∃ l, Tendsto (fun n => u (φ n) x) atTop (𝓝 l)} := by
      refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
      all_goals obtain ⟨O, hO, -, hOv⟩ := hloc (S.indexAt x) x (S.mem_baseSet_at x)
      · refine mem_of_superset hO fun y hy hy' => hx ?_
        obtain ⟨v, hv, -⟩ := hOv y hy hy'
        exact ⟨_, hv x (mem_of_mem_nhds hO)⟩
      · obtain ⟨v, hv, -⟩ := hOv x (mem_of_mem_nhds hO) hx
        exact mem_of_superset hO fun y hy => ⟨_, hv y hy⟩
    exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨x₀, a₀, hlim⟩)
  choose L hL using hall
  have hL1 : ∀ x, ‖L x‖ = 1 := fun x =>
    tendsto_nhds_unique (hL x).norm (by simp [h1])
  -- the limit is smooth and moves the connection
  have hLloc : ∀ i, ∀ x ∈ S.baseSet i, ∃ v : E4 → ℂ,
      L =ᶠ[𝓝 x] v ∘ extChartAt (𝓡 4) x ∧ ContDiffAt ℝ ∞ v (extChartAt (𝓡 4) x x) ∧
      L ∘ (extChartAt (𝓡 4) x).symm =ᶠ[𝓝 (extChartAt (𝓡 4) x x)] v ∧
      HasFDerivAt v (((2 : ℝ)⁻¹ • linearForm (c'.formRead i x (extChartAt (𝓡 4) x x) -
          c.formRead i x (extChartAt (𝓡 4) x x))).smulRight
        (v (extChartAt (𝓡 4) x x) * Complex.I)) (extChartAt (𝓡 4) x x) := by
    intro i x hx
    obtain ⟨O, hO, hOs, hOv⟩ := hloc i x hx
    obtain ⟨v, hv, hvs, hvd⟩ := hOv x (mem_of_mem_nhds hO) ⟨_, hL x⟩
    have heq : L =ᶠ[𝓝 x] v ∘ extChartAt (𝓡 4) x :=
      eventually_of_mem hO fun y hy => tendsto_nhds_unique (hL y) (hv y hy)
    refine ⟨v, heq, hvs, ?_, hvd⟩
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x),
      (continuousAt_extChartAt_symm x).tendsto.eventually
        (by rw [extChartAt_to_inv]; exact heq)] with z hz hz'
    rw [Function.comp_apply, hz', Function.comp_apply, (extChartAt (𝓡 4) x).right_inv hz]
  have hLs : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ L := fun x => by
    obtain ⟨v, hv, hvs, -⟩ := hLloc (S.indexAt x) x (S.mem_baseSet_at x)
    exact (hvs.comp_contMDiffAt contMDiffAt_extChartAt).congr_of_eventuallyEq hv
  refine (c.gaugeEquivalent_gaugeTransform L hLs hL1).trans (Agree.gaugeEquivalent
    ⟨Subtype.ext (funext fun x => ?_), fun i x hx => ?_⟩)
  · set i := S.indexAt x
    have hlim' := (Complex.continuous_conj.tendsto _ |>.comp (hL x)).smul
      (tendsto_plusCoord hba (S.mem_baseSet_at x))
    have hkey : S.plusCoord i c'.spinor.1 x = conj (L x) • S.plusCoord i c.spinor.1 x :=
      tendsto_nhds_unique (tendsto_plusCoord hba' (S.mem_baseSet_at x)) (hlim'.congr fun n => by
        simp [plusCoord, ← (hag (φ n)).1, gaugeTransform_spinor_apply, mulVec_smul, i])
    have hu' := Matrix.mem_unitaryGroup_iff'.1
      (S.coordPlus_mem_unitaryGroup i i x ⟨S.mem_baseSet_at x, S.mem_baseSet_at x⟩)
    have hinj := congrArg ((S.coordPlus i i x)ᴴ *ᵥ ·) hkey
    simp only [plusCoord, mulVec_smul, mulVec_mulVec, ← star_eq_conjTranspose, hu', one_mulVec,
      i] at hinj
    rw [gaugeTransform_spinor_apply, hinj]
  · obtain ⟨v, -, -, hv, hvd⟩ := hLloc i x hx
    have hp : extChartAt (𝓡 4) x x ∈ (extChartAt (𝓡 4) x).target := mem_extChartAt_target x
    have huniq := ((hasFDerivAt_comp_extChartAt_symm hLs hL1 hp).congr_of_eventuallyEq
      hv.symm).unique hvd
    have hval : v (extChartAt (𝓡 4) x x) = L ((extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x x)) :=
      hv.self_of_nhds.symm
    have hne : v (extChartAt (𝓡 4) x x) * Complex.I ≠ 0 :=
      mul_ne_zero (fun h0 => by
        have h := hL1 ((extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x x))
        rw [← hval, h0, norm_zero] at h
        exact zero_ne_one h) Complex.I_ne_zero
    refine ContinuousAlternatingMap.ext_fin_one fun w => ?_
    have hw := congrArg (fun T : E4 →L[ℝ] ℂ => T w) huniq
    simp only [← hval] at hw
    have hw' := smul_left_injective ℝ hne hw
    change (2 * Real.pi) * formInChartB (𝓡 4) x (angularForm (𝓡 4) L) _ (fun _ => w) =
      (2 : ℝ)⁻¹ * (formInChartB (𝓡 4) x (c'.connection.form i) _ (fun _ => w) -
        formInChartB (𝓡 4) x (c.connection.form i) _ (fun _ => w)) at hw'
    erw [formInChart_self, formInChart_self, formInChart_self] at hw'
    rw [gaugeTransform_form_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [show (![w] : Fin 1 → TangentSpace (𝓡 4) x) = fun _ => w by
      funext k; fin_cases k; rfl]
    linarith

end Configuration

variable (S) (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)

/-- On a closed connected manifold the moduli space is Hausdorff. -/
theorem t2Space_moduliSpace [CompactSpace M] [PreconnectedSpace M] :
    T2Space (S.moduliSpace η) := by
  have := Configuration.secondCountableTopology (S := S)
  have : SecondCountableTopology {c : Configuration S // c.IsMonopole η} :=
    IsInducing.subtypeVal.secondCountableTopology
  exact ParametrisedTransversality.t2Space_of_seqClosed_fibres (S.isOpenQuotientMap_moduliMk η)
    fun y z y₀ z₀ h hy hz => Configuration.quot_mk_eq_iff.2
      (Configuration.GaugeEquivalent.of_tendsto (fun n => Configuration.quot_mk_eq_iff.1 (h n))
        ((continuous_subtype_val.tendsto _).comp hy) ((continuous_subtype_val.tendsto _).comp hz))

/-- On a closed connected manifold the irreducible part of the moduli space is Hausdorff. -/
theorem t2Space_irreducibleModuliSpace [CompactSpace M] [PreconnectedSpace M] :
    T2Space (S.irreducibleModuliSpace η) := by
  have := S.t2Space_moduliSpace η
  infer_instance

end Manifold.SpincStructureFour
