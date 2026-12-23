/-
Pairs near an exact solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives

/-!
# Close pairs

Two pairs near a solution of the Seiberg-Witten equations on the line are close to each other, their
spinors are bounded and do not vanish, and small tame perturbations hardly change between them.  The
bounds do not depend on the time, and they hold for all gauge transformations of the pairs.

## Main definition

* `SeibergWitten.VortexSurface.AreClose`: close pairs.

## Main results

* `SeibergWitten.VortexSurface.AreClose.of_gaugeField`: gauge transformations of close pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_areClose`: pairs near a solution.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The pairs `v` and `v'` are close, and the perturbation `q` does not change much between
them. -/
structure AreClose (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (N δ : ℝ)
    (v v' : MonopoleFloer.Field Y) : Prop where
  fieldDerivative_le (f : MonopoleFloer.Field Y) : IsSmoothField f →
    fieldNorm e 0 (fieldDerivative q ![f] v) ≤ δ * fieldNorm e 0 f
  apply_sub_le : fieldNorm e 0 (q v' - q v) ≤ δ * fieldNorm e 0 (v' - v)
  sub_le : fieldNorm e 0 (v' - v) ≤ δ
  norm_le (y : Y) : ‖v.2 y‖ ≤ N ∧ ‖v'.2 y‖ ≤ N ∧ ‖v'.2 y - v.2 y‖ ≤ δ
  le_inner : 1 / N ≤ ∫ y, ⟪v'.2 y, v.2 y⟫ ∂frameVolume e
  gradient_le : fieldNorm e 0 (MonopoleFloer.gradient he u q v) ≤ N ∧
    fieldNorm e 0 (MonopoleFloer.gradient he u q v') ≤ N

variable {he u} [T2Space Y] [CompactSpace Y]

/-- Gauge transformations of close pairs. -/
theorem AreClose.of_gaugeField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q) {N δ : ℝ}
    {v v' : MonopoleFloer.Field Y} (hv : IsSmoothField v) (hv' : IsSmoothField v') {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y)
    (h : AreClose he u q N δ (gaugeField he u g v) (gaugeField he u g v')) :
    AreClose he u q N δ v v' := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hsq (y : Y) := direction_sq_add_sq_add_sq he u (hu0 y)
  have h1 : gaugeField he u g v' - gaugeField he u g v = turnField he u g (v' - v) := by
    have h1 := gaugeField_add_smul (he := he) (u := u) (g := g) v (v' - v) 1
    rw [one_smul, one_smul, add_sub_cancel] at h1
    rw [h1, add_sub_cancel_left]
  have h2 := apply_gaugeField_of_isTame hq hu0 hn hg hv
  have h3 := apply_gaugeField_of_isTame hq hu0 hn hg hv'
  refine ⟨fun f hf => fieldNorm_fieldDerivative_le_of_gaugeField hq hu hu0 hg hv
    h.fieldDerivative_le hf, ?_, ?_, fun y => ?_, ?_, ?_⟩
  · have h4 := h.apply_sub_le
    have h5 : turnField he u g (q v') - turnField he u g (q v) = turnField he u g (q v' - q v) :=
      sub_eq_of_eq_add' (by rw [← turnField_add, add_sub_cancel])
    rwa [h1, h2, h3, h5, fieldNorm_zero_turnField hu0 hg, fieldNorm_zero_turnField hu0 hg] at h4
  · have h4 := h.sub_le
    rwa [h1, fieldNorm_zero_turnField hu0 hg] at h4
  · have h4 := h.norm_le y
    have h5 (x : MonopoleFloer.Field Y) : ‖(turnField he u g x).2 y‖ = ‖x.2 y‖ :=
      norm_spinorSMul (hsq y) (hg.2 y) _
    have h6 := congrFun (congrArg Prod.snd h1) y
    simp only [Prod.snd_sub, Pi.sub_apply] at h6
    rw [h6, h5] at h4
    exact ⟨(h5 v).ge.trans h4.1, (h5 v').ge.trans h4.2.1, h4.2.2⟩
  · refine h.le_inner.trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact inner_spinorSMul (hsq y) (hg.2 y) _ _
  · have h4 := h.gradient_le
    rwa [gradient_gaugeField_of_equivariant hu0 hn hg hv h2,
      gradient_gaugeField_of_equivariant hu0 hn hg hv' h3, fieldNorm_zero_turnField hu0 hg,
      fieldNorm_zero_turnField hu0 hg] at h4

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (h : D.IsRigidLine w S b η x y z) (Q : TameFamily D.isLocalFrameOn D.field E)
include h

/-- Among the pairs of the exact solution there are convergent ones, and the spinors of the limits
do not vanish. -/
private theorem IsRigidLine.exists_subseq (t : ℕ → ℝ) : ∃ (x₀ : MonopoleFloer.Field D.Slice)
    (φ : ℕ → ℕ), StrictMono φ ∧ IsSmoothField x₀ ∧ x₀.2 ≠ 0 ∧
      ∀ k, Tendsto (fun n => fieldNorm D.frame k (z (t (φ n)) - x₀)) atTop (𝓝 0) := by
  have he := D.isLocalFrameOn
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  have hx := h.isNondegenerate_left.1
  have hy := h.isNondegenerate_right.1
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq fun n => (t n : EReal)
  induction a with
  | bot => exact ⟨x, φ, hφ, hx.smooth, hx.spinor_ne_zero, fun k =>
      ((tendsToField_iff he hzs hx.smooth).1 h.isMovingLine.tendsto_atBot k).comp
        (EReal.tendsto_coe_nhds_bot_iff.1 ha)⟩
  | top => exact ⟨y, φ, hφ, hy.smooth, hy.spinor_ne_zero, fun k =>
      ((tendsToField_iff he hzs hy.smooth).1 h.tendsto_atTop k).comp
        (EReal.tendsto_coe_nhds_top_iff.1 ha)⟩
  | coe s =>
    obtain ⟨c, hc, K, hK⟩ := h.exists_spinor_bounds
    refine ⟨z s, φ, hφ, hzs s, fun h0 => ?_, fun k => ?_⟩
    · obtain ⟨q, hq⟩ := (hK s).1
      rw [h0] at hq
      simp at hq
      linarith
    · have h1 := (continuous_fieldNorm_family he (z := fun t => z t - z s)
        ⟨h.isMovingLine.smooth.1.sub ((hzs s).1.comp contMDiff_snd),
          h.isMovingLine.smooth.2.sub ((hzs s).2.comp contMDiff_snd)⟩ k).tendsto s
      rw [sub_self, fieldNorm_zero_field he] at h1
      exact h1.comp (EReal.tendsto_coe.1 ha)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Properties of convergent sequences of pairs and perturbations hold near the exact solution. -/
private theorem IsRigidLine.exists_forall_near {P : ℕ → E → MonopoleFloer.Field D.Slice → Prop}
    (hP : ∀ (φ : ℕ → ℕ) (ε : ℕ → E) (v : ℕ → MonopoleFloer.Field D.Slice)
      (x₀ : MonopoleFloer.Field D.Slice), StrictMono φ → Tendsto ε atTop (𝓝 0) →
      (∀ n, IsSmoothField (v n)) → IsSmoothField x₀ → x₀.2 ≠ 0 →
      Tendsto (fun n => fieldNorm D.frame 2 (v n - x₀)) atTop (𝓝 0) → ∃ n, P (φ n) (ε n) (v n)) :
    ∃ n : ℕ, ∀ ε t v, IsSmoothField v → ‖ε‖ ≤ 1 / ((n : ℝ) + 1) →
      fieldNorm D.frame 2 (v - z t) ≤ 1 / ((n : ℝ) + 1) → P n ε v := by
  have he := D.isLocalFrameOn
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  by_contra! H
  choose ε t v hv hε hvt hn using H
  obtain ⟨x₀, φ, hφ, hx₀, h0, hlim⟩ := h.exists_subseq t
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp hφ.tendsto_atTop
  have h2 := h1.add (hlim 2)
  rw [add_zero] at h2
  obtain ⟨n, h3⟩ := hP φ (fun n => ε (φ n)) (fun n => v (φ n)) x₀ hφ
    (squeeze_zero_norm (fun n => hε (φ n)) h1) (fun n => hv _) hx₀ h0
    (squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (fieldNorm_sub_le he (hv _) (hzs _) hx₀
      2).trans (add_le_add_left (hvt _) _)) h2)
  exact hn _ h3

/-- **Bounds near the exact solution** for pairs and their gradients. -/
private theorem IsRigidLine.exists_near_bounds : ∃ N > 0, ∀ (ε : E) t v, IsSmoothField v →
    ‖ε‖ ≤ 1 / N → fieldNorm D.frame 2 (v - z t) ≤ 1 / N → (∀ q, ‖v.2 q‖ ≤ N) ∧
      1 / N ≤ ∫ q, ‖v.2 q‖ ^ 2 ∂frameVolume D.frame ∧
      fieldNorm D.frame 0 (MonopoleFloer.gradient D.isLocalFrameOn D.field (Q.map ε) v) ≤ N := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨A, hA, hA'⟩ := exists_norm_le_fieldNorm he
  obtain ⟨B, hB⟩ := Q.exists_fieldNorm_le
  obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_quadraticPart_le (he := he) hn le_rfl
  suffices H : ∀ (φ : ℕ → ℕ) (ε : ℕ → E) (v : ℕ → MonopoleFloer.Field D.Slice)
      (x₀ : MonopoleFloer.Field D.Slice), StrictMono φ → Tendsto ε atTop (𝓝 0) →
      (∀ n, IsSmoothField (v n)) → IsSmoothField x₀ → x₀.2 ≠ 0 →
      Tendsto (fun n => fieldNorm D.frame 2 (v n - x₀)) atTop (𝓝 0) →
      ∃ n, (∀ q, ‖(v n).2 q‖ ≤ (φ n : ℝ) + 1) ∧
        1 / ((φ n : ℝ) + 1) ≤ ∫ q, ‖(v n).2 q‖ ^ 2 ∂frameVolume D.frame ∧ fieldNorm D.frame 0
          (MonopoleFloer.gradient D.isLocalFrameOn D.field (Q.map (ε n)) (v n)) ≤ (φ n : ℝ) + 1 from
    have ⟨n, hN⟩ := h.exists_forall_near (P := fun n ε v => (∀ q, ‖v.2 q‖ ≤ (n : ℝ) + 1) ∧
      1 / ((n : ℝ) + 1) ≤ ∫ q, ‖v.2 q‖ ^ 2 ∂frameVolume D.frame ∧ fieldNorm D.frame 0
        (MonopoleFloer.gradient D.isLocalFrameOn D.field (Q.map ε) v) ≤ (n : ℝ) + 1) H
    ⟨(n : ℝ) + 1, by positivity, hN⟩
  intro φ ε v x₀ hφ hε hv hx₀ h0 hlim
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hx₀.2.continuous.continuousOn
  obtain ⟨G, hG0, hG⟩ := exists_fieldNorm_fieldDerivative_gradient_le (he := he) hu hu0
    (q := fun _ => 0) (isTame_zero_of_frame hu hu0) hx₀ 0
  set V := (frameVolume D.frame).real univ
  set m := ∫ q, ‖x₀.2 q‖ ^ 2 ∂frameVolume D.frame
  have hi {v : MonopoleFloer.Field D.Slice} (hv : IsSmoothField v) :
      Integrable (fun q => ‖v.2 q‖ ^ 2) (frameVolume D.frame) :=
    integrable_frameVolume he (hv.2.continuous.norm.fun_pow 2)
  have hm : 0 < m := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h0
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := q)
      (hx₀.2.continuous.norm.fun_pow 2) (.of_compactSpace _) (fun q => sq_nonneg _) ?_
    simpa using hq
  have h1 := ((hlim.const_mul A).pow 2).const_mul (2 * V)
  rw [mul_zero, zero_pow two_ne_zero, mul_zero] at h1
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ).comp hφ.tendsto_atTop
  set R := fieldNorm D.frame 0 (MonopoleFloer.gradient he D.field (fun _ => 0) x₀) + G + C +
    |B| * (fieldNorm D.frame 0 x₀ + 2)
  obtain ⟨n, h3, h4, h5, h6, h7, h8⟩ := ((hlim.eventually_le_const one_pos).and
    ((h1.eventually_le_const (half_pos hm)).and ((hε.norm.eventually_le_const
      (by simpa using one_pos)).and ((h2.eventually_ge_atTop (A + M)).and
        ((h2.eventually_ge_atTop (4 / m)).and (h2.eventually_ge_atTop R)))))).exists
  set s := fieldNorm D.frame 2 (v n - x₀)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hd := isSmoothField_sub (hv n) hx₀
  have h9 (q : D.Slice) : ‖(v n).2 q - x₀.2 q‖ ≤ A * s := (hA' _ hd q).2
  simp only [Function.comp_apply] at h6 h7 h8
  refine ⟨n, fun q => ?_, ?_, ?_⟩
  · have h10 := norm_le_norm_sub_add ((v n).2 q) (x₀.2 q)
    linarith [h9 q, hM q (mem_univ q), mul_le_of_le_one_right hA h3]
  · have h10 : m ≤ 2 * ∫ q, ‖(v n).2 q‖ ^ 2 ∂frameVolume D.frame + 2 * V * (A * s) ^ 2 := by
      have h11 : Integrable (fun _ => 2 * (A * s) ^ 2) (frameVolume D.frame) := integrable_const _
      have h12 := integral_mono (hi hx₀) (((hi (hv n)).const_mul 2).add h11) fun q => ?_
      · refine h12.trans_eq ((integral_add ((hi (hv n)).const_mul 2) h11).trans ?_)
        rw [integral_const_mul, integral_const, smul_eq_mul]
        ring
      · have h13 := norm_le_norm_sub_add (x₀.2 q) ((v n).2 q)
        rw [norm_sub_rev] at h13
        simp only [Pi.add_apply]
        nlinarith [h9 q, norm_nonneg (x₀.2 q), norm_nonneg ((v n).2 q), mul_nonneg hA hs,
          sq_nonneg (A * s - ‖(v n).2 q‖)]
    have h11 : m / 4 ≤ ∫ q, ‖(v n).2 q‖ ^ 2 ∂frameVolume D.frame := by linarith
    refine le_trans ?_ h11
    rw [div_le_iff₀ (by positivity)]
    have h12 := (div_le_iff₀ hm).1 h7
    linarith
  · have h10 := fieldDerivative_gradient_eq_sub (he := he) (u := D.field) hx₀ hd
    rw [add_sub_cancel] at h10
    have h11 := isSmoothField_gradient he hn (hv n)
    have h12 := isSmoothField_gradient he hn hx₀
    obtain ⟨h13, h14⟩ := hC _ hd
    have h15 : MonopoleFloer.gradient he D.field (Q.map (ε n)) (v n) =
        fieldDerivative (MonopoleFloer.gradient he D.field fun _ => 0) ![v n - x₀] x₀ +
          MonopoleFloer.gradient he D.field (fun _ => 0) x₀ + quadraticPart he D.field (v n - x₀) +
            Q.map (ε n) (v n) := by
      rw [h10, gradient_eq_add he D.field (Q.map (ε n))]
      abel
    have h16 := isSmoothField_fieldDerivative (isSmoothMap_gradient hn isSmoothMap_zero) hx₀ hd
    have h17 := Q.isSmoothField (ε n) (hv n)
    have h18 : fieldNorm D.frame 0 (v n) ≤ fieldNorm D.frame 0 x₀ + 1 := by
      have h19 := fieldNorm_add_le he 0 hd hx₀
      rw [sub_add_cancel] at h19
      have h20 := fieldNorm_mono (e := D.frame) (Nat.zero_le 2) (v n - x₀)
      linarith
    have h19 := (hB (ε n) (v n) (hv n)).trans (mul_le_mul ((mul_le_mul (le_abs_self B) h5
      (norm_nonneg _) (abs_nonneg B)).trans_eq (mul_one _)) (add_le_add_left
        ((sqrt_integral_spinor_le he (hv n)).trans h18) 1) (by positivity) (abs_nonneg B))
    have h27 : IsSmoothField (fieldDerivative (MonopoleFloer.gradient he D.field fun _ => 0)
        ![v n - x₀] x₀ + MonopoleFloer.gradient he D.field (fun _ => 0) x₀) :=
      ⟨h16.1.add h12.1, h16.2.add h12.2⟩
    rw [h15]
    refine (fieldNorm_add_le he 0 ⟨h27.1.add h13.1, h27.2.add h13.2⟩ h17).trans ?_
    have h20 := fieldNorm_add_le he 0 h27 h13
    have h21 := fieldNorm_add_le he 0 h16 h12
    have h22 := hG _ hd
    have h23 := fieldNorm_mono (e := D.frame) one_le_two (v n - x₀)
    have h24 := fieldNorm_mono (e := D.frame) (Nat.zero_le 2) (quadraticPart he D.field (v n - x₀))
    have h25 : G * fieldNorm D.frame (0 + 1) (v n - x₀) ≤ G :=
      mul_le_of_le_one_right hG0 (h23.trans h3)
    have h26 : C * s ^ 2 ≤ C := mul_le_of_le_one_right hC0 (pow_le_one₀ hs h3)
    linarith

/-- Small perturbations change little between pairs near the exact solution. -/
private theorem IsRigidLine.exists_near_derivatives {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, ∀ (ε : E) t v,
    IsSmoothField v → ‖ε‖ ≤ r → fieldNorm D.frame 2 (v - z t) ≤ r →
      (∀ f, IsSmoothField f →
        fieldNorm D.frame 0 (fieldDerivative (Q.map ε) ![f] v) ≤ δ * fieldNorm D.frame 0 f) ∧
      ∀ v', IsSmoothField v' → fieldNorm D.frame 2 (v' - z t) ≤ r →
        fieldNorm D.frame 0 (Q.map ε v' - Q.map ε v) ≤ δ * fieldNorm D.frame 0 (v' - v) := by
  have he := D.isLocalFrameOn
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  obtain ⟨n, hn⟩ := h.exists_forall_near (E := E) (P := fun _ ε v => ∀ f, IsSmoothField f →
      fieldNorm D.frame 0 (fieldDerivative (Q.map ε) ![f] v) ≤ δ * fieldNorm D.frame 0 f)
    fun φ ε v x₀ hφ hε hv hx₀ h0 hlim =>
      (Q.eventually_fieldNorm_fieldDerivative_le hv hx₀ hlim hε hδ).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun ε t v hv hε hvt => ⟨hn ε t v hv hε hvt,
    fun v' hv' hvt' => ?_⟩⟩
  have hd := isSmoothField_sub hv' hv
  have h1 := fieldNorm_sub_sq_le he (Q.isTame ε).smooth hv hd
  rw [add_sub_cancel, pathNormNat_zero_sq] at h1
  refine le_of_sq_le_sq (h1.trans ?_) (mul_nonneg hδ.le (Real.sqrt_nonneg _))
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1)
    (f := fun τ => fieldNorm D.frame 0 (slicewiseDerivative (Q.map ε) ![fun _ => v' - v]
      (fun τ => v + τ • (v' - v)) τ) ^ 2) (C := (δ * fieldNorm D.frame 0 (v' - v)) ^ 2)
        (by simp) fun τ hτ => ?_
  · simpa using (le_abs_self _).trans h2
  · have h3 : slicewiseDerivative (Q.map ε) ![fun _ => v' - v] (fun τ => v + τ • (v' - v)) τ =
        fieldDerivative (Q.map ε) ![v' - v] (v + τ • (v' - v)) := by
      refine congrArg (fieldDerivative (Q.map ε) · _) (funext fun i => ?_)
      fin_cases i
      rfl
    have h4 : v + τ • (v' - v) - z t = (1 - τ) • (v - z t) + τ • (v' - z t) := by
      module
    have h5 := isSmoothField_sub hv (hzs t)
    have h6 := isSmoothField_sub hv' (hzs t)
    rw [Real.norm_of_nonneg (sq_nonneg _), h3]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (hn ε t _ (isSmoothField_add_smul hv hd τ) hε ?_ _
      hd) 2
    rw [h4]
    refine (fieldNorm_add_le he 2 (isSmoothField_smul h5 _) (isSmoothField_smul h6 _)).trans ?_
    rw [fieldNorm_smul he 2 h5, fieldNorm_smul he 2 h6, abs_of_nonneg hτ.1,
      abs_of_nonneg (sub_nonneg.2 hτ.2)]
    nlinarith [hτ.1, hτ.2]

/-- **Pairs near the exact solution are close**, up to a gauge transformation. -/
theorem IsRigidLine.exists_areClose : ∃ N > 0, ∀ δ > 0, ∃ r > 0, ∀ (ε : E) t v v',
    IsSmoothField v → IsSmoothField v' → ‖ε‖ ≤ r → (∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g v - z t) ≤ r ∧
      fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g v' - z t) ≤ r) →
    AreClose D.isLocalFrameOn D.field (Q.map ε) N δ v v' := by
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  obtain ⟨N, hN, h1⟩ := h.exists_near_bounds Q
  obtain ⟨A, hA, hA'⟩ := exists_norm_le_fieldNorm he
  set V := (frameVolume D.frame).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨2 * N, by positivity, fun δ hδ => ?_⟩
  obtain ⟨r, hr, h2⟩ := h.exists_near_derivatives Q hδ
  set s := min δ (1 / (2 * N ^ 2 * (V + 1)))
  have hs : 0 < s := lt_min hδ (by positivity)
  refine ⟨min (min r (1 / N)) (s / (2 * (A + 1))), by positivity, fun ε t v v' hv hv' hε hg => ?_⟩
  obtain ⟨g, hg, h3, h4⟩ := hg
  have hv1 := isSmoothField_gaugeField (he := he) hn hg hv
  have hv2 := isSmoothField_gaugeField (he := he) hn hg hv'
  refine .of_gaugeField D.contMDiff_field D.field_ne_zero (Q.isTame ε) hv hv' hg ?_
  generalize gaugeField D.isLocalFrameOn D.field g v = x at *
  generalize gaugeField D.isLocalFrameOn D.field g v' = x' at *
  simp only [le_min_iff] at hε h3 h4
  obtain ⟨h5, h6, h7⟩ := h1 ε t x hv1 hε.1.2 h3.1.2
  obtain ⟨h5', -, h7'⟩ := h1 ε t x' hv2 hε.1.2 h4.1.2
  obtain ⟨h8, h9⟩ := h2 ε t x hv1 hε.1.1 h3.1.1
  have hd := isSmoothField_sub hv2 hv1
  have h10 : (A + 1) * fieldNorm D.frame 2 (x' - x) ≤ s := by
    have h10 := fieldNorm_sub_le he hv2 (hzs t) hv1 2
    rw [fieldNorm_sub_comm he (hzs t) hv1] at h10
    have h11 := (le_div_iff₀ (by positivity)).1 h3.2
    have h12 := (le_div_iff₀ (by positivity)).1 h4.2
    linarith [mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ A + 1)]
  have h11 : 0 ≤ fieldNorm D.frame 2 (x' - x) := Real.sqrt_nonneg _
  have h12 (q : D.Slice) : ‖x'.2 q - x.2 q‖ ≤ s := (hA' _ hd q).2.trans (by linarith)
  refine ⟨h8, h9 x' hv2 h4.1.1, ?_, fun q => ⟨(h5 q).trans (by linarith), (h5' q).trans
    (by linarith), (h12 q).trans (min_le_left _ _)⟩, ?_, h7.trans (by linarith),
      h7'.trans (by linarith)⟩
  · refine (fieldNorm_mono (Nat.zero_le 2) _).trans
      (le_trans ?_ (min_le_left δ (1 / (2 * N ^ 2 * (V + 1)))))
    linarith [mul_nonneg hA h11]
  · have h13 : Integrable (fun q => ‖x.2 q‖ ^ 2) (frameVolume D.frame) :=
      integrable_frameVolume he (hv1.2.continuous.norm.fun_pow 2)
    have h14 : Integrable (fun q => ⟪x'.2 q, x.2 q⟫) (frameVolume D.frame) :=
      integrable_frameVolume he (hv2.2.continuous.inner hv1.2.continuous)
    have h15 := integral_mono (h13.sub (integrable_const (s * N))) h14 fun q => ?_
    · have h16 : s * N * V ≤ 1 / (2 * N) := by
        have h16 : s * (2 * N ^ 2 * (V + 1)) ≤ 1 :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_pos hs (pow_pos hN 2)]
      have h17 : 1 / N = 1 / (2 * N) + 1 / (2 * N) := by
        field_simp
        norm_num
      refine le_trans ?_ h15
      have h18 := integral_sub h13 (integrable_const (μ := frameVolume D.frame) (s * N))
      rw [integral_const, smul_eq_mul] at h18
      refine le_trans ?_ h18.ge
      linarith
    · have h16 : ⟪x'.2 q, x.2 q⟫ = ‖x.2 q‖ ^ 2 + ⟪x'.2 q - x.2 q, x.2 q⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
        ring
      have h17 := (abs_le.1 (abs_real_inner_le_norm (x'.2 q - x.2 q) (x.2 q))).1
      have h18 := mul_le_mul (h12 q) (h5 q) (norm_nonneg _) hs.le
      simp only [h16, Pi.sub_apply]
      linarith

end FurtherProofs.MonopoleKnot.SliceDatum
