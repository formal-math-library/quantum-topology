/-
A smooth field of a compact manifold with boundary seen as the flow of a field on a vector space.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Ambient flows of fields on compact manifolds with boundary

A smooth field on a compact manifold with any model embedded in a vector space is the restriction
of a bounded Lipschitz field, whose flow carries its integral curves, also those that reach or
run along the boundary.  So these are unique, and limits of integral curves are integral curves.

## Main results

* `Manifold.exists_ambientFlow`: the flow.
* `Manifold.eqOn_uIcc_of_isMIntegralCurveOn`: uniqueness up to the boundary.
* `Manifold.exists_tendsto_isMIntegralCurveOn`: limits of integral curves.
-/

open Set Filter Function Asymptotics
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An injective linear map of a finite-dimensional space has a continuous left inverse. -/
theorem exists_leftInverse_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : E →L[ℝ] V) (hL : Injective L) :
    ∃ P : V →L[ℝ] E, ∀ v, P (L v) = v := by
  obtain ⟨g, hg⟩ :=
    (L : E →ₗ[ℝ] V).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  exact ⟨LinearMap.toContinuousLinearMap g, fun v => DFunLike.congr_fun hg v⟩

/-- Near a point where the differential of a `C¹` map `g` on a convex set is injective, every
`C¹` map is Lipschitz in terms of `g`. -/
theorem exists_nhdsWithin_dist_le {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {s : Set E} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) {g : E → V} {h : E → V'} {x : E} (hx : x ∈ s)
    (hg : ContDiffOn ℝ 1 g s) (hh : ContDiffWithinAt ℝ 1 h s x)
    (hinj : Injective (fderivWithin ℝ g s x)) :
    ∃ t ∈ 𝓝[s] x, ∃ K : ℝ≥0, ∀ a ∈ t, ∀ b ∈ t, dist (h a) (h b) ≤ K * dist (g a) (g b) := by
  set L := fderivWithin ℝ g s x with hL
  obtain ⟨A, hA, hAL⟩ := (L : E →ₗ[ℝ] V).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨Kh, t, ht, hth⟩ := hh.exists_lipschitzOnWith hs
  have hA' : (0 : ℝ) < A := hA
  have hcont : ContinuousWithinAt (fderivWithin ℝ g s) s x :=
    (hg.continuousOn_fderivWithin hu le_rfl) x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem ht
    (hcont.preimage_mem_nhdsWithin
      (Metric.closedBall_mem_nhds L (inv_pos.2 (mul_pos two_pos hA')))))
  refine ⟨Metric.ball x r ∩ s, inter_comm s _ ▸ inter_mem_nhdsWithin s (Metric.ball_mem_nhds x hr),
    Kh * (2 * A), fun a ha b hb => ?_⟩
  have hd : ∀ y ∈ Metric.ball x r ∩ s, ‖fderivWithin ℝ g (Metric.ball x r ∩ s) y - L‖ ≤
      (2 * (A : ℝ))⁻¹ := fun y hy => by
    rw [inter_comm, fderivWithin_inter (Metric.isOpen_ball.mem_nhds hy.1)]
    exact mem_closedBall_iff_norm.1 (hball hy).2
  have h1 : ‖g b - g a - L (b - a)‖ ≤ (2 * (A : ℝ))⁻¹ * ‖b - a‖ :=
    ((convex_ball x r).inter hs).norm_image_sub_le_of_norm_fderivWithin_le'
      ((hg.differentiableOn one_ne_zero).mono inter_subset_right) hd ha hb
  have h2 : ‖b - a‖ ≤ A * ‖L (b - a)‖ := by
    simpa [dist_eq_norm] using hAL.le_mul_dist (b - a) 0
  have h3 : ‖L (b - a)‖ ≤ ‖g b - g a‖ + (2 * (A : ℝ))⁻¹ * ‖b - a‖ := by
    calc ‖L (b - a)‖ = ‖g b - g a - (g b - g a - L (b - a))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g b - g a‖ + ‖g b - g a - L (b - a)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have h4 : ‖b - a‖ ≤ 2 * A * ‖g b - g a‖ := by
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 hA'.le)
    have h6 : (A : ℝ) * (‖g b - g a‖ + (2 * (A : ℝ))⁻¹ * ‖b - a‖) =
        A * ‖g b - g a‖ + 1 / 2 * ‖b - a‖ := by field_simp
    rw [h6] at h5
    linarith
  calc dist (h a) (h b) ≤ Kh * dist a b := hth.dist_le_mul a (hball ha).1 b (hball hb).1
    _ ≤ Kh * (2 * A * dist (g a) (g b)) := by
        refine mul_le_mul_of_nonneg_left ?_ Kh.coe_nonneg
        rw [dist_comm a, dist_comm (g a), dist_eq_norm, dist_eq_norm]
        exact h4
    _ = _ := by push_cast; ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- A smooth function on an embedded compact manifold is the restriction of a bounded Lipschitz
function. -/
theorem exists_lipschitz_extension {n k : ℕ} {e : M → Fin n → ℝ} (he : Topology.IsEmbedding e)
    (hes : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ e)
    (hinj : ∀ x, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) e x)) {F : M → Fin k → ℝ}
    (hF : ContMDiff I 𝓘(ℝ, Fin k → ℝ) ∞ F) :
    ∃ (W : (Fin n → ℝ) → Fin k → ℝ) (K C : ℝ≥0), LipschitzWith K W ∧ (∀ y, ‖W y‖ ≤ C) ∧
      ∀ x, W (e x) = F x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, 0, 0, LipschitzWith.const 0, fun y => by simp, fun x => hM.elim x⟩
  set f : (Fin n → ℝ) → Fin k → ℝ := F ∘ invFun e with hf
  have hfe : ∀ x, f (e x) = F x := fun x => by
    rw [hf, comp_apply, leftInverse_invFun he.injective x]
  have hloc : LocallyLipschitzOn (range e) f := by
    rintro _ ⟨x, rfl⟩
    set φ := extChartAt I x with hφ
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm x
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
    set s : Set E := Metric.ball (φ x) r ∩ range I with hs
    have hst : s ⊆ φ.target := hrt
    have hsu : UniqueDiffOn ℝ s := by
      rw [hs, inter_comm]
      exact I.uniqueDiffOn.inter Metric.isOpen_ball
    have hsc : Convex ℝ s := (convex_ball _ _).inter I.convex_range
    have hxs : φ x ∈ s := ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x
      (φ.map_source (mem_extChartAt_source x))⟩
    have hg : ContDiffOn ℝ 1 (e ∘ φ.symm) s := (contMDiffOn_iff_contDiffOn.1
      ((hes.comp_contMDiffOn hsymm).mono hst)).of_le (by simp)
    have hh : ContDiffWithinAt ℝ 1 (F ∘ φ.symm) s (φ x) := (contMDiffOn_iff_contDiffOn.1
      ((hF.comp_contMDiffOn hsymm).mono hst)).of_le (by simp) _ hxs
    have hD : fderivWithin ℝ (e ∘ φ.symm) s (φ x) =
        (mfderiv I 𝓘(ℝ, Fin n → ℝ) e x : E →L[ℝ] Fin n → ℝ) := by
      rw [hs, inter_comm, fderivWithin_inter (Metric.ball_mem_nhds _ hr),
        (hes.mdifferentiable (by simp) x).mfderiv]
      simp [writtenInExtChartAt, hφ, comp_def, chartAt_self_eq]
    obtain ⟨t, ht, K, hK⟩ := exists_nhdsWithin_dist_le hsc hsu hxs hg hh (hD ▸ hinj x)
    have ht' : t ∈ 𝓝[range I] φ x :=
      nhdsWithin_le_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr))
        self_mem_nhdsWithin) ht
    have hφt : Tendsto φ (𝓝 x) (𝓝[range I] φ x) := tendsto_nhdsWithin_iff.2
      ⟨(continuousAt_extChartAt (I := I) x).tendsto,
        .of_forall fun y => by rw [hφ, extChartAt_coe]; exact mem_range_self _⟩
    have himg : φ.symm '' (t ∩ φ.target) ∈ 𝓝 x := by
      refine mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I := I) x)
        (hφt ht')) fun y hy => ?_
      exact ⟨φ y, ⟨hy.2, φ.map_source hy.1⟩, φ.left_inv hy.1⟩
    refine ⟨K, e '' (φ.symm '' (t ∩ φ.target)), ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
    · rw [← he.map_nhds_eq]
      exact image_mem_map himg
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [hfe, hfe]
      exact hK a ha.1 b hb.1
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_range hes.continuous)
  obtain ⟨g, hg, hgf⟩ := hK.extend_pi
  obtain ⟨C, hC⟩ := (isCompact_range hF.continuous).isBounded.exists_norm_le
  have hC' : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  refine ⟨fun y i => max (-(max C 0)) (min (max C 0) (g y i)), K, (max C 0).toNNReal,
    LipschitzWith.of_dist_le_mul fun a b => ?_, fun y => ?_, fun x => ?_⟩
  · refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    refine le_trans ?_ ((dist_le_pi_dist _ _ i).trans (hg.dist_le_mul a b))
    rw [Real.dist_eq, Real.dist_eq, max_comm (-(max C 0)), max_comm (-(max C 0)),
      min_comm (max C 0), min_comm (max C 0)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max _ _ _ _ |>.trans
      (by simp))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.coe_toNNReal _ hC', Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · funext i
    have hi : |F x i| ≤ max C 0 :=
      ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (F x) i).trans
        (hC _ (mem_range_self x)))).trans (le_max_left _ _)
    show max (-(max C 0)) (min (max C 0) (g (e x) i)) = F x i
    rw [← hgf (mem_range_self x), hfe, min_eq_right (abs_le.1 hi).2,
      max_eq_right (abs_le.1 hi).1]

variable {w : ∀ x : M, TangentSpace I x}

/-- **The ambient flow.**  The integral curves of a smooth field, boundary included, are the
orbit segments in the image of an embedding of the flow of a field on a vector space. -/
theorem exists_ambientFlow (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) :
    ∃ (n : ℕ) (e : M → Fin n → ℝ) (Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ),
      Topology.IsClosedEmbedding e ∧ Continuous (uncurry Φ) ∧ (∀ y, Φ 0 y = y) ∧
      (∀ s t y, Φ (s + t) y = Φ s (Φ t y)) ∧
      (∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveOn c w (uIcc 0 t) →
        ∀ s ∈ uIcc 0 t, e (c s) = Φ s (e (c 0))) ∧
      ∀ (c : ℝ → M) (s : Set ℝ) (y : Fin n → ℝ), (∀ t ∈ s, e (c t) = Φ t y) →
        IsMIntegralCurveOn c w s := by
  obtain ⟨n, e₀, he₀, hce₀, hinj₀⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let ℓ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  set e : M → Fin n → ℝ := ℓ ∘ e₀ with he
  have hes : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ e := ℓ.contDiff.contMDiff.comp he₀
  have hce : Topology.IsClosedEmbedding e := ℓ.toHomeomorph.isClosedEmbedding.comp hce₀
  have hinj : ∀ x, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) e x) := fun x => by
    rw [he, mfderiv_comp x ℓ.differentiableAt.mdifferentiableAt
      (he₀.mdifferentiable (by simp) x), mfderiv_eq_fderiv, ℓ.fderiv]
    exact ℓ.injective.comp (hinj₀ x)
  let F : M → Fin n → ℝ := fun x => mfderiv I 𝓘(ℝ, Fin n → ℝ) e x (w x)
  have hF : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ F :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)).comp
      ((hes.contMDiff_tangentMap (m := ∞) (by simp)).comp hw)
  obtain ⟨W, K, C, hW, hWC, hWe⟩ := exists_lipschitz_extension hce.isEmbedding hes hinj hF
  obtain ⟨Φ, hΦ0, hΦ⟩ := SmoothFlow.exists_flow hW hWC
  have hgroup := SmoothFlow.flow_add hW hΦ0 hΦ
  have hΦlip : ∀ t y y', dist (Φ t y) (Φ t y') ≤ dist y y' * Real.exp (K * |t|) := fun t y y' => by
    have h := LipschitzFlow.dist_le (v := fun _ => W) (fun _ => hW) (hΦ y) (hΦ y') 0 t
    simpa [hΦ0] using h
  have hΦt : ∀ y, LipschitzWith C fun t => Φ t y := fun y =>
    lipschitzWith_of_nnnorm_deriv_le (fun t => (hΦ y t).differentiableAt) fun t => by
      rw [(hΦ y t).deriv]
      exact hWC _
  have hΦc : Continuous (uncurry Φ) := by
    refine continuous_iff_continuousAt.2 fun ⟨t₀, y₀⟩ => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun p : ℝ × (Fin n → ℝ) =>
      dist p.2 y₀ * Real.exp (K * |p.1|) + C * dist p.1 t₀) (fun _ => dist_nonneg) (fun p => ?_)
      (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    exact (dist_triangle _ (Φ p.1 y₀) _).trans
      (add_le_add (hΦlip _ _ _) ((hΦt y₀).dist_le_mul _ _))
  refine ⟨n, e, Φ, hce, hΦc, hΦ0, hgroup, fun c t hc => ?_, fun c s y hcs t ht => ?_⟩
  · have hd : ∀ r ∈ uIcc 0 t, HasDerivWithinAt (e ∘ c) (W (e (c r))) (uIcc 0 t) r := fun r hr => by
      have h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) (e ∘ c) (uIcc 0 t) r
          ((1 : ℝ →L[ℝ] ℝ).smulRight (F (c r))) :=
        ((hes.mdifferentiable (by simp) (c r)).hasMFDerivAt.comp_hasMFDerivWithinAt r
          (hc r hr)).congr_mfderiv (ContinuousLinearMap.ext fun a =>
            map_smul (show E →L[ℝ] Fin n → ℝ from mfderiv I 𝓘(ℝ, Fin n → ℝ) e (c r)) (show ℝ from a)
              (show E from w (c r)))
      rw [hWe]
      have h' : HasFDerivWithinAt (e ∘ c) ((1 : ℝ →L[ℝ] ℝ).smulRight (F (c r))) (uIcc 0 t) r :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
      exact h'.hasDerivWithinAt.congr_deriv (one_smul ℝ _)
    have hcont : ContinuousOn (e ∘ c) (uIcc 0 t) := fun r hr => (hd r hr).continuousWithinAt
    rcases le_total 0 t with h0 | h0
    · rw [uIcc_of_le h0] at hd hcont ⊢
      refine ODE_solution_unique (v := fun _ => W) (fun _ => hW) hcont (fun r hr => ?_)
        (hΦt _).continuous.continuousOn (fun r _ => (hΦ _ r).hasDerivWithinAt) (hΦ0 _).symm
      exact (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)
    · rw [uIcc_of_ge h0] at hd hcont ⊢
      have hneg : ∀ r ∈ Icc 0 (-t), -r ∈ Icc t 0 := fun r hr =>
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have key : EqOn (fun r => e (c (-r))) (fun r => Φ (-r) (e (c 0))) (Icc 0 (-t)) := by
        refine ODE_solution_unique (v := fun _ x => -W x) (K := K) (fun _ => hW.neg)
          (hcont.comp continuous_neg.continuousOn hneg) (fun r hr => ?_)
          ((hΦt _).continuous.comp continuous_neg).continuousOn (fun r _ => ?_)
          (by simp [hΦ0])
        · have h1 := (hd (-r) (hneg r (Ico_subset_Icc_self hr))).scomp r
            (hasDerivAt_neg r).hasDerivWithinAt hneg
          rw [neg_one_smul] at h1
          exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
        · have h1 := (hΦ (e (c 0)) (-r)).scomp r (hasDerivAt_neg r)
          rw [neg_one_smul] at h1
          exact h1.hasDerivWithinAt
      intro r hr
      simpa using key (x := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  · -- the converse
    set x := c t with hx
    set φ := extChartAt I x with hφ
    set D : E →L[ℝ] Fin n → ℝ := mfderiv I 𝓘(ℝ, Fin n → ℝ) e x with hD
    obtain ⟨P, hP⟩ := exists_leftInverse_clm (E := E) (V := Fin n → ℝ) D (hinj x)
    have hct : ContinuousWithinAt c s t := by
      rw [hce.isInducing.continuousWithinAt_iff]
      exact ((hΦt y).continuous.continuousWithinAt).congr (fun r hr => hcs r hr) (hcs t ht)
    refine ⟨hct, ?_⟩
    have hg : HasFDerivWithinAt (e ∘ φ.symm) D (range I) (φ x) := by
      have h := (hes.mdifferentiable (by simp) x).hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        id_comp] at h
      exact h
    have hh : (fun a => P (e (φ.symm a)) - P (e x) - (a - φ x)) =o[𝓝[range I] φ x]
        fun a => a - φ x := by
      have h := (P.hasFDerivAt.comp_hasFDerivWithinAt (φ x) hg).isLittleO
      refine h.congr_left fun a => ?_
      simp [hP, hφ]
    let v : E := w x
    set a : ℝ → E := fun r => φ (c r) with ha
    have hat : Tendsto a (𝓝[s] t) (𝓝[range I] φ x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt (I := I) x).tendsto.comp hct, ?_⟩
      filter_upwards [hct.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) x)] with r hr
      exact extChartAt_target_subset_range x (φ.map_source hr)
    have h1 : (fun r => P (Φ r y) - P (e x) - (a r - φ x)) =o[𝓝[s] t] fun r => a r - φ x := by
      refine (hh.comp_tendsto hat).congr' ?_ EventuallyEq.rfl
      filter_upwards [hct.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) x),
        self_mem_nhdsWithin] with r hr hrs
      simp only [comp_apply, ha]
      rw [φ.left_inv hr, hcs r hrs]
    have h2 : (fun r => P (Φ r y) - P (e x) - (r - t) • v) =o[𝓝[s] t] fun r => r - t := by
      have hd : HasDerivWithinAt (fun r => P (Φ r y)) v s t := by
        refine (P.hasFDerivAt.comp_hasDerivWithinAt t (hΦ y t).hasDerivWithinAt).congr_deriv ?_
        show P (W (Φ t y)) = v
        rw [← hcs t ht, ← hx, hWe]
        exact hP (w x)
      have := (hasDerivWithinAt_iff_isLittleO (f := fun r => P (Φ r y))).1 hd
      simp only [← hcs t ht, ← hx] at this
      exact this
    have h3 : (fun r => a r - φ x) =O[𝓝[s] t] fun r => r - t := by
      refine (h1.right_isBigO_add.congr_right (g₂ := fun r => P (Φ r y) - P (e x))
        fun r => by abel).trans ?_
      have h4 : (fun r => (r - t) • v) =O[𝓝[s] t] fun r => r - t :=
        isBigO_of_le' (c := ‖v‖) _ fun r => by rw [norm_smul, mul_comm]
      exact (h2.isBigO.add h4).congr_left fun r => by abel
    have h5 : (fun r => a r - φ x - (r - t) • v) =o[𝓝[s] t] fun r => r - t :=
      (h2.sub (h1.trans_isBigO h3)).congr_left fun r => by abel
    have h6 : HasDerivWithinAt a v s t := hasDerivWithinAt_iff_isLittleO.2 h5
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, comp_id, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
      id_eq]
    exact h6.hasFDerivWithinAt

/-- Integral curves of a smooth field on a segment are determined by their value at zero, also
at the boundary. -/
theorem eqOn_uIcc_of_isMIntegralCurveOn
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) {c c' : ℝ → M} {t : ℝ}
    (hc : IsMIntegralCurveOn c w (uIcc 0 t)) (hc' : IsMIntegralCurveOn c' w (uIcc 0 t))
    (h0 : c 0 = c' 0) : EqOn c c' (uIcc 0 t) := by
  obtain ⟨n, e, Φ, he, -, -, -, hfw, -⟩ := exists_ambientFlow hw
  intro s hs
  exact he.injective (by rw [hfw c t hc s hs, hfw c' t hc' s hs, h0])

/-- **Limits of integral curves.**  Integral curves on segments with converging starting points
and lengths converge to an integral curve. -/
theorem exists_tendsto_isMIntegralCurveOn
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {c : ι → ℝ → M} {t : ι → ℝ} {p : M} {τ : ℝ}
    (hc : ∀ᶠ i in l, IsMIntegralCurveOn (c i) w (uIcc 0 (t i)))
    (hp : Tendsto (fun i => c i 0) l (𝓝 p)) (ht : Tendsto t l (𝓝 τ)) :
    ∃ c', IsMIntegralCurveOn c' w (uIcc 0 τ) ∧ c' 0 = p ∧
      ∀ (s : ι → ℝ) (σ : ℝ), (∀ᶠ i in l, s i ∈ uIcc 0 (t i)) → Tendsto s l (𝓝 σ) →
        Tendsto (fun i => c i (s i)) l (𝓝 (c' σ)) := by
  obtain ⟨n, e, Φ, he, hΦc, hΦ0, -, hfw, hbw⟩ := exists_ambientFlow hw
  have : Nonempty M := ⟨p⟩
  let c' : ℝ → M := fun σ => invFun e (Φ σ (e p))
  have hlim : ∀ (s : ι → ℝ) (σ : ℝ), (∀ᶠ i in l, s i ∈ uIcc 0 (t i)) → Tendsto s l (𝓝 σ) →
      Tendsto (fun i => e (c i (s i))) l (𝓝 (Φ σ (e p))) := by
    intro s σ hs hσ
    refine ((hΦc.tendsto (σ, e p)).comp
      (hσ.prodMk_nhds ((he.continuous.tendsto p).comp hp))).congr' ?_
    filter_upwards [hc, hs] with i hci hsi
    exact (hfw (c i) (t i) hci (s i) hsi).symm
  have hmem : ∀ σ ∈ uIcc 0 τ, e (c' σ) = Φ σ (e p) := fun σ hσ => by
    refine invFun_eq ?_
    have hs : Tendsto (fun i => max (min 0 (t i)) (min σ (max 0 (t i)))) l (𝓝 σ) := by
      have hc0 : Continuous fun a : ℝ => max (min 0 a) (min σ (max 0 a)) := by fun_prop
      refine (hc0.tendsto' τ σ ?_).comp ht
      rw [min_eq_left (mem_uIcc.1 hσ |>.elim (fun h => h.2.trans (le_max_right _ _))
        fun h => h.2.trans (le_max_left _ _)),
        max_eq_right (mem_uIcc.1 hσ |>.elim (fun h => (min_le_left _ _).trans h.1)
          fun h => (min_le_right _ _).trans h.1)]
    exact he.isClosed_range.mem_of_tendsto (hlim _ σ (.of_forall fun i => ⟨le_max_left _ _,
      max_le min_le_max (min_le_right _ _)⟩) hs) (.of_forall fun i => mem_range_self _)
  refine ⟨c', hbw c' _ (e p) hmem, ?_, fun s σ hs hσ => ?_⟩
  · exact he.injective ((hmem 0 left_mem_uIcc).trans (hΦ0 _))
  · have hσ' : σ ∈ uIcc 0 τ := by
      have h1 : Tendsto (fun i => min 0 (t i)) l (𝓝 (min 0 τ)) := tendsto_const_nhds.min ht
      have h2 : Tendsto (fun i => max 0 (t i)) l (𝓝 (max 0 τ)) := tendsto_const_nhds.max ht
      exact ⟨le_of_tendsto_of_tendsto h1 hσ (hs.mono fun i h => h.1),
        le_of_tendsto_of_tendsto hσ h2 (hs.mono fun i h => h.2)⟩
    rw [he.isInducing.tendsto_nhds_iff]
    exact hmem σ hσ' ▸ hlim s σ hs hσ

end Manifold
