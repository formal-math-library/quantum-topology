/-
The parts of the lines of a plug before and behind the Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Action
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePrimitive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsCollar
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The lines before and behind the Heegaard surface

The lines of a curve of the diagram begin or end at one zero of the field. So the integral of the
one-form over the part of such a line between the zero and the Heegaard surface is a primitive of
the one-form on the surface along the curve.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.isPrimitiveAlong_lower`: the lines that begin at a zero.
* `SeibergWitten.HeegaardPlug.PlugField.isPrimitiveAlong_upper`: the lines that end at a zero.
* `SeibergWitten.HeegaardPlug.PlugField.lineLength_eq`: the two parts of a line from zero to zero.
-/

open Complex Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold MeasureTheory Metric
open FurtherProofs.TautFoliation Set Topology
open scoped ContDiff Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The fundamental theorem of calculus for a function which near the end `0` of the interval is a
smooth function `B` of another parameter. -/
private theorem integral_deriv_of_comp {A B s : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hA : ContDiffOn ℝ 1 A (Ioo 0 1)) (hB : ∀ R ∈ Icc 0 r, ContDiffAt ℝ 1 B R)
    (hs : ∀ R ∈ Ioo 0 r, DifferentiableAt ℝ s R ∧ s R ∈ Ioo 0 1 ∧ A (s R) = B R)
    (hi : InjOn s (Ioo 0 r)) (h0 : Tendsto s (𝓝[>] 0) (𝓝 0)) :
    IntervalIntegrable (deriv A) volume 0 (1 / 2) ∧
      ∫ x in 0..1 / 2, deriv A x = A (1 / 2) - B 0 := by
  have hA' : ContinuousOn (deriv A) (Ioo 0 1) := hA.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hAd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt A (deriv A x) x :=
    ((hA.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  have hsc : ContinuousOn s (Ioo 0 r) := fun R hR => (hs R hR).1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ : ∃ C, ∀ R ∈ Icc 0 r, ‖deriv B R‖ ≤ C := by
    refine isCompact_Icc.exists_bound_of_continuousOn fun R hR => ?_
    have h1 := ((hB R hR).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))
    exact h1.continuousWithinAt
  have h1 : IntegrableOn (deriv A) (s '' Ioo 0 r) := by
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun R hR => (hs R hR).1.hasDerivAt.hasDerivWithinAt) hi _).2 ?_
    refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ C ?_
    · exact (measurable_deriv s).norm.aestronglyMeasurable.smul
        ((hA'.comp hsc fun R hR => (hs R hR).2.1).aestronglyMeasurable measurableSet_Ioo)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun R hR => ?_)
      have h1 : HasDerivAt B (deriv A (s R) * deriv s R) R := by
        refine ((hAd _ (hs R hR).2.1).comp R (hs R hR).1.hasDerivAt).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hR] with R hR using (hs R hR).2.2.symm
      have h2 := hC R (Ioo_subset_Icc_self hR)
      rwa [h1.deriv, norm_mul, mul_comm, ← norm_abs_eq_norm (deriv s R), ← norm_smul] at h2
  have hr2 : r / 2 ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  have h2 : Ioo 0 (s (r / 2)) ⊆ s '' Ioo 0 r := fun x hx => by
    obtain ⟨R, hR, hRx⟩ :=
      (Eventually.and (Ioo_mem_nhdsGT hr) (h0.eventually (gt_mem_nhds hx.1))).exists
    exact (isPreconnected_Ioo.image s hsc).ordConnected.out (mem_image_of_mem _ hR)
      (mem_image_of_mem _ hr2) ⟨hRx.le, hx.2.le⟩
  have hδ := (hs _ hr2).2.1
  have hc {x : ℝ} (hx : x ∈ Ioo 0 1) : uIcc x (1 / 2) ⊆ Ioo 0 1 :=
    ordConnected_Ioo.uIcc_subset hx ⟨by norm_num, by norm_num⟩
  have h3 : IntervalIntegrable (deriv A) volume 0 (1 / 2) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.1.le).2 (h1.mono_set h2)).trans
      (hA'.mono (hc hδ)).intervalIntegrable
  refine ⟨h3, ?_⟩
  have h4 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∫ x in s R..1 / 2, deriv A x = A (1 / 2) - B R := by
    filter_upwards [Ioo_mem_nhdsGT hr] with R hR
    rw [← (hs R hR).2.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hAd x (hc (hs R hR).2.1 hx))
      (hA'.mono (hc (hs R hR).2.1)).intervalIntegrable
  have h5 : Tendsto (fun R => ∫ x in s R..1 / 2, deriv A x) (𝓝[>] 0)
      (𝓝 (∫ x in 0..1 / 2, deriv A x)) := by
    refine (intervalIntegral.continuousOn_primitive_interval_left
      ((intervalIntegrable_iff' (by simp)).1 h3) 0 left_mem_uIcc).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT hr,
      h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with R hR hR'
    rw [uIcc_of_le (by norm_num)]
    exact ⟨(hs R hR).2.1.1.le, hR'.le⟩
  exact tendsto_nhds_unique (h5.congr' h4) (tendsto_const_nhds.sub
    ((hB 0 (left_mem_Icc.2 hr.le)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]

section Saddle

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {e : OpenPartialHomeomorph (S × ℝ) M}
  {f : OpenPartialHomeomorph (ℂ × ℝ) M} {O : Set S} {r : ℝ} {γ : Circle → S}

/-- The direction in which the lines of a curve run into the zero depends smoothly on the point. -/
private theorem exists_direction (h : IsLineSaddle e f O (range γ) r) (hγi : Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ)) (θ₀ : ℝ) : ∃ u : ℝ → ℂ,
      ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ u θ ∧ ‖u θ‖ = 1 ∧ ∀ R ∈ Ioo 0 r,
        f (saddlePoint (u θ) 0 R) ∈ e.target ∧
          (e.symm (f (saddlePoint (u θ) 0 R))).1 = γ (Circle.exp θ) := by
  have hall (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) (hR : R ∈ Ioo 0 r) :=
    h.mem_target (isQuotientMap_exp.continuous_iff.2 hγ.continuous) hγi hu hR
  have hw : 0 < 2 * π := by positivity
  obtain ⟨δ, R₀, hδ, hR₀, hP, -, h1⟩ := h.exists_isCollar (σ := 1) (ρ := 1) (w := 2 * π) hall
    one_ne_zero one_ne_zero hw
  set P : ℂ → S := fun z => (e.symm (f (flatPoint 1 1 (2 * π) R₀ z))).1
  obtain ⟨x₀, hx₀, hPx⟩ := hP.subset (mem_range_self (Circle.exp θ₀))
  have hx₀δ : |x₀.im| < δ := by rwa [show x₀.im = 0 from hx₀, abs_zero]
  have hδo : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt continuous_im.abs continuous_const
  have h2 : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x₀) := ⟨hP.injective_mfderiv _ hx₀δ,
    (LinearMap.injective_iff_surjective (f := (show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x₀).toLinearMap)).1 (hP.injective_mfderiv _ hx₀δ)⟩
  obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (by
      filter_upwards [hδo.mem_nhds hx₀δ] with z hz using
        hP.contMDiffOn.contMDiffAt (hδo.mem_nhds hz)) h2
  set x : ℝ → ℂ := fun θ => Φ.toPartialEquiv.symm (γ (Circle.exp θ))
  have h3 : γ (Circle.exp θ₀) = Φ x₀ := hPx.symm.trans (hΦ hx)
  have h4 : ∀ᶠ θ in 𝓝 θ₀, γ (Circle.exp θ) ∈ Φ.target :=
    hγ.continuous.continuousAt.eventually
      (Φ.open_target.mem_nhds (h3.symm ▸ Φ.toPartialEquiv.map_source hx :
        γ (Circle.exp θ₀) ∈ Φ.target))
  have h5 {θ : ℝ} (hθ : γ (Circle.exp θ) ∈ Φ.target) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ x θ :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hθ)).comp θ hγ.contMDiffAt
  have h6 : x θ₀ = x₀ := (congrArg Φ.toPartialEquiv.symm h3).trans (Φ.toPartialEquiv.left_inv hx)
  refine ⟨fun θ => exp ((x θ).re * I), ?_⟩
  filter_upwards [h4, (h5 h4.self_of_nhds).continuousAt.eventually
    (h6.symm ▸ hδo.mem_nhds hx₀δ)] with θ hθ hθδ
  have h7 : P (x θ) = γ (Circle.exp θ) :=
    (hΦ (Φ.toPartialEquiv.map_target hθ)).trans (Φ.toPartialEquiv.right_inv hθ)
  have h8 : (x θ).im = 0 := (hP.mem_iff _ hθδ).1 (h7 ▸ mem_range_self _)
  have h9 : ‖exp ((x θ).re * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hR₁ : min R₀ (r / 2) ∈ Ioo 0 r := ⟨lt_min hR₀ (half_pos h.pos),
    (min_le_right _ _).trans_lt (half_lt_self h.pos)⟩
  obtain ⟨-, s, hs, hs'⟩ := h1 (x θ) _ hR₁.1 (min_le_left _ _)
    (by rw [h8, abs_zero]; exact mul_pos hδ (pow_pos hR₁.1 2))
  have h10 : flatPoint 1 1 (2 * π) (min R₀ (r / 2)) (x θ) =
      saddlePoint (exp ((x θ).re * I)) 0 (min R₀ (r / 2)) := by
    have h10 : (2 * π * (x θ).re / (2 * π : ℝ) * I : ℂ) = (x θ).re * I := by
      have h11 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    rw [flatPoint_eq, h8, h10]
    simp
  rw [h10] at hs'
  refine ⟨?_, h9, fun R hR => ?_⟩
  · have h11 := ((h5 hθ).mdifferentiableAt (by simp)).differentiableAt
    exact ((ofRealCLM.differentiableAt.comp θ (reCLM.differentiableAt.comp θ h11)).mul_const I).cexp
  · have h11 := h.forall_foot_eq_zero h9 hR₁ (hs' ▸ e.map_source hs) R hR
    rw [← hs', e.left_inv hs] at h11
    exact ⟨h11.1, h11.2.trans h7⟩

end Saddle

variable [IsManifold (𝓡 3) ∞ M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {e : OpenPartialHomeomorph (S × ℝ) M}
  {f : OpenPartialHomeomorph (ℂ × ℝ) M} {O : Set S} {r : ℝ} {γ : Circle → S} {σ t₀ : ℝ}

/-- Near the zero the primitive on the lines is the one on the disc, up to a constant. -/
private theorem exists_eq_add [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
    (h : IsLineSaddle e f O (range γ) r) (hγi : Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ))
    (he : ∀ q ∈ e.source, e q = F.page (q.1, t₀ - σ * q.2)) (hf : F.IsFlatZero σ F.scale f)
    {A : ℝ × ℝ → ℝ} {B : ℂ → ℝ} (hA : ∀ q ∈ univ ×ˢ Ioo (0 : ℝ) 1, IsPrimitiveAt F.form
      (fun q : ℝ × ℝ => F.page (γ (Circle.exp q.1), t₀ + σ * q.2)) A q)
    (hB : ∀ w ∈ ball 0 1, IsPrimitiveAt F.form (fun w : ℂ => f (w, 0)) B w) (θ₀ : ℝ) :
    ∃ κ : ℝ, ∀ᶠ θ in 𝓝 θ₀, ∃ (s : ℝ → ℝ) (u : ℂ), ‖u‖ = 1 ∧ Tendsto s (𝓝[>] 0) (𝓝 0) ∧
      InjOn s (Ioo 0 r) ∧ ∀ R ∈ Ioo 0 r, R < 1 ∧ DifferentiableAt ℝ s R ∧ s R ∈ Ioo 0 1 ∧
        A (θ, s R) = κ + B (R * u) := by
  obtain ⟨u, hu⟩ := exists_direction h hγi hγ θ₀
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff_ball.1 hu
  set s : ℝ × ℝ → ℝ := fun q => -(e.symm (f (saddlePoint (u q.1) 0 q.2))).2
  have hsp (u : ℂ) (R : ℝ) : saddlePoint u 0 R = (R * u, 0) := by rw [saddlePoint, zero_div]
  set W : Set (ℝ × ℝ) := ball θ₀ ε ×ˢ Ioo 0 r
  have hW : IsOpen W := isOpen_ball.prod isOpen_Ioo
  have h1 {q : ℝ × ℝ} (hq : q ∈ W) : saddlePoint (u q.1) 0 q.2 ∈ f.source :=
    h.ball_subset (saddlePoint_mem_ball (hu _ hq.1).2.1 hq.2
      (by rw [abs_zero]; exact mul_pos h.pos (pow_pos hq.2.1 2)))
  have h2 {q : ℝ × ℝ} (hq : q ∈ W) : (q.2 * u q.1 : ℂ) ∈ ball 0 1 := by
    have h3 := h1 hq
    rw [hf.source_eq, hsp] at h3
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)]
    simpa using h3
  have h3 {q : ℝ × ℝ} (hq : q ∈ W) : s q ∈ Ioo 0 1 ∧
      F.page (γ (Circle.exp q.1), t₀ + σ * s q) = f (q.2 * u q.1, 0) := by
    obtain ⟨h3, h4⟩ := (hu _ hq.1).2.2 _ hq.2
    have h5 := (h.mem_source_iff _).1 (e.map_target h3)
    have h6 : (e.symm (f (saddlePoint (u q.1) 0 q.2))).2 < 0 :=
      not_le.1 fun h6 => h5.2.2 h6 (h4 ▸ mem_range_self _)
    refine ⟨⟨neg_pos.2 h6, by linarith [(abs_lt.1 h5.2.1).1]⟩, ?_⟩
    have h7 := he _ (e.map_target h3)
    rw [e.right_inv h3, h4, hsp] at h7
    rw [h7, mul_neg, ← sub_eq_add_neg, hsp]
  have h4 {q : ℝ × ℝ} (hq : q ∈ W) : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.2 * u q.1 : ℂ)) q :=
    (ofRealCLM.differentiableAt.comp q differentiableAt_snd).mul
      ((hu _ hq.1).1.comp q differentiableAt_fst)
  have h5 {q : ℝ × ℝ} (hq : q ∈ W) : DifferentiableAt ℝ s q := by
    have h6 : DifferentiableAt ℝ (fun q : ℝ × ℝ => saddlePoint (u q.1) 0 q.2) q := by
      simp only [hsp]
      exact (h4 hq).prodMk (differentiableAt_const 0)
    have h7 := (mdifferentiableAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))).comp q
      ((h.mdifferentiableAt_symm (h1 hq) ((hu _ hq.1).2.2 _ hq.2).1).comp q h6.mdifferentiableAt)
    exact h7.differentiableAt.neg
  have h7 {q : ℝ × ℝ} (hq : q ∈ W) :
      DifferentiableAt ℝ (fun q : ℝ × ℝ => A (q.1, s q) - B (q.2 * u q.1)) q ∧
        fderiv ℝ (fun q : ℝ × ℝ => A (q.1, s q) - B (q.2 * u q.1)) q = 0 := by
    have h8 := (hA (q.1, s q) ⟨mem_univ _, (h3 hq).1⟩).comp (φ := fun q : ℝ × ℝ => (q.1, s q))
      (differentiableAt_fst.prodMk (h5 hq))
    have h9 := (hB _ (h2 hq)).comp (φ := fun q : ℝ × ℝ => (q.2 * u q.1 : ℂ)) (h4 hq)
    refine ⟨h8.2.1.sub h9.2.1, ?_⟩
    refine (fderiv_sub h8.2.1 h9.2.1).trans (sub_eq_zero.2 (h8.fderiv_eq h9 ?_))
    filter_upwards [hW.mem_nhds hq] with q hq using (h3 hq).2
  have hr : r / 2 ∈ Ioo 0 r := ⟨half_pos h.pos, half_lt_self h.pos⟩
  refine ⟨A (θ₀, s (θ₀, r / 2)) - B ((r / 2 : ℝ) * u θ₀), ?_⟩
  filter_upwards [ball_mem_nhds θ₀ hε] with θ hθ
  refine ⟨fun R => s (θ, R), u θ, (hu θ hθ).2.1, ?_, fun R hR R' hR' hRR => ?_, fun R hR => ?_⟩
  · simpa using (h.tendsto_time_zero fun R hR => ((hu θ hθ).2.2 R hR).1).neg
  · have h8 := (h3 (q := (θ, R)) ⟨hθ, hR⟩).2
    rw [show s (θ, R) = s (θ, R') from hRR, (h3 (q := (θ, R')) ⟨hθ, hR'⟩).2, ← hsp, ← hsp] at h8
    have h9 := congrArg Prod.fst (f.injOn (h1 (q := (θ, R')) ⟨hθ, hR'⟩)
      (h1 (q := (θ, R)) ⟨hθ, hR⟩) h8)
    exact ofReal_injective (mul_right_cancel₀ (norm_ne_zero_iff.1 ((hu θ hθ).2.1 ▸ one_ne_zero))
      h9.symm)
  · have hq : (θ, R) ∈ W := ⟨hθ, hR⟩
    refine ⟨?_, (h5 hq).comp R ((differentiableAt_const θ).prodMk differentiableAt_id), (h3 hq).1,
      ?_⟩
    · have h8 := mem_ball_zero_iff.1 (h2 hq)
      rwa [norm_mul, (hu θ hθ).2.1, mul_one, norm_real, Real.norm_of_nonneg hR.1.le] at h8
    · have h8 := hW.is_const_of_fderiv_eq_zero
        ((convex_ball θ₀ ε).isPreconnected.prod isPreconnected_Ioo)
        (fun q hq => (h7 hq).1.differentiableWithinAt) (fun q hq => (h7 hq).2) hq
        (show (θ₀, r / 2) ∈ W from ⟨mem_ball_self hε, hr⟩)
      exact eq_add_of_sub_eq h8

variable [RiemannSurface S]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a curve is its velocity. -/
private theorem mfderiv_curve (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ))
    (θ : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => γ (Circle.exp θ)) θ (1 : ℝ) =
      velocity γ (Circle.exp θ) := by
  rw [(hγ.mdifferentiable (by simp) θ).mfderiv]
  have h1 := hasDerivAt_velocity (hγ.of_le (by simp)) θ
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  exact h1.deriv

/-- The one-form is integrable over the lines of a curve from the zero to the surface, and the
integral is a primitive of the one-form on the surface. -/
private theorem hasDerivAt_linePart (h : IsLineSaddle e f O (range γ) r) (hγi : Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ))
    (h0 : Disjoint (range γ) (c.symm '' closedBall 0 2)) (hσ : σ = 1 ∨ σ = -1)
    (ht : t₀ + σ / 2 = 3 / 2) (he : ∀ q ∈ e.source, e q = F.page (q.1, t₀ - σ * q.2))
    (hf : F.IsFlatZero σ F.scale f) (θ₀ : ℝ) :
    IntervalIntegrable (F.lineDensity (γ (Circle.exp θ₀))) volume t₀ (3 / 2) ∧
      HasDerivAt (fun θ => F.linePart t₀ (3 / 2) (γ (Circle.exp θ)))
        (F.pageForm (γ (Circle.exp θ₀)) fun _ => velocity γ (Circle.exp θ₀)) θ₀ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex _
  have hts (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : t₀ + σ * s ∈ Ioo (1 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := hs
    obtain rfl | rfl := hσ <;> constructor <;> linarith
  have hγ0 (θ : ℝ) : γ (Circle.exp θ) ≠ c.symm 0 := fun h1 =>
    disjoint_left.1 h0 (mem_range_self _) ⟨0, mem_closedBall_self zero_le_two, h1.symm⟩
  obtain ⟨A, hAs, hA⟩ := F.exists_isPrimitiveAt hγ hγ0 hts
  obtain ⟨B, hBs, hB⟩ := hf.exists_isPrimitiveAt
  obtain ⟨κ, hκ⟩ := exists_eq_add h hγi hγ he hf hA hB θ₀
  have h1 : ∀ᶠ θ in 𝓝 θ₀, IntervalIntegrable (deriv fun s => A (θ, s)) volume 0 (1 / 2) ∧
      ∫ s in 0..1 / 2, deriv (fun s => A (θ, s)) s = A (θ, 1 / 2) - (κ + B 0) := by
    filter_upwards [hκ] with θ hθ
    obtain ⟨s, u, hu, hs0, hsi, hs⟩ := hθ
    have hrr : Ioo 0 (r / 2) ⊆ Ioo 0 r := Ioo_subset_Ioo_right (half_le_self h.pos.le)
    have h1 := integral_deriv_of_comp (A := fun s => A (θ, s)) (B := fun R => κ + B (R * u))
      (half_pos h.pos) ((hAs.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩) (fun R hR => ?_) (fun R hR => (hs R (hrr hR)).2)
      (hsi.mono hrr) hs0
    · simpa using h1
    · have h2 : (R * u : ℂ) ∈ ball 0 1 := by
        rw [mem_ball_zero_iff, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hR.1]
        obtain h3 | h3 := hR.1.eq_or_lt
        · exact h3 ▸ one_pos
        · exact (hs R ⟨h3, hR.2.trans_lt (half_lt_self h.pos)⟩).1
      exact contDiffAt_const.add (((hBs.contDiffAt (isOpen_ball.mem_nhds h2)).of_le (by simp)).comp
        R (ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
  have h2 (θ : ℝ) : EqOn (deriv fun s => A (θ, s))
      (fun s => σ * F.lineDensity (γ (Circle.exp θ)) (t₀ + σ * s)) (Ioo 0 (1 / 2)) := fun s hs => by
    have hs' : s ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by norm_num) hs
    have h2 := ((hasDerivAt_id s).const_mul σ).const_add t₀
    refine (((hA (θ, s) ⟨mem_univ _, hs'⟩).comp (φ := fun s : ℝ => (θ, s))
      ((differentiableAt_const θ).prodMk differentiableAt_id)).deriv_eq h2.differentiableAt
        (PlugField.mem_page_source_of_mem_Ioo (hγ0 θ) (hts s hs'))).trans ?_
    rw [h2.deriv, mul_one]
    rfl
  refine ⟨?_, ?_⟩
  · have h3 := h1.self_of_nhds.1.congr_uIoo (by rw [uIoo_of_le (by norm_num)]; exact h2 θ₀)
    obtain rfl | rfl := hσ
    · obtain rfl : t₀ = 1 := by linarith
      have h4 := h3.comp_sub_right 1
      norm_num at h4
      exact h4
    · obtain rfl : t₀ = 2 := by linarith
      have h4 := h3.comp_sub_left 2
      norm_num at h4
      exact h4.neg.congr fun x _ => neg_neg _
  · have h3 : (fun θ => F.linePart t₀ (3 / 2) (γ (Circle.exp θ))) =ᶠ[𝓝 θ₀]
        fun θ => A (θ, 1 / 2) - (κ + B 0) := by
      filter_upwards [h1] with θ hθ
      rw [← hθ.2, intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (h2 θ),
        intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one_div, ht]
      rfl
    refine HasDerivAt.congr_of_eventuallyEq ?_ h3
    have h4 := (hA (θ₀, 1 / 2) ⟨mem_univ _, by norm_num, by norm_num⟩).comp
      (φ := fun θ : ℝ => (θ, (1 / 2 : ℝ))) (y := θ₀)
      (differentiableAt_id.prodMk (differentiableAt_const _))
    refine (h4.2.1.hasDerivAt.sub_const _).congr_deriv ((h4.2.2 1).trans ?_)
    have h5 : (fun q : ℝ × ℝ => F.page (γ (Circle.exp q.1), t₀ + σ * q.2)) ∘
          (fun θ : ℝ => (θ, (1 / 2 : ℝ))) =
        (fun p => F.page (p, 3 / 2)) ∘ fun θ => γ (Circle.exp θ) :=
      funext fun θ => by simp only [comp_apply, mul_one_div, ht]
    rw [h5]
    refine congrArg (F.form (F.page (γ (Circle.exp θ₀), 3 / 2))) (funext fun _ => ?_)
    rw [← mfderiv_curve hγ]
    exact mfderiv_comp_apply θ₀ ((PlugField.eventually_contMDiffAt_page
      (hγ0 θ₀)).self_of_nhds.mdifferentiableAt (by simp)) (hγ.mdifferentiable (by simp) θ₀) 1

namespace PlugField

variable (F) (hD : IsPlugDiagram a b c T)

include hD

private theorem hasDerivAt_lower (i : Fin g) (θ : ℝ) :
    IntervalIntegrable (F.lineDensity (a i (Circle.exp θ))) volume 1 (3 / 2) ∧
      HasDerivAt (fun θ => F.linePart 1 (3 / 2) (a i (Circle.exp θ)))
        (F.pageForm (a i (Circle.exp θ)) fun _ => velocity (a i) (Circle.exp θ)) θ := by
  obtain ⟨e, O, r, h, he⟩ := F.exists_isLineSaddle_lower hD i
  exact hasDerivAt_linePart h (hD.isCurveFamily_lower.injective i) (hD.contMDiff_lower i)
    (hD.disjoint_lower i) (.inl rfl) (by norm_num) (fun q hq => (he q hq).2)
    (F.isFlatZero_lower i) θ

private theorem hasDerivAt_upper (i : Fin g) (θ : ℝ) :
    IntervalIntegrable (F.lineDensity (b i (Circle.exp θ))) volume 2 (3 / 2) ∧
      HasDerivAt (fun θ => F.linePart 2 (3 / 2) (b i (Circle.exp θ)))
        (F.pageForm (b i (Circle.exp θ)) fun _ => velocity (b i) (Circle.exp θ)) θ := by
  obtain ⟨e, O, r, h, he⟩ := F.exists_isLineSaddle_upper hD i
  exact hasDerivAt_linePart h (hD.isCurveFamily_upper.injective i) (hD.contMDiff_upper i)
    (hD.disjoint_upper i) (.inr rfl) (by norm_num) (fun q hq => (he q hq).2)
    (F.isFlatZero_upper i) θ

/-- **The lines that begin at the zeros**: the integral over them as far as the surface is a
primitive of the one-form on the surface. -/
theorem isPrimitiveAlong_lower : IsPrimitiveAlong a F.pageForm (F.linePart 1 (3 / 2)) :=
  fun i θ => (F.hasDerivAt_lower hD i θ).2

/-- **The lines that end at the zeros**: the integral over them back to the surface is a primitive
of the one-form on the surface. -/
theorem isPrimitiveAlong_upper : IsPrimitiveAlong b F.pageForm (F.linePart 2 (3 / 2)) :=
  fun i θ => (F.hasDerivAt_upper hD i θ).2

/-- The length of a line from zero to zero is the difference of the two primitives. -/
theorem lineLength_eq {i j : Fin g} {p : S} (hi : p ∈ range (a i)) (hj : p ∈ range (b j)) :
    F.lineLength p = F.linePart 1 (3 / 2) p - F.linePart 2 (3 / 2) p := by
  obtain ⟨z, hz⟩ := hi
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨z, hz'⟩ := hj
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective z
  have h1 := (F.hasDerivAt_lower hD i θ).1
  have h2 := (F.hasDerivAt_upper hD j θ').1.symm
  rw [hz] at h1
  rw [hz'] at h2
  have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [linePart, linePart, intervalIntegral.integral_symm (3 / 2) 2, sub_neg_eq_add]
  exact h3.symm

end PlugField

end SeibergWitten.HeegaardPlug
