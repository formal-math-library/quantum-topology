/-
Germs of maps of space along a framed axis, realised with small support.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Germs that keep a framed axis

A map of space keeps the vertical axis with its framing `(1, 0, 0)` when it carries the axis to
itself, upwards, and the framing to a positive multiple of itself up to a vertical vector.  Every
such germ at the origin which fixes it and keeps the orientation is the germ of a diffeomorphism of
space with support in a given neighbourhood which keeps the framed axis everywhere.

The linear part is a composite of diagonal and shear maps, all in one-parameter groups, hence of
finitely many maps near the identity; a map near the identity is cut off in a small ball.

## Main definitions

* `RibbonGraphB.KeepsAxisAt`, `RibbonGraphB.IsAxisRealised`.

## Main results

* `RibbonGraphB.isAxisRealised_of_keepsAxis`.
-/

open Set Filter Function Metric
open scoped ContDiff Manifold Topology NNReal

noncomputable section

namespace RibbonGraphB

/-- The map carries the point at height `t` of the axis into the axis, upwards, and its framing to
a positive multiple of the framing up to a vertical vector. -/
def KeepsAxisAt (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Prop :=
  ∃ τ a b w : ℝ, 0 < a ∧ 0 < b ∧ g (0, 0, t) = (0, 0, τ) ∧
    fderiv ℝ g (0, 0, t) (0, 0, 1) = (0, 0, a) ∧ fderiv ℝ g (0, 0, t) (1, 0, 0) = (b, 0, w)

/-- A diffeomorphism of space with compact support in `O` that keeps the orientation and the framed
axis and fixes the origin. -/
structure IsAxisMove (O : Set (ℝ × ℝ × ℝ))
    (K : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) : Prop where
  /-- The orientation is kept. -/
  det_pos : ∀ x, 0 < LinearMap.det (fderiv ℝ K x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
  /-- The support is compact and in the open set. -/
  support : ∃ Cpt, IsCompact Cpt ∧ Cpt ⊆ O ∧ ∀ x ∉ Cpt, K x = x
  /-- The framed axis is kept. -/
  keepsAxis : ∀ t, KeepsAxisAt K t
  /-- The origin is fixed. -/
  map_zero : K 0 = 0

/-- The germ at the origin is that of axis moves with arbitrarily small support. -/
def IsAxisRealised (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ O : Set (ℝ × ℝ × ℝ), IsOpen O → (0 : ℝ × ℝ × ℝ) ∈ O →
    ∃ K, IsAxisMove O K ∧ K =ᶠ[𝓝 0] g

/-- The differential at a point, in the determinant of three vectors. -/
theorem det3_eq_det (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
    det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) =
      LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  have h := det_spaceBasis fun i => L ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h
  rw [← h]
  have e := (Module.Basis.ofEquivFun spaceCoord).det_comp
    (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun spaceCoord)
  rw [Module.Basis.det_self, mul_one] at e
  exact e

/-- Composites keep the axis. -/
theorem KeepsAxisAt.comp {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {t τ : ℝ} (hg : KeepsAxisAt g t)
    (hτ : g (0, 0, t) = (0, 0, τ)) (hf : KeepsAxisAt f τ)
    (hgd : DifferentiableAt ℝ g (0, 0, t)) (hfd : DifferentiableAt ℝ f (0, 0, τ)) :
    KeepsAxisAt (f ∘ g) t := by
  obtain ⟨τ', a, b, w, ha, hb, -, hgz, hgx⟩ := hg
  obtain ⟨σ, a', b', w', ha', hb', hσ, hfz, hfx⟩ := hf
  refine ⟨σ, a * a', b * b', b * w' + w * a', mul_pos ha ha', mul_pos hb hb', ?_, ?_, ?_⟩
  · simp only [comp_apply, hτ, hσ]
  · rw [fderiv_comp _ (hτ ▸ hfd) hgd, ContinuousLinearMap.comp_apply, hgz, hτ,
      show ((0 : ℝ), (0 : ℝ), a) = a • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul, hfz]
    simp
  · rw [fderiv_comp _ (hτ ▸ hfd) hgd, ContinuousLinearMap.comp_apply, hgx, hτ,
      show (b, (0 : ℝ), w) = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by
        simp, map_add, map_smul, map_smul, hfz, hfx]
    simp

/-- The identity is realised. -/
theorem isAxisRealised_id : IsAxisRealised id := fun O _ _ =>
  ⟨Diffeomorph.refl _ _ _,
    ⟨fun x => by simp [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞) = id from rfl],
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩,
      fun t => ⟨t, 1, 1, 0, one_pos, one_pos, rfl,
        by simp [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞) = id from rfl],
        by simp [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞) = id from rfl]⟩, rfl⟩,
    EventuallyEq.rfl⟩

/-- Realised germs compose. -/
theorem IsAxisRealised.comp {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : IsAxisRealised f)
    (hg : IsAxisRealised g) : IsAxisRealised (f ∘ g) := fun O hO h0 => by
  obtain ⟨Kf, hKf, hef⟩ := hf O hO h0
  obtain ⟨Kg, hKg, heg⟩ := hg O hO h0
  have hfd : Differentiable ℝ Kf := Kf.contMDiff.contDiff.differentiable (by simp)
  have hgd : Differentiable ℝ Kg := Kg.contMDiff.contDiff.differentiable (by simp)
  refine ⟨Kg.trans Kf, ⟨fun x => ?_, ?_, fun t => ?_, ?_⟩, ?_⟩
  · rw [Diffeomorph.coe_trans, fderiv_comp x (hfd _) (hgd x), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    exact mul_pos (hKf.det_pos _) (hKg.det_pos x)
  · obtain ⟨Cf, hCf, hCfO, hCfid⟩ := hKf.support
    obtain ⟨Cg, hCg, hCgO, hCgid⟩ := hKg.support
    refine ⟨Cf ∪ Cg, hCf.union hCg, union_subset hCfO hCgO, fun x hx => ?_⟩
    rw [Diffeomorph.coe_trans, comp_apply, hCgid x fun h => hx (Or.inr h),
      hCfid x fun h => hx (Or.inl h)]
  · obtain ⟨τ, a, b, w, ha, hb, hτ, hz, hx⟩ := hKg.keepsAxis t
    rw [Diffeomorph.coe_trans]
    exact KeepsAxisAt.comp ⟨τ, a, b, w, ha, hb, hτ, hz, hx⟩ hτ (hKf.keepsAxis τ) (hgd _) (hfd _)
  · rw [Diffeomorph.coe_trans, comp_apply, hKg.map_zero, hKf.map_zero]
  · rw [Diffeomorph.coe_trans]
    have hc := Kg.continuous.tendsto (0 : ℝ × ℝ × ℝ)
    rw [hKg.map_zero] at hc
    filter_upwards [hc.eventually hef, heg] with x hx hx'
    simp only [comp_apply, hx, ← hx']

/-- A linear isomorphism near enough the identity has a positive determinant. -/
theorem det_pos_of_norm_lt_one {u : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hu : ‖u‖ < 1) :
    0 < LinearMap.det ((ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + u :
      (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  set P : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fun s => ContinuousLinearMap.id ℝ _ + s • u
  have hc : Continuous fun s => LinearMap.det (P s : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1,
      LinearMap.det (P s : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ≠ 0 := fun s hs h => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    have h1 : ‖v‖ ≤ ‖u‖ * ‖v‖ := by
      calc ‖v‖ = ‖-(s • u v)‖ := congrArg _ (eq_neg_of_add_eq_zero_left hv)
        _ = |s| * ‖u v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (‖u‖ * ‖v‖) := mul_le_mul (by rw [abs_of_nonneg hs.1]; exact hs.2)
              (u.le_opNorm v) (norm_nonneg _) zero_le_one
        _ = ‖u‖ * ‖v‖ := one_mul _
    nlinarith [norm_pos_iff.2 hv0]
  by_contra hle
  have hP1 : P 1 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + u := by simp [P]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp only [hP1]; exact not_lt.1 hle, by simp [P]⟩)
  exact hne s hs hs0

/-- The bound below which a germ is cut off. -/
theorem exists_small_bound : ∃ η > (0 : ℝ), ∀ (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ)),
    IsOpen U → (0 : ℝ × ℝ × ℝ) ∈ U → ContDiffOn ℝ ∞ g U → g 0 = 0 →
    ‖fderiv ℝ g 0 - ContinuousLinearMap.id ℝ _‖ ≤ η →
    (∀ t : ℝ, ((0 : ℝ), (0 : ℝ), t) ∈ U → KeepsAxisAt g t) → IsAxisRealised g := by
  obtain ⟨φ, hφ, hφr, hφ1, C, hC, hCb, hφ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : ℝ × ℝ × ℝ))) isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self (one_pos : (0 : ℝ) < 1)))
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖fderiv ℝ φ x‖ ≤ M :=
    (((hφ.continuous_fderiv (by simp))).bounded_above_of_compact_support
      (HasCompactSupport.fderiv ℝ (HasCompactSupport.intro hC hφ0)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1 / (4 * (1 + M)), by positivity, fun g U hU h0U hg hg0 hη hax O hO h0O => ?_⟩
  set η := 1 / (4 * (1 + M)) with hηdef
  have hgd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > (0 : ℝ), ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) ε, x ∈ U ∧ x ∈ O ∧
      ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ _‖ ≤ 2 * η := by
    have hc : ContinuousAt (fun x => ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖) 0 :=
      (((hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds h0U)).sub continuousAt_const).norm
    have hlt : ‖fderiv ℝ g 0 - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ < 2 * η :=
      hη.trans_lt (by have : 0 < η := by positivity
                      linarith)
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (inter_mem (hU.mem_nhds h0U) (hO.mem_nhds h0O))
        (hc.eventually (eventually_le_nhds hlt)))
    exact ⟨ε, hε, fun x hx => ⟨(h hx).1.1, (h hx).1.2, (h hx).2⟩⟩
  have hdisp : ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) ε, ‖g x - x‖ ≤ 2 * η * ε := fun x hx => by
    have h := (convex_closedBall (0 : ℝ × ℝ × ℝ) ε).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => g y - y) (fun y hy => (hgd y (hεU y hy).1).sub differentiableAt_fun_id)
      (fun y hy => by
        rw [fderiv_fun_sub (hgd y (hεU y hy).1) differentiableAt_fun_id, fderiv_fun_id]
        exact (hεU y hy).2.2) (mem_closedBall_self hε.le) hx
    simp only [hg0, sub_self, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (by positivity))
  -- the cut displacement
  set S := (fun x => ε • x) '' C with hS
  have hSc : IsCompact S := hC.image (continuous_const_smul ε)
  have hSb : S ⊆ ball (0 : ℝ × ℝ × ℝ) ε := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (hCb hx)) hε).trans_eq (mul_one ε)
  classical
  set u : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun x => if x ∈ ball (0 : ℝ × ℝ × ℝ) ε then φ (ε⁻¹ • x) • (g x - x) else 0
  have hu0 : ∀ x ∉ S, u x = 0 := fun x hx => by
    simp only [u]
    split_ifs
    · rw [hφ0 _ fun h => hx ⟨_, h, smul_inv_smul₀ hε.ne' x⟩, zero_smul]
    · rfl
  have hulocal : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) ε,
      u =ᶠ[𝓝 x] fun y => φ (ε⁻¹ • y) • (g y - y) := fun x hx =>
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by simp only [u, if_pos hy]
  have hψd : ∀ x, HasFDerivAt (fun y => φ (ε⁻¹ • y))
      ((fderiv ℝ φ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ _)) x := fun x =>
    (hφ.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul ε⁻¹)
  have hus : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ ball (0 : ℝ × ℝ × ℝ) ε
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hulocal x hx)
      exact (hφ.comp (contDiff_id.const_smul ε⁻¹)).contDiffAt.smul
        ((hg.contDiffAt (hU.mem_nhds (hεU x (ball_subset_closedBall hx)).1)).sub contDiffAt_id)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hSc.isClosed.isOpen_compl.mem_nhds fun h => hx (hSb h)) hu0)
  have hud : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) ε, fderiv ℝ u x =
      φ (ε⁻¹ • x) • (fderiv ℝ g x - ContinuousLinearMap.id ℝ _) +
        ((fderiv ℝ φ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ _)).smulRight (g x - x) :=
    fun x hx => by
      rw [(hulocal x hx).fderiv_eq]
      exact ((hψd x).smul
        ((hgd x (hεU x (ball_subset_closedBall hx)).1).hasFDerivAt.sub (hasFDerivAt_id x))).fderiv
  have hud0 : ∀ x ∉ ball (0 : ℝ × ℝ × ℝ) ε, fderiv ℝ u x = 0 := fun x hx => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ × ℝ × ℝ))
      (eventually_of_mem (hSc.isClosed.isOpen_compl.mem_nhds fun h => hx (hSb h)) hu0)]
    simp
  have hub : ∀ x, ‖fderiv ℝ u x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ ball (0 : ℝ × ℝ × ℝ) ε
    · rw [hud x hx]
      obtain ⟨-, -, h3⟩ := hεU x (ball_subset_closedBall hx)
      have h4 := hdisp x (ball_subset_closedBall hx)
      have hφa : |φ (ε⁻¹ • x)| ≤ 1 := by
        rw [abs_of_nonneg (hφr _).1]; exact (hφr _).2
      have hη0 : 0 < η := by positivity
      have h5 : ‖(fderiv ℝ φ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))‖ ≤
          M * ε⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM _) ?_
          (norm_nonneg _) hM0)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
        exact mul_le_of_le_one_right (inv_pos.2 hε).le ContinuousLinearMap.norm_id_le
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      have e1 : |φ (ε⁻¹ • x)| * ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤
          1 * (2 * η) := mul_le_mul hφa h3 (norm_nonneg _) zero_le_one
      have e2 : ‖(fderiv ℝ φ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))‖ *
          ‖g x - x‖ ≤ M * ε⁻¹ * (2 * η * ε) :=
        mul_le_mul h5 h4 (norm_nonneg _) (by positivity)
      refine (add_le_add e1 e2).trans (le_of_eq ?_)
      rw [hηdef]
      field_simp
      ring
    · rw [hud0 x hx, norm_zero]; norm_num
  have hub' : ∀ x, ‖fderiv ℝ u x‖₊ ≤ (1 / 2 : ℝ≥0) := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]; simpa using hub x
  obtain ⟨J, hJ, hJl, hJr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hus
    (c := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num) hub'
  let K : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun x => x + u x
      invFun := J
      left_inv := hJl
      right_inv := hJr
      contMDiff_toFun := (contDiff_id.add hus).contMDiff
      contMDiff_invFun := hJ.contMDiff }
  have hK : ⇑K = fun x => x + u x := rfl
  have hKd : ∀ x, fderiv ℝ K x = ContinuousLinearMap.id ℝ _ + fderiv ℝ u x := fun x => by
    rw [hK, fderiv_fun_add differentiableAt_fun_id (hus.differentiable (by simp) x), fderiv_fun_id]
  have h00 : (0 : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) ε := mem_ball_self hε
  refine ⟨K, ⟨fun x => ?_, ⟨S, hSc, fun x hx => (hεU x (ball_subset_closedBall (hSb hx))).2.1,
    fun x hx => by rw [hK]; simp only [hu0 x hx, add_zero]⟩, fun t => ?_, ?_⟩, ?_⟩
  · rw [hKd]
    exact det_pos_of_norm_lt_one ((hub x).trans_lt (by norm_num))
  · set p : ℝ × ℝ × ℝ := (0, 0, t) with hp
    have hone : ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ u p v‖ ≤ 1 / 2 := fun v hv =>
      ((fderiv ℝ u p).le_opNorm v).trans
        ((mul_le_mul (hub p) hv (norm_nonneg _) (by norm_num)).trans (by norm_num))
    by_cases hx : p ∈ ball (0 : ℝ × ℝ × ℝ) ε
    · obtain ⟨τ, a, b, w, -, -, hτ, hz, hxd⟩ := hax t (hεU p (ball_subset_closedBall hx)).1
      set s := φ (ε⁻¹ • p)
      set D := (fderiv ℝ φ (ε⁻¹ • p)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))
      have ez : fderiv ℝ u p (0, 0, 1) =
          (0, 0, s * (a - 1) + D (0, 0, 1) * (τ - t)) := by
        rw [hud p hx]
        simp [hp, hτ, hz, s, D]
      have ex : fderiv ℝ u p (1, 0, 0) =
          (s * (b - 1), 0, s * w + D (1, 0, 0) * (τ - t)) := by
        rw [hud p hx]
        simp [hp, hτ, hxd, s, D]
      have bz := hone (0, 0, 1) (by simp [Prod.norm_def])
      have bx := hone (1, 0, 0) (by simp [Prod.norm_def])
      rw [ez] at bz
      rw [ex] at bx
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le] at bz bx
      refine ⟨t + s * (τ - t), 1 + (s * (a - 1) + D (0, 0, 1) * (τ - t)), 1 + s * (b - 1),
        s * w + D (1, 0, 0) * (τ - t), by linarith [bz.2.2.1], by linarith [bx.1.1], ?_, ?_, ?_⟩
      · simp only [hK, u, ← hp, if_pos hx]
        simp [hp, hτ, s]
      · rw [hKd, ← hp, add_apply, ez]
        simp
      · rw [hKd, ← hp, add_apply, ex]
        simp
    · refine ⟨t, 1, 1, 0, one_pos, one_pos, ?_, ?_, ?_⟩
      · simp only [hK, u, ← hp, if_neg hx, add_zero]
      · rw [hKd, ← hp, hud0 p hx]
        simp
      · rw [hKd, ← hp, hud0 p hx]
        simp
  · simp only [hK, u, if_pos h00, hg0]
    simp
  · have hev : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), φ (ε⁻¹ • x) = 1 := by
      have hc : Tendsto (fun x : ℝ × ℝ × ℝ => ε⁻¹ • x) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_smul ε⁻¹).tendsto (0 : ℝ × ℝ × ℝ)
      rw [nhdsSet_singleton] at hφ1
      exact hc.eventually hφ1
    filter_upwards [hev, isOpen_ball.mem_nhds h00] with x h1 h2
    simp only [hK, u, if_pos h2, h1, one_smul, add_sub_cancel]

/-- The diagonal and shear groups: six one-parameter groups of linear maps of space. -/
def axisGroup : Fin 6 → ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ
  | 0, s => frameMap (Real.exp s, 0, 0) (0, 1, 0) (0, 0, 1)
  | 1, s => frameMap (1, 0, 0) (0, Real.exp s, 0) (0, 0, 1)
  | 2, s => frameMap (1, 0, 0) (0, 1, 0) (0, 0, Real.exp s)
  | 3, s => frameMap (1, 0, 0) (s, 1, 0) (0, 0, 1)
  | 4, s => frameMap (1, 0, s) (0, 1, 0) (0, 0, 1)
  | 5, s => frameMap (1, 0, 0) (0, 1, s) (0, 0, 1)

theorem axisGroup_add (i : Fin 6) (s r : ℝ) :
    axisGroup i (s + r) = (axisGroup i s).comp (axisGroup i r) := by
  refine ContinuousLinearMap.ext fun ⟨x, y, z⟩ => ?_
  fin_cases i <;>
    simp [axisGroup, frameMap_apply, Real.exp_add, Prod.ext_iff] <;>
    ring1

theorem axisGroup_zero (i : Fin 6) : axisGroup i 0 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun ⟨x, y, z⟩ => ?_
  fin_cases i <;> simp [axisGroup, frameMap_apply]

theorem continuous_axisGroup (i : Fin 6) : Continuous (axisGroup i) := by
  fin_cases i <;> refine continuous_clm_apply.2 fun v => ?_ <;>
    simp only [axisGroup, frameMap_apply] <;> fun_prop

theorem keepsAxisAt_axisGroup (i : Fin 6) (s t : ℝ) : KeepsAxisAt (axisGroup i s) t := by
  unfold KeepsAxisAt
  rw [ContinuousLinearMap.fderiv]
  fin_cases i <;>
    simp [axisGroup, frameMap_apply, Real.exp_pos]

/-- The linear maps of the groups are realised. -/
theorem isAxisRealised_axisGroup (i : Fin 6) (s : ℝ) : IsAxisRealised (axisGroup i s) := by
  obtain ⟨η, hη, hsmall⟩ := exists_small_bound
  have hc : ContinuousAt (fun r => ‖axisGroup i r - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖) 0 :=
    ((continuous_axisGroup i).sub continuous_const).norm.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.eventually
    (eventually_le_nhds (show ‖axisGroup i 0 - ContinuousLinearMap.id ℝ _‖ < η by
      rw [axisGroup_zero, sub_self, norm_zero]; exact hη)))
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / δ)
  have hn0 : (0 : ℝ) < n := (div_nonneg (abs_nonneg s) hδ.le).trans_lt hn
  have hstep : IsAxisRealised (axisGroup i (s / n)) := by
    refine hsmall _ univ isOpen_univ (mem_univ _) (axisGroup i (s / n)).contDiff.contDiffOn
      (map_zero _) ?_ fun t _ => keepsAxisAt_axisGroup i _ t
    rw [ContinuousLinearMap.fderiv]
    refine hball ?_
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have key : ∀ m : ℕ, IsAxisRealised (axisGroup i (m * (s / n))) := fun m => by
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul, axisGroup_zero]
      exact isAxisRealised_id
    | succ m ih =>
      rw [Nat.cast_succ, add_one_mul, axisGroup_add, ContinuousLinearMap.coe_comp]
      exact ih.comp hstep
  have := key n
  rwa [mul_div_cancel₀ _ hn0.ne'] at this

/-- A linear map that keeps the framed axis and the orientation is realised. -/
theorem isAxisRealised_linear {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {a b w : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hz : L (0, 0, 1) = (0, 0, a)) (hx : L (1, 0, 0) = (b, 0, w))
    (hdet : 0 < LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) : IsAxisRealised L := by
  obtain ⟨d, c, e, hy⟩ : ∃ d c e, L (0, 1, 0) = (d, c, e) := ⟨_, _, _, rfl⟩
  have hc : 0 < c := by
    rw [← det3_eq_det, hx, hy, hz] at hdet
    simp [det3] at hdet
    nlinarith [mul_pos ha hb]
  have h : ⇑L = ⇑(axisGroup 5 ((e - w / b * d) / c)) ∘ ⇑(axisGroup 4 (w / b)) ∘
      ⇑(axisGroup 3 (d / c)) ∘ ⇑(axisGroup 2 (Real.log a)) ∘ ⇑(axisGroup 1 (Real.log c)) ∘
        ⇑(axisGroup 0 (Real.log b)) := funext fun ⟨x, y, z⟩ => by
    have hv : ((x, y, z) : ℝ × ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        y • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + z • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hx, hy, hz]
    simp [axisGroup, frameMap_apply, Real.exp_log, ha, hb, hc, Prod.ext_iff]
    refine ⟨?_, ?_⟩ <;> field_simp
    ring
  rw [h]
  exact (isAxisRealised_axisGroup _ _).comp ((isAxisRealised_axisGroup _ _).comp
    ((isAxisRealised_axisGroup _ _).comp ((isAxisRealised_axisGroup _ _).comp
      ((isAxisRealised_axisGroup _ _).comp (isAxisRealised_axisGroup _ _)))))

/-- **Germs that keep the framed axis are realised.** -/
theorem isAxisRealised_of_keepsAxis {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0 : ℝ × ℝ × ℝ) ∈ U) (hg : ContDiffOn ℝ ∞ g U) (hg0 : g 0 = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ g 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    (hax : ∀ t : ℝ, ((0 : ℝ), (0 : ℝ), t) ∈ U → KeepsAxisAt g t) : IsAxisRealised g := by
  obtain ⟨-, a, b, w, ha, hb, -, hz, hx⟩ := hax 0 h0
  set A := fderiv ℝ g 0
  change A (0, 0, 1) = _ at hz
  change A (1, 0, 0) = _ at hx
  let A' := A.toContinuousLinearEquivOfDetNeZero hdet.ne'
  set B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (A'.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
  have hAB : ∀ v, B (A v) = v := A'.symm_apply_apply
  have hBz : B (0, 0, 1) = (0, 0, a⁻¹) := by
    rw [show ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = a⁻¹ • A (0, 0, 1) by simp [hz, ha.ne'], map_smul, hAB]
    simp
  have hBx : B (1, 0, 0) = (b⁻¹, 0, -(b⁻¹ * w * a⁻¹)) := by
    rw [show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = b⁻¹ • (A (1, 0, 0) - (w * a⁻¹) • A (0, 0, 1)) by
      simp [hx, hz, ha.ne', hb.ne'], map_smul, map_sub, map_smul, hAB, hAB]
    simp
    ring
  have hBdet : 0 < LinearMap.det (B : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    have h1 : LinearMap.det (B : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) *
        LinearMap.det (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = 1 := by
      rw [← LinearMap.det_comp, show (B : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ
        (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = LinearMap.id from LinearMap.ext hAB, LinearMap.det_id]
    exact (mul_pos_iff_of_pos_right hdet).1 (h1 ▸ one_pos)
  obtain ⟨η, hη, hsmall⟩ := exists_small_bound
  have hgd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hh : IsAxisRealised (⇑B ∘ g) := by
    refine hsmall _ U hU h0 (B.contDiff.comp_contDiffOn hg) (by simp [hg0]) ?_ fun t ht => ?_
    · rw [fderiv_comp 0 B.differentiableAt (hgd 0 h0), ContinuousLinearMap.fderiv,
        show B.comp A = ContinuousLinearMap.id ℝ _ from ContinuousLinearMap.ext hAB, sub_self,
        norm_zero]
      exact hη.le
    · obtain ⟨τ, a', b', w', ha', hb', hτ, hz', hx'⟩ := hax t ht
      refine KeepsAxisAt.comp ⟨τ, a', b', w', ha', hb', hτ, hz', hx'⟩ hτ ?_ (hgd _ ht)
        B.differentiableAt
      refine ⟨τ * a⁻¹, a⁻¹, b⁻¹, -(b⁻¹ * w * a⁻¹), inv_pos.2 ha, inv_pos.2 hb, ?_,
        by rw [ContinuousLinearMap.fderiv, hBz], by rw [ContinuousLinearMap.fderiv, hBx]⟩
      rw [show ((0 : ℝ), (0 : ℝ), τ) = τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul, hBz]
      simp
  have e : g = ⇑A ∘ (⇑B ∘ g) := funext fun v => (A'.apply_symm_apply (g v)).symm
  rw [e]
  exact (isAxisRealised_linear ha hb hz hx hdet).comp hh

end RibbonGraphB

end
