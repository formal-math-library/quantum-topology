/-
A diagram of the shell over which the round diagram lies by a map that is not injective.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Sutured.Decomposition.CountedDomains
import Canon.Models.FurtherNotions.SuturedFloer.RoundDiagram

/-!
# The wrapped diagram of the shell

A local biholomorphism of the annulus `ℂ \ {0}` into itself is injective on the disc of radius three
about zero, where the circles of the round diagram lie, but not on the annulus: it wraps the outer
end.  The images of the circles are the circles of another diagram of the shell.

## Main definitions and results

* `FurtherNotions.WrappedDiagram.wrap`: the map.
* `FurtherNotions.WrappedDiagram.diagram`: the diagram.
* `FurtherNotions.WrappedDiagram.not_injective_wrap`: the map is not injective.
* `FurtherNotions.WrappedDiagram.injOn_wrap`: it is injective off the outer regions.

This file contains lemmas and a model only.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Function HeegaardFloer Sutured Sutured.Shell
open FloerTheory.SuturedShellSigns

noncomputable section

namespace FurtherNotions.WrappedDiagram

attribute [local instance] finrank_real_complex_fact'

open Complex in
/-- **A holomorphic map of the punctured plane that is locally but not globally injective**: the
function `w * exp (∫ (exp w - 1) / w)`. -/
theorem exists_entire : ∃ F : ℂ → ℂ, (∀ w, F w = 0 ↔ w = 0) ∧ (∀ w, ∃ a ≠ 0, HasDerivAt F a w) ∧
    ∃ w₁ w₂, w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₁ ≠ w₂ ∧ F w₁ = F w₂ := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = dslope Complex.exp 0 := ⟨_, rfl⟩
  have hgd : Differentiable ℂ g := by
    have := (Complex.differentiableOn_dslope (f := Complex.exp) (c := 0) Filter.univ_mem).2
      Complex.differentiable_exp.differentiableOn
    exact hg ▸ differentiableOn_univ.1 this
  have hgw : ∀ w, w * g w = Complex.exp w - 1 := fun w => by
    simpa [hg] using sub_smul_dslope Complex.exp 0 w
  have hgc : ∀ w, conj (g (conj w)) = g w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hg, dslope_same]
    · refine mul_left_cancel₀ hw ?_
      have h := congrArg conj (hgw (conj w))
      rw [map_mul, conj_conj, map_sub, ← exp_conj, conj_conj, map_one] at h
      rw [h, hgw]
  obtain ⟨h, h0, hh'⟩ := hgd.isExactOn_univ.with_val_at 0 0
  have hh : ∀ w, HasDerivAt h (g w) w := fun w => hh' w (mem_univ w)
  have hhc : ∀ w, h (conj w) = conj (h w) := fun w => by
    have hd : ∀ w, HasDerivAt (conj ∘ h ∘ conj - h) 0 w := fun w => by
      have := (hh (conj w)).conj_conj
      rw [hgc, Complex.conj_conj] at this
      exact (this.sub (hh w)).congr_deriv (sub_self _)
    have := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) w 0
    simp only [Pi.sub_apply, Function.comp_apply, map_zero, h0, sub_zero, sub_eq_zero] at this
    rw [← this, Complex.conj_conj]
  refine ⟨fun w => w * exp (h w), fun w => by simp, fun w => ⟨exp (h w) * exp w, by simp, ?_⟩, ?_⟩
  · refine ((hasDerivAt_id w).mul (hh w).cexp).congr_deriv ?_
    simp only [id]
    linear_combination exp (h w) * hgw w
  -- the argument turns by more than a half along the imaginary axis
  set H : ℝ → ℝ := fun y => (h (I * y)).im with hH
  have hHd : ∀ y : ℝ, HasDerivAt H (g (I * y)).re y := fun y => by
    have h1 := ((hh (I * y)).comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).const_mul I)).comp_ofReal
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h1).congr_deriv (by simp)
  have hHs : ∀ y : ℝ, y * (g (I * y)).re = Real.sin y := fun y => by
    have := congrArg Complex.im (hgw (I * y))
    rw [mul_comm I, exp_mul_I] at this
    simpa [mul_comm I, ← Complex.ofReal_sin, ← Complex.ofReal_cos] using this
  have hle : 8 / 5 ≤ H (12 / 5) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y => H y - (y - y ^ 3 / 18))
        ((g (I * y)).re - (1 - y ^ 2 / 6)) y := fun y =>
      ((hHd y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 18))).congr_deriv
        (by norm_num; ring)
    have := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (12 / 5))
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) (by norm_num)
    · have h1 : H 0 = 0 := by simp [hH, h0]
      simp only [h1] at this
      norm_num at this
      linarith
    · rw [interior_Icc] at hy
      rw [(hd y).deriv]
      have h1 := Real.sin_ge_sub_cube hy.1.le
      rw [← hHs y] at h1
      refine sub_nonneg.2 (le_of_mul_le_mul_left ?_ hy.1)
      linarith [show y * (1 - y ^ 2 / 6) = y - y ^ 3 / 6 by ring]
  obtain ⟨y, hy, hyH⟩ : Real.pi / 2 ∈ H '' Icc 0 (12 / 5) := by
    refine intermediate_value_Icc (by norm_num)
      (fun y _ => (hHd y).continuousAt.continuousWithinAt) ?_
    have := Real.pi_lt_d2
    exact ⟨by simp [hH, h0]; positivity, by linarith⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [hH, ofReal_zero, mul_zero, h0, zero_im] at hyH
    linarith [Real.pi_pos]
  have hreal : I * y * exp (h (I * y)) = ((-(y * Real.exp (h (I * y)).re) : ℝ) : ℂ) := by
    have : exp (h (I * y)) = Real.exp (h (I * y)).re * I := by
      conv_lhs => rw [← re_add_im (h (I * y)), show (h (I * y)).im = Real.pi / 2 from hyH]
      rw [exp_add, exp_mul_I]
      simp
    rw [this]
    push_cast
    linear_combination (y * exp (h (I * y)).re : ℂ) * I_mul_I
  refine ⟨I * y, conj (I * y), by simpa using hy0, by simpa using hy0, fun e => hy0 ?_, ?_⟩
  · have := congrArg im e
    simp at this
    linarith
  · show I * y * exp (h (I * y)) = conj (I * y) * exp (h (conj (I * y)))
    rw [hhc, exp_conj, ← map_mul, hreal, conj_ofReal]

/-- An entire function is a local biholomorphism where its derivative is not zero. -/
theorem isLocalDiffeomorph_of_hasDerivAt {F : ℂ → ℂ} (hF : ∀ w, ∃ a ≠ 0, HasDerivAt F a w) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω F := fun w => by
  have hd : Differentiable ℂ F := fun w => (hF w).choose_spec.2.differentiableAt
  have hc : ContDiff ℂ ω F := hd.contDiff
  obtain ⟨a, ha, hw⟩ := hF w
  let e := hc.contDiffAt.toOpenPartialHomeomorph F (hw.hasFDerivAt_equiv ha) (by simp)
  refine Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e hc.contMDiff.contMDiffOn
    (fun z hz => ?_) (hc.contDiffAt.mem_toOpenPartialHomeomorph_source (hw.hasFDerivAt_equiv ha) _)
  obtain ⟨b, hb, hz'⟩ := hF (e.symm z)
  exact (e.contDiffAt_symm_deriv hb hz hz' hc.contDiffAt).contMDiffAt.contMDiffWithinAt

/-- **The wrapping map**: a local biholomorphism of the punctured plane into itself that is not
injective and agrees with a diffeomorphism on the disc of radius three. -/
theorem exists_wrap : ∃ (p : Equator → Equator) (e : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator),
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p ∧ ¬ Injective p ∧
      (∀ w, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w : ℂ →L[ℝ] ℂ).det) ∧
      ∀ w : Equator, ‖(w : ℂ)‖ ≤ 3 → p w = e w := by
  obtain ⟨F, hF0, hF, w₁, w₂, hw₁, hw₂, hne, heq⟩ := exists_entire
  -- near the origin the function is injective
  obtain ⟨δ, hδ, hinj⟩ : ∃ δ > 0, InjOn F (ball 0 δ) := by
    obtain ⟨Φ, h0, hΦ⟩ := isLocalDiffeomorph_of_hasDerivAt hF 0
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Φ.open_source 0 h0
    exact ⟨δ, hδ, (Φ.toPartialEquiv.injOn.congr hΦ.symm).mono hsub⟩
  set ε : ℝ := δ / 4 with hεδ
  have hε : 0 < ε := by positivity
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  -- so the function of a small multiple extends from the disc to a diffeomorphism of the plane
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ x, G x = F (ε * x) := ⟨_, fun _ => rfl⟩
  have hG0 : ∀ x, G x = 0 ↔ x = 0 := fun x => by rw [hG, hF0]; simp [hεC]
  have hGd : ∀ x, ∃ a ≠ 0, HasDerivAt G a x := fun x => by
    obtain ⟨a, ha, h⟩ := hF (ε * x)
    rw [show G = F ∘ fun x => ε * x from funext hG]
    exact ⟨a * ε, mul_ne_zero ha hεC,
      (h.comp x ((hasDerivAt_id x).const_mul (ε : ℂ))).congr_deriv (by simp)⟩
  have h3 : ∀ x, ∃ a ≠ 0, HasFDerivAt (fun x : ℂ => G (3 * x))
      ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) x := fun x => by
    obtain ⟨a, ha, h⟩ := hGd (3 * x)
    exact ⟨a * 3, mul_ne_zero ha three_ne_zero, ((h.comp x ((hasDerivAt_id x).const_mul
      (3 : ℂ))).congr_deriv (by simp)).hasFDerivAt.restrictScalars ℝ⟩
  have hGc : Differentiable ℂ G := fun w => (hGd w).choose_spec.2.differentiableAt
  have h3c : ContDiff ℝ ∞ fun x : ℂ => G (3 * x) := by
    exact ((hGc.contDiff (n := ω)).comp (contDiff_const.mul contDiff_id)).restrict_scalars ℝ
      |>.of_le le_top
  have h3i : InjOn (fun x : ℂ => G (3 * x)) (ball 0 (4 / 3)) := fun x hx y hy h => by
    have hb : ∀ x ∈ ball (0 : ℂ) (4 / 3), (ε * (3 * x) : ℂ) ∈ ball (0 : ℂ) δ := fun x hx => by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, Complex.norm_ofNat]
      nlinarith
    simp only [hG] at h
    exact mul_left_cancel₀ three_ne_zero (mul_left_cancel₀ hεC (hinj (hb x hx) (hb y hy) h))
  have h3b : ∀ x ∈ ball (0 : ℂ) (4 / 3), Bijective (fderiv ℝ (fun x : ℂ => G (3 * x)) x) :=
    fun x _ => by
    obtain ⟨a, ha, h⟩ := h3 x
    rw [h.fderiv]
    exact ⟨fun v w hvw => mul_right_cancel₀ ha hvw, fun v => ⟨v / a, div_mul_cancel₀ v ha⟩⟩
  have h3p : 0 < (fderiv ℝ (fun x : ℂ => G (3 * x)) 0).det := by
    obtain ⟨a, ha, h⟩ := h3 0
    rw [h.fderiv, ModelDisk.det_restrictScalars_toSpanSingleton]
    exact Complex.normSq_pos.2 ha
  obtain ⟨Θ, hΘ, hΘG⟩ := Manifold.exists_supportedFamily_eqOn_ball isOpen_ball
    (closedBall_subset_ball (by norm_num)) h3c.contDiffOn h3i h3b h3p
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hΘe : ∀ w : ℂ, ‖w‖ ≤ 3 → Θ 1 (w / 3) = G w := fun w hw => by
    have := hΘG.self_of_nhdsSet (w / 3) (by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
      linarith)
    rw [this, mul_div_cancel₀ w three_ne_zero]
  have h0 : Θ 1 0 = 0 := by
    have := hΘe 0 (by simp)
    rwa [zero_div, (hG0 0).2 rfl] at this
  have hne0 : ∀ w : ℂ, w ≠ 0 → Θ 1 (w / 3) ≠ 0 := fun w hw h => by
    have := (hΘ.bijective 1).1 (h.trans h0.symm)
    exact hw (by simpa using this)
  have hne0' : ∀ w : ℂ, w ≠ 0 → 3 * Θ' 1 w ≠ 0 := fun w hw h => by
    have h' : Θ' 1 w = 0 := by simpa using h
    rw [← (hinv 1 w).2, h', h0] at hw
    exact hw rfl
  let e : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator :=
    { toFun w := ⟨Θ 1 (w / 3), hne0 w w.ne_zero⟩
      invFun w := ⟨3 * Θ' 1 w, hne0' w w.ne_zero⟩
      left_inv w := Subtype.ext (by
        show 3 * Θ' 1 (Θ 1 ((w : ℂ) / 3)) = w
        rw [(hinv 1 _).1, mul_div_cancel₀ _ three_ne_zero])
      right_inv w := Subtype.ext (by
        show Θ 1 (3 * Θ' 1 (w : ℂ) / 3) = w
        rw [mul_div_cancel_left₀ _ three_ne_zero, (hinv 1 _).2])
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff equatorOpens _).1
        (((hΘ.contDiff 1).comp (contDiff_id.div_const 3)).contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff equatorOpens _).1
        ((contDiff_const.mul (hΘ'.contDiff 1)).contMDiff.comp contMDiff_subtype_val) }
  refine ⟨fun w => ⟨G w, (hG0 w).not.2 w.ne_zero⟩, e, ?_, fun h => ?_, fun w => ?_, fun w hw =>
    Subtype.ext (hΘe w hw).symm⟩
  · have hl : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (G ∘ (Subtype.val : Equator → ℂ)) := fun w =>
      (Manifold.isLocalDiffeomorph_subtype_val equatorOpens w).comp 𝓘(ℂ) ℂ
        (isLocalDiffeomorph_of_hasDerivAt hGd w)
    have hc : Continuous fun w : Equator => (⟨G w, (hG0 w).not.2 w.ne_zero⟩ : Equator) :=
      (hGc.continuous.comp continuous_subtype_val).subtype_mk _
    exact fun w => .of_comp_left hc.continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val equatorOpens _) (hl w)
  · have := h (a₁ := ⟨w₁ / ε, div_ne_zero hw₁ hεC⟩) (a₂ := ⟨w₂ / ε, div_ne_zero hw₂ hεC⟩)
      (Subtype.ext (by
        show G (w₁ / ε) = G (w₂ / ε)
        rw [hG, hG, mul_div_cancel₀ _ hεC, mul_div_cancel₀ _ hεC, heq]))
    exact hne ((div_left_inj' hεC).1 (congrArg Subtype.val this))
  · set g : ℂ → ℂ := fun z => Θ 1 (z / 3)
    have hg : HasFDerivAt g ((3⁻¹ : ℝ) • fderiv ℝ (Θ 1) (w / 3)) w := by
      have h3 : HasFDerivAt (fun z : ℂ => z / 3) ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) (w : ℂ) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (w : ℂ)).const_smul (3⁻¹ : ℝ)).congr_of_eventuallyEq
          (.of_forall fun z => by simp [div_eq_inv_mul])
      exact (((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp (w : ℂ) h3).congr_fderiv
        (by simp)
    have hv : ∀ z : Equator, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : Equator → ℂ) z :=
      fun z => (contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero
    have h1 := mfderiv_comp w (hv (e w)) (e.contMDiff.mdifferentiable (by simp) w)
    have h2 := mfderiv_comp w (g := g) hg.differentiableAt.mdifferentiableAt (hv w)
    rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
    have h4 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w : ℂ →L[ℝ] ℂ) = (3⁻¹ : ℝ) • fderiv ℝ (Θ 1) (w / 3) := by
      refine Eq.trans ?_ (h1.symm.trans (h2.trans ?_))
      · rfl
      · rw [mfderiv_eq_fderiv, hg.fderiv]
        rfl
    rw [h4]
    exact lt_of_lt_of_eq (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 3⁻¹) _)
      (hΘ.det_fderiv_pos 1 (w / 3))) (LinearMap.det_smul _ _).symm

/-- The wrapping map. -/
def wrap : Equator → Equator := exists_wrap.choose

/-- A diffeomorphism that agrees with it on the disc of radius three. -/
def unwound : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator := exists_wrap.choose_spec.choose

/-- The wrapping map is a local biholomorphism. -/
theorem isLocalDiffeomorph_wrap : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω wrap :=
  exists_wrap.choose_spec.choose_spec.1

/-- It is not injective. -/
theorem not_injective_wrap : ¬ Injective wrap := exists_wrap.choose_spec.choose_spec.2.1

/-- The diffeomorphism `unwound` preserves the orientation: its derivative has a positive
determinant. -/
theorem det_unwound (w : Equator) : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) unwound w : ℂ →L[ℝ] ℂ).det :=
  exists_wrap.choose_spec.choose_spec.2.2.1 w

/-- On the disc of radius three about zero the map `wrap` agrees with the diffeomorphism `unwound`.
-/
theorem wrap_eq {w : Equator} (hw : ‖(w : ℂ)‖ ≤ 3) : wrap w = unwound w :=
  exists_wrap.choose_spec.choose_spec.2.2.2 w hw

/-- **The wrapped diagram**: the images of the circles of the round diagram. -/
abbrev diagram : BalancedDiagram Shell.sutures :=
  reparametrised RoundDiagram.diagram unwound.symm (PointPath.det_symm_pos unwound det_unwound)

/-- The circles of the round diagram lie in the disc of radius three. -/
theorem norm_le_three {w : Equator} (k : Fin 1)
    (hw : w ∈ RoundDiagram.lower k ∨ w ∈ RoundDiagram.upper k) : ‖(w : ℂ)‖ ≤ 3 := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [RoundDiagram.mem_lower, RoundDiagram.mem_upper] at hw
  have key : ∀ a : ℂ, ‖a‖ = 1 → Complex.normSq (w - a) = 2 → ‖(w : ℂ)‖ ≤ 3 := fun a ha h => by
    rw [Complex.normSq_eq_norm_sq] at h
    have h2 : ‖(w : ℂ) - a‖ ≤ 2 := by nlinarith [norm_nonneg ((w : ℂ) - a)]
    linarith [norm_le_norm_sub_add (w : ℂ) a]
  exact hw.elim (key _ (by simp)) (key _ (by simp))

/-- The map carries the lower circle of the round diagram to that of the wrapped one. -/
theorem image_lower (k : Fin 1) :
    wrap '' range (RoundDiagram.diagram.lower k) = range (diagram.lower k) :=
  (image_congr fun _ hw => wrap_eq (norm_le_three k (Or.inl hw))).trans (range_comp _ _).symm

/-- The map carries the upper circle of the round diagram to that of the wrapped one. -/
theorem image_upper (k : Fin 1) :
    wrap '' range (RoundDiagram.diagram.upper k) = range (diagram.upper k) :=
  (image_congr fun _ hw => wrap_eq (norm_le_three k (Or.inr hw))).trans (range_comp _ _).symm

/-- The outside of the disc of radius three lies in an outer region. -/
theorem mem_outerRegions {w : Equator} (hw : 3 < ‖(w : ℂ)‖) :
    w ∈ RoundDiagram.diagram.outerRegions := by
  set A : Set Equator := {v | 3 < ‖(v : ℂ)‖}
  set L := Manifold3.circleSet RoundDiagram.diagram.lower ∪
    Manifold3.circleSet RoundDiagram.diagram.upper
  have hAL : A ⊆ Lᶜ := by
    rintro v hv (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [(norm_le_three k (Or.inl hk)).not_gt hv, (norm_le_three k (Or.inr hk)).not_gt hv]
  have hA : IsPreconnected A := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    convert Jordan.isPreconnected_compl_closedBall 0 3 using 1
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using (show 3 < ‖(v : ℂ)‖ from hv)
    · have hz' : 3 < ‖z‖ := by simpa using hz
      exact ⟨⟨z, norm_pos_iff.1 (by linarith)⟩, hz', rfl⟩
  refine (RoundDiagram.diagram.mem_outerRegions_iff_not_isCompact (hAL hw)).2 fun hK => ?_
  have hsub : A ⊆ closure (connectedComponentIn Lᶜ w) :=
    (hA.subset_connectedComponentIn hw hAL).trans subset_closure
  obtain ⟨R, hR⟩ := (hK.image continuous_subtype_val).isBounded.exists_norm_le
  have hb : 0 < max R 3 + 1 := by positivity
  have hn : ‖((max R 3 + 1 : ℝ) : ℂ)‖ = max R 3 + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
  have := hR _ ⟨⟨((max R 3 + 1 : ℝ) : ℂ), Complex.ofReal_ne_zero.2 hb.ne'⟩, hsub ?_, rfl⟩
  · rw [hn] at this
    linarith [le_max_left R 3]
  · show 3 < ‖((max R 3 + 1 : ℝ) : ℂ)‖
    rw [hn]
    linarith [le_max_right R 3]

/-- **The map is injective off the outer regions.** -/
theorem injOn_wrap : InjOn wrap RoundDiagram.diagram.outerRegionsᶜ := fun v hv w hw h => by
  have key : ∀ {w : Equator}, w ∉ RoundDiagram.diagram.outerRegions → ‖(w : ℂ)‖ ≤ 3 := fun hw =>
    not_lt.1 fun h => hw (mem_outerRegions h)
  rw [wrap_eq (key hv), wrap_eq (key hw)] at h
  exact unwound.injective h

end FurtherNotions.WrappedDiagram

end
