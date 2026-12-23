/-
The two-form of the zeros near an axis against other two-forms.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Current
import Canon.Lemmas.SeibergWitten.MovingPath.ClockVariation
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisSlope

/-!
# The variation of the zeros

The zeros of a vortex section are one sheet near the axis. We integrate the product of their
two-form with another two-form. If the sheet is the axis this is an integral over the axis. To the
first order in the distance it changes by the integral of the exterior derivative over the region
between the axis and the first moments of the zeros.

## Main result

* `SeibergWitten.VortexPosition.exists_abs_integral_formProduct_sub_le`.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

open MovingPath (formProduct)

/-- Taylor's formula for smooth functions with compact support. -/
private theorem exists_norm_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖fderiv ℝ f p‖ ≤ M) ∧ ∀ p q,
      ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ M * ‖p - q‖ ∧
        ‖f p - f q - fderiv ℝ f q (p - q)‖ ≤ M * ‖p - q‖ ^ 2 := by
  obtain ⟨C₀, h₀⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨C₁, h₁⟩ := (hf.fderiv_right (m := ∞) (by simp)).lipschitzWith_of_hasCompactSupport
    (hc.fderiv ℝ) (by simp)
  have h2 := (h₁.weaken (le_max_right C₀ C₁)).norm_sub_le
  refine ⟨_, (max C₀ C₁).2, fun p => norm_fderiv_le_of_lipschitz ℝ (h₀.weaken (le_max_left C₀ C₁)),
    fun p q => ⟨h2 p q, ?_⟩⟩
  rw [sq, ← mul_assoc]
  exact (convex_closedBall q ‖p - q‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun x _ => hf.differentiable (by simp) x) (fun x hx => (h2 x q).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) (max C₀ C₁).2))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)

variable {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- The exterior derivative of a two-form on a vector across the axis and the axis. -/
private def normalDeriv (θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (ζ : ℂ) : ℂ →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(1, 0), (I, 0)]).comp
    ((extDeriv θ (ζ, 0)).curryLeft.comp (.inr ℝ ℂ ℂ))

private theorem normalDeriv_apply (ζ z : ℂ) : normalDeriv θ ζ z =
    fderiv ℝ θ (ζ, 0) (0, z) ![(1, 0), (I, 0)] +
      (z.re * fderiv ℝ θ (ζ, 0) (1, 0) ![(I, 0), (0, 1)] +
        z.im * fderiv ℝ θ (ζ, 0) (1, 0) ![(I, 0), (0, I)]) -
      (z.re * fderiv ℝ θ (ζ, 0) (I, 0) ![(1, 0), (0, 1)] +
        z.im * fderiv ℝ θ (ζ, 0) (I, 0) ![(1, 0), (0, I)]) := by
  have h1 (x y z : ℂ × ℂ) : Fin.removeNth 1 ![x, y, z] = ![x, z] := by
    ext i : 1
    fin_cases i <;> rfl
  have h2 (x y z : ℂ × ℂ) : Fin.removeNth 2 ![x, y, z] = ![x, y] := by
    ext i : 1
    fin_cases i <;> rfl
  have h3 : normalDeriv θ ζ z = extDeriv θ (ζ, 0) ![(0, z), (1, 0), (I, 0)] := rfl
  have h4 (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x : ℂ × ℂ) :
      T ![(0, z), x] = -(z.re * T ![x, (0, 1)] + z.im * T ![x, (0, I)]) := by
    have e : ((0, z) : ℂ × ℂ) = z.re • (0, 1) + z.im • (0, I) := by ext <;> simp
    rw [← twoForm_apply, twoForm_swap, e, map_add, map_smul, map_smul]
    rfl
  rw [h3]
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_three, h1, h2, h4]
  ring

private theorem continuous_normalDeriv (hθ : Continuous (fderiv ℝ θ)) :
    Continuous (normalDeriv θ) := by
  have h1 : Continuous fun ζ : ℂ => extDeriv θ (ζ, 0) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℂ × ℂ) ℝ).continuous.comp
      (hθ.comp (by fun_prop))
  exact continuous_const.clm_comp
    ((ContinuousAlternatingMap.curryLeftLI.continuous.comp h1).clm_comp continuous_const)

/-- **A closed two-form near the axis** against a fixed two-form, if it is nearly vertical in the
mean. -/
private theorem exists_abs_integral_sub_le (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ ball 0 1) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {δ : ℝ} {Q : ℂ × ℂ → ℝ}, 0 ≤ δ →
      IsStripForm τ 2 δ → Integrable τ → IntegrableOn Q (ball 0 1 ×ˢ univ) →
      (∀ p x y, |τ p ![x, y] - τ p ![(0, x.2), (0, y.2)]| ≤ Q p * (‖x‖ * ‖y‖)) →
      |(∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => τ p ![x, y]) -
        ∫ p : ℂ × ℂ, (θ (p.1, 0) ![(1, 0), (I, 0)] + normalDeriv θ p.1 p.2) *
          τ p ![(0, 1), (0, I)]| ≤
        M * (δ ^ 2 * (∫ p, ‖τ p‖) + δ * ∫ p in ball 0 1 ×ˢ univ, Q p) := by
  obtain ⟨M, hM, hM1, hM2⟩ := exists_norm_sub_fderiv_le hθ hc
  refine ⟨11 * M, by positivity, fun {τ δ Q} hδ hτ hτi hQi hQ => ?_⟩
  -- the support
  have hK : IsCompact (Prod.fst '' tsupport θ) := hc.isCompact.image continuous_fst
  have hK1 : Prod.fst '' tsupport θ ⊆ ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_ball_zero_iff.2 ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 (hs hp)))
  have hK2 := hK1.trans (ball_subset_ball one_le_two)
  have h0 {p : ℂ × ℂ} (hp : p.1 ∉ Prod.fst '' tsupport θ) : θ p = 0 ∧ fderiv ℝ θ p = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hp ⟨p, h, rfl⟩,
      fderiv_of_notMem_tsupport ℝ fun h => hp ⟨p, h, rfl⟩⟩
  have hev (x y : ℂ × ℂ) : ContDiff ℝ ∞ fun p => θ p ![x, y] :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).contDiff.comp hθ
  have hθ' : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  have hev' (v x y : ℂ × ℂ) : Continuous fun p => fderiv ℝ θ p v ![x, y] :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp
      (hθ'.clm_apply continuous_const)
  have hi {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ p, p.1 ∉ Prod.fst '' tsupport θ → g p = 0)
      (x y : ℂ × ℂ) : Integrable fun p => g p * τ p ![x, y] :=
    hτ.integrable_mul_apply hg hK hK2 hg0 x y
  -- the form is closed
  have hS (L : ℂ →L[ℝ] ℝ) (x y a b c : ℂ × ℂ) : ∃ S : ℂ × ℂ → ℝ, (Integrable S ∧ ∫ p, S p = 0) ∧
      ∀ p, S p = (L a.2 * θ p ![x, y] + L p.2 * fderiv ℝ θ p a ![x, y]) * τ p ![b, c] -
        (L b.2 * θ p ![x, y] + L p.2 * fderiv ℝ θ p b ![x, y]) * τ p ![a, c] +
        (L c.2 * θ p ![x, y] + L p.2 * fderiv ℝ θ p c ![x, y]) * τ p ![a, b] := by
    have h1 (v : ℂ × ℂ) : Continuous fun p : ℂ × ℂ =>
        L v.2 * θ p ![x, y] + L p.2 * fderiv ℝ θ p v ![x, y] :=
      ((hev x y).continuous.const_mul _).add ((L.continuous.comp continuous_snd).mul (hev' v x y))
    have h2 (v : ℂ × ℂ) (u w : ℂ × ℂ) := hi (h1 v) (fun p hp => by simp [h0 hp]) u w
    refine ⟨_, ⟨((h2 a b c).sub (h2 b a c)).add (h2 c a b), ?_⟩, fun p => rfl⟩
    have hL : ContDiff ℝ ∞ fun p : ℂ × ℂ => L p.2 := L.contDiff.comp contDiff_snd
    have h3 (p v : ℂ × ℂ) : fderiv ℝ (fun p : ℂ × ℂ => L p.2 * θ p ![x, y]) p v =
        L v.2 * θ p ![x, y] + L p.2 * fderiv ℝ θ p v ![x, y] := by
      have h4 : HasFDerivAt (fun p : ℂ × ℂ => L p.2) (L.comp (.snd ℝ ℂ ℂ)) p :=
        L.hasFDerivAt.comp p hasFDerivAt_snd
      have h5 : HasFDerivAt (fun p => θ p ![x, y])
          ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).comp (fderiv ℝ θ p)) p :=
        (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).hasFDerivAt.comp p
          (hθ.differentiable (by simp) p).hasFDerivAt
      rw [show fderiv ℝ (fun p : ℂ × ℂ => L p.2 * θ p ![x, y]) p = _ from (h4.mul h5).fderiv]
      simp
      ring
    have h4 : tsupport (fun p : ℂ × ℂ => L p.2 * θ p ![x, y]) ⊆ tsupport θ :=
      closure_mono fun p hp h => hp (by simp [h])
    have h5 := integral_fderiv_mul_apply (isOpen_ball.prod isOpen_univ)
      (hτ.contDiffOn.of_le (by simp)) (fun p hp => hτ.extDeriv_eq_zero hp.1)
      ((hL.mul (hev x y)).of_le (by simp)) (hc.of_isClosed_subset isClosed_closure h4)
      (h4.trans fun p hp => ⟨hK2 ⟨p, hp, rfl⟩, mem_univ _⟩) a b c
    simp only [h3] at h5
    exact h5
  have hadd {f g : ℂ × ℂ → ℝ} (hf : Integrable f ∧ ∫ p, f p = 0)
      (hg : Integrable g ∧ ∫ p, g p = 0) : Integrable (f + g) ∧ ∫ p, (f + g) p = 0 :=
    ⟨hf.1.add hg.1, by rw [integral_add' hf.1 hg.1, hf.2, hg.2, add_zero]⟩
  have hsub {f g : ℂ × ℂ → ℝ} (hf : Integrable f ∧ ∫ p, f p = 0)
      (hg : Integrable g ∧ ∫ p, g p = 0) : Integrable (f - g) ∧ ∫ p, (f - g) p = 0 :=
    ⟨hf.1.sub hg.1, by rw [integral_sub' hf.1 hg.1, hf.2, hg.2, sub_zero]⟩
  obtain ⟨S₁, h₁, e₁⟩ := hS reCLM (I, 0) (0, 1) (1, 0) (0, 1) (0, I)
  obtain ⟨S₂, h₂, e₂⟩ := hS imCLM (I, 0) (0, I) (1, 0) (0, 1) (0, I)
  obtain ⟨S₃, h₃, e₃⟩ := hS reCLM (1, 0) (0, 1) (I, 0) (0, 1) (0, I)
  obtain ⟨S₄, h₄, e₄⟩ := hS imCLM (1, 0) (0, I) (I, 0) (0, 1) (0, I)
  obtain ⟨S₅, h₅, e₅⟩ := hS reCLM (0, 1) (0, I) (1, 0) (I, 0) (0, 1)
  obtain ⟨hSi, hS0⟩ := hsub (hsub (hsub (hadd h₁ h₂) h₃) h₄) h₅
  set P : ℂ × ℂ → ℝ := fun p => formProduct (fun x y => θ p ![x, y]) fun x y => τ p ![x, y] with hP
  set F : ℂ × ℂ → ℝ := fun p => (θ (p.1, 0) ![(1, 0), (I, 0)] + normalDeriv θ p.1 p.2) *
    τ p ![(0, 1), (0, I)] with hF
  have hPi : Integrable P := by
    have h1 (x y a b : ℂ × ℂ) := hi (hev x y).continuous (fun p hp => by simp [h0 hp]) a b
    exact (((((h1 _ _ _ _).sub (h1 _ _ _ _)).add (h1 _ _ _ _)).add (h1 _ _ _ _)).sub
      (h1 _ _ _ _)).add (h1 _ _ _ _)
  have hFi : Integrable F := by
    refine hi (((hev _ _).continuous.comp (by fun_prop)).add
      (((continuous_normalDeriv hθ').comp continuous_fst).clm_apply continuous_snd))
      (fun p hp => ?_) _ _
    obtain ⟨h1, h2⟩ := h0 (p := (p.1, 0)) hp
    change θ (p.1, 0) ![(1, 0), (I, 0)] + normalDeriv θ p.1 p.2 = 0
    rw [normalDeriv_apply, h1, h2]
    simp
  -- the error at each point
  have hb (p : ℂ × ℂ) : ‖P p - F p + (S₁ + S₂ - S₃ - S₄ - S₅) p‖ ≤
      11 * M * (δ ^ 2 * ‖τ p‖ + δ * (ball 0 1 ×ˢ univ).indicator Q p) := by
    have hq (p : ℂ × ℂ) : 0 ≤ Q p := by simpa using (abs_nonneg _).trans (hQ p (1, 0) (1, 0))
    have hr : 0 ≤ 11 * M * (δ ^ 2 * ‖τ p‖ + δ * (ball 0 1 ×ˢ univ).indicator Q p) := by
      have := indicator_nonneg (s := ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) (fun p _ => hq p) p
      positivity
    rw [Real.norm_eq_abs]
    simp only [hP, hF, formProduct, Pi.add_apply, Pi.sub_apply, e₁, e₂, e₃, e₄, e₅,
      normalDeriv_apply, reCLM_apply, imCLM_apply, one_re, one_im, I_re, I_im, zero_re, zero_im,
      zero_mul, one_mul, zero_add]
    by_cases hp : p.1 ∈ Prod.fst '' tsupport θ
    swap
    · have h1 := h0 hp
      have h2 := h0 (p := (p.1, 0)) hp
      simpa [h1, h2] using hr
    rcases lt_or_ge δ ‖p.2‖ with h1 | h1
    · simpa [hτ.eq_zero h1] using hr
    rw [indicator_of_mem (show p ∈ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ) from ⟨hK1 hp, mem_univ _⟩)]
    have ht {x y : ℂ × ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x.2 = 0) : |τ p ![x, y]| ≤ Q p := by
      have h2 := hQ p x y
      rwa [h, hx, hy, mul_one, mul_one, (τ p).map_coord_zero (m := ![(0, 0), (0, y.2)]) 0 rfl,
        sub_zero] at h2
    have hd {v x y : ℂ × ℂ} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
        |fderiv ℝ θ p v ![x, y]| ≤ M := by
      have h2 := abs_twoForm_le (fderiv ℝ θ p v) x y
      have h3 := (fderiv ℝ θ p).le_of_opNorm_le (hM1 p) v
      rw [hx, hy, mul_one, mul_one] at h2
      rw [hv, mul_one] at h3
      exact h2.trans h3
    have h2 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
    have h3 : ‖p - (p.1, 0)‖ ≤ δ := by simpa [h2] using h1
    have hd' {v x y : ℂ × ℂ} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
        |fderiv ℝ θ p v ![x, y] - fderiv ℝ θ (p.1, 0) v ![x, y]| ≤ M * δ := by
      have h4 := abs_twoForm_le (fderiv ℝ θ p v - fderiv ℝ θ (p.1, 0) v) x y
      have h5 := (fderiv ℝ θ p - fderiv ℝ θ (p.1, 0)).le_of_opNorm_le (hM2 p (p.1, 0)).1 v
      rw [hx, hy, mul_one, mul_one] at h4
      rw [hv, mul_one] at h5
      exact h4.trans (h5.trans (by gcongr))
    have h4 : |θ p ![(1, 0), (I, 0)] - θ (p.1, 0) ![(1, 0), (I, 0)] -
        fderiv ℝ θ (p.1, 0) (0, p.2) ![(1, 0), (I, 0)]| ≤ M * δ ^ 2 := by
      have h5 := abs_twoForm_le (θ p - θ (p.1, 0) - fderiv ℝ θ (p.1, 0) (0, p.2)) (1, 0) (I, 0)
      have h6 := (hM2 p (p.1, 0)).2
      rw [h2] at h6
      refine h5.trans ?_
      simp only [Prod.norm_mk, norm_one, norm_zero, norm_I]
      norm_num
      exact h6.trans (by rw [← h2]; gcongr)
    have ha : |p.2.re| ≤ δ := (abs_re_le_norm _).trans h1
    have hb : |p.2.im| ≤ δ := (abs_im_le_norm _).trans h1
    have hm {s d t B C : ℝ} (hs : |s| ≤ δ) (hd : |d| ≤ B) (ht : |t| ≤ C) :
        |s * d * t| ≤ δ * B * C := by
      have := (abs_nonneg _).trans hd
      rw [abs_mul, abs_mul]
      gcongr
    have n1 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp
    have n2 : ‖((I, 0) : ℂ × ℂ)‖ = 1 := by simp
    have n3 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp
    have n4 : ‖((0, I) : ℂ × ℂ)‖ = 1 := by simp
    have h5 : |τ p ![(0, 1), (0, I)]| ≤ ‖τ p‖ := by
      simpa [n3, n4] using abs_twoForm_le (τ p) (0, 1) (0, I)
    have h6 : |(θ p ![(1, 0), (I, 0)] - θ (p.1, 0) ![(1, 0), (I, 0)] -
        fderiv ℝ θ (p.1, 0) (0, p.2) ![(1, 0), (I, 0)]) * τ p ![(0, 1), (0, I)]| ≤
          M * δ ^ 2 * ‖τ p‖ := by
      rw [abs_mul]
      gcongr
    have t1 := abs_le.1 (hm ha (hd' n1 n2 n3) h5)
    have t2 := abs_le.1 (hm hb (hd' n1 n2 n4) h5)
    have t3 := abs_le.1 (hm ha (hd' n2 n1 n3) h5)
    have t4 := abs_le.1 (hm hb (hd' n2 n1 n4) h5)
    have u1 := abs_le.1 (hm ha (hd n3 n2 n3) (ht n1 n4 rfl))
    have u2 := abs_le.1 (hm hb (hd n3 n2 n4) (ht n1 n4 rfl))
    have u3 := abs_le.1 (hm ha (hd n4 n2 n3) (ht n1 n3 rfl))
    have u4 := abs_le.1 (hm hb (hd n4 n2 n4) (ht n1 n3 rfl))
    have u5 := abs_le.1 (hm ha (hd n3 n1 n3) (ht n2 n4 rfl))
    have u6 := abs_le.1 (hm hb (hd n3 n1 n4) (ht n2 n4 rfl))
    have u7 := abs_le.1 (hm ha (hd n4 n1 n3) (ht n2 n3 rfl))
    have u8 := abs_le.1 (hm hb (hd n4 n1 n4) (ht n2 n3 rfl))
    have u9 := abs_le.1 (hm ha (hd n1 n3 n4) (ht n2 n3 rfl))
    have v1 := abs_le.1 (hm ha (hd n2 n3 n4) (ht n1 n3 rfl))
    have v2 := abs_le.1 (hm ha (hd n3 n3 n4) (ht n1 n2 rfl))
    have h7 : 0 ≤ δ ^ 2 * M * ‖τ p‖ := by positivity
    rw [abs_le] at h6 ⊢
    constructor <;> linarith
  have hQm : MeasurableSet (ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) := measurableSet_ball.prod .univ
  have e : ∫ p, (P p - F p + (S₁ + S₂ - S₃ - S₄ - S₅) p) = (∫ p, P p) - ∫ p, F p := by
    refine (integral_add (hPi.sub hFi) hSi).trans ?_
    rw [hS0, add_zero]
    exact integral_sub hPi hFi
  have hn : Integrable fun p => δ ^ 2 * ‖τ p‖ := hτi.norm.const_mul _
  have hq : Integrable fun p => δ * (ball 0 1 ×ˢ univ).indicator Q p :=
    ((integrable_indicator_iff hQm).2 hQi).const_mul _
  rw [← e]
  refine (norm_integral_le_of_norm_le ((hn.add hq).const_mul _) (.of_forall hb)).trans_eq ?_
  rw [integral_const_mul, integral_add' hn hq, integral_const_mul, integral_const_mul,
    integral_indicator hQm]

/-- Functions on the axis against a form that vanishes far away in the fibres. -/
theorem _root_.EmbeddedContact.IsStripForm.integral_fst_mul_eq
    {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ} (hτ : IsStripForm τ r δ) {k : ℂ → ℝ}
    (hk : Continuous k) {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball 0 r)
    (h0 : ∀ ζ, ζ ∉ K → k ζ = 0) : ∫ p : ℂ × ℂ, k p.1 * τ p ![(0, 1), (0, I)] =
      (∫ ζ, k ζ) * ∫ z, τ (0, z) ![(0, 1), (0, I)] := by
  have h1 := hτ.integrable_mul_apply (g := fun p => k p.1) (by fun_prop) hK hKr
    (fun p hp => h0 _ hp) (0, 1) (0, I)
  rw [Measure.volume_eq_prod] at h1 ⊢
  rw [integral_prod _ h1, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  by_cases hζ : ζ ∈ K
  · rw [integral_const_mul, hτ.integral_fibre_eq (hKr hζ)]
  · simp [h0 _ hζ]

/-- **The variation of the zeros**: a two-form against that of the zeros near an axis. -/
theorem exists_abs_integral_formProduct_sub_le (K : ℝ)
    {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ ball 0 1) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r δ : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ),
      C ≤ r → C * δ ≤ 1 → 1 ≤ K * δ * √r → IsAlongAxis J K → IsNearAxis J K r δ w A →
      |(∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => windingForm w A p ![x, y]) -
        (∫ ζ : ℂ, θ (ζ, 0) ![(1, 0), (I, 0)]) -
          ∫ ζ : ℂ, extDeriv θ (ζ, 0) ![(0, zeroMoment w A ζ), (1, 0), (I, 0)]| ≤ η * δ := by
  obtain ⟨M, hM, h1⟩ := exists_abs_integral_sub_le hθ hc hs
  obtain ⟨C, hC, h2⟩ := exists_slope K
  set s₀ := min (1 / 8) (min C⁻¹ (η / (2 * M * C + 1))) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  refine ⟨(s₀ ^ 4)⁻¹, by positivity, fun J r δ w A _ hδ hKδ hJ hw => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), mul_one] at hδ
  have hr : 0 < √r := by
    by_contra! h
    rw [le_antisymm h (Real.sqrt_nonneg r), mul_zero] at hKδ
    linarith
  have hK := hw.isVortexSection.nonneg (Real.sqrt_pos.1 hr) (mem_ball_self two_pos)
  have hδ0 : 0 < δ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hK h) hr.le
    linarith
  have hσ4 : √(√δ) ^ 4 = δ := by
    rw [show √(√δ) ^ 4 = (√(√δ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hδ0.le]
  set σ := √(√δ)
  have hσ : 0 < σ := by positivity
  have hσs : σ ≤ s₀ := le_of_pow_le_pow_left₀ four_ne_zero hs₀0.le (hσ4.trans_le hδ)
  have hσ8 : σ ≤ 1 / 8 := hσs.trans (min_le_left _ _)
  have hσC : C * σ ≤ 1 := by
    rw [← le_inv_mul_iff₀ hC, mul_one]
    exact hσs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hση : (2 * M * C + 1) * σ ≤ η := by
    rw [← le_div_iff₀' (by positivity)]
    exact hσs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h : IsThinSheet J K r σ w A := ⟨hσ, by linarith, by rwa [hσ4], hJ, by rwa [hσ4]⟩
  obtain ⟨hT, hTi, hTn, Q, hQi, hQn, hQ⟩ := h2 h hσC
  have hδ1 : δ < 1 / 2 := by
    rw [← hσ4]
    exact (pow_le_pow_left₀ hσ.le hσ8 4).trans_lt (by norm_num)
  rw [hσ4] at hT
  have h3 := h1 hδ0.le hT hTi hQi hQ
  set T := (ball 0 2).indicator (windingForm w A) with hTw
  have hK : IsCompact (Prod.fst '' tsupport θ) := hc.isCompact.image continuous_fst
  have hK2 : Prod.fst '' tsupport θ ⊆ ball 0 2 := by
    rintro _ ⟨p, hp, rfl⟩
    exact ball_subset_ball one_le_two
      (mem_ball_zero_iff.2 ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 (hs hp))))
  have h0 {ζ : ℂ} (hζ : ζ ∉ Prod.fst '' tsupport θ) : θ (ζ, 0) = 0 ∧ normalDeriv θ ζ = 0 := by
    have h4 : ((ζ, 0) : ℂ × ℂ) ∉ tsupport θ := fun h => hζ ⟨_, h, rfl⟩
    refine ⟨image_eq_zero_of_notMem_tsupport h4, ContinuousLinearMap.ext fun z => ?_⟩
    simp [normalDeriv_apply, fderiv_of_notMem_tsupport ℝ h4]
  have hk : Continuous fun ζ : ℂ => θ (ζ, 0) ![(1, 0), (I, 0)] :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(1, 0), (I, 0)]).continuous.comp
      (hθ.continuous.comp (by fun_prop))
  have hL := continuous_normalDeriv (hθ.continuous_fderiv (by simp))
  -- the form of the zeros
  have e1 : ∫ p, formProduct (fun x y => θ p ![x, y]) (fun x y => T p ![x, y]) =
      ∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => windingForm w A p ![x, y] := by
    refine integral_congr_ae (.of_forall fun p => ?_)
    beta_reduce
    by_cases hp : p ∈ tsupport θ
    · rw [hTw, indicator_of_mem (ball_subset_ball one_le_two (hs hp))]
    · simp [image_eq_zero_of_notMem_tsupport hp, formProduct]
  -- the axis
  have e2 : ∫ z, T (0, z) ![(0, 1), (0, I)] = 1 := by
    rw [← hw.integral_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1)
      fun z hz => by
        rw [hT.eq_zero (p := (0, z)) (by
          rw [mem_ball_zero_iff, not_lt] at hz
          linarith)]
        rfl]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h4 : ((0 : ℂ), z) ∈ ball (0 : ℂ × ℂ) 2 :=
      mem_ball_zero_iff.2 (max_lt (by simp) ((mem_ball_zero_iff.1 hz).trans one_lt_two))
    simp only [hTw, indicator_of_mem h4]
  have e3 := hT.integral_fst_mul_eq hk hK hK2 fun ζ hζ => by rw [(h0 hζ).1]; rfl
  -- the first moment
  have e4 := hT.integral_clm_mul_eq hL hK hK2 fun ζ hζ => (h0 hζ).2
  have e5 : ∫ ζ, normalDeriv θ ζ (fibreMoment T ζ) =
      ∫ ζ : ℂ, extDeriv θ (ζ, 0) ![(0, zeroMoment w A ζ), (1, 0), (I, 0)] := by
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change normalDeriv θ ζ (fibreMoment T ζ) = normalDeriv θ ζ (zeroMoment w A ζ)
    by_cases hζ : ζ ∈ Prod.fst '' tsupport θ
    · rw [zeroMoment_eq (by linarith) hT (hK2 hζ)]
    · rw [(h0 hζ).2, zero_apply, zero_apply]
  have e6 : ∫ p : ℂ × ℂ, (θ (p.1, 0) ![(1, 0), (I, 0)] + normalDeriv θ p.1 p.2) *
      T p ![(0, 1), (0, I)] = (∫ ζ : ℂ, θ (ζ, 0) ![(1, 0), (I, 0)]) +
        ∫ ζ : ℂ, extDeriv θ (ζ, 0) ![(0, zeroMoment w A ζ), (1, 0), (I, 0)] := by
    rw [← e5, ← e4, ← mul_one (∫ ζ : ℂ, θ (ζ, 0) ![(1, 0), (I, 0)]), ← e2, ← e3]
    simp only [add_mul]
    exact integral_add (hT.integrable_mul_apply (g := fun p => θ (p.1, 0) ![(1, 0), (I, 0)])
      (hk.comp continuous_fst) hK hK2 (fun p hp => by rw [(h0 hp).1]; rfl) _ _)
      (hT.integrable_mul_apply (g := fun p => normalDeriv θ p.1 p.2)
        ((hL.comp continuous_fst).clm_apply continuous_snd) hK hK2
        (fun p hp => by rw [(h0 hp).2]; rfl) _ _)
  rw [e1, e6, ← sub_sub] at h3
  refine h3.trans ?_
  calc M * (δ ^ 2 * (∫ p, ‖T p‖) + δ * ∫ p in ball 0 1 ×ˢ univ, Q p) ≤
        M * (δ ^ 2 * C + δ * (C * σ ^ 2)) := by gcongr
    _ = M * C * (σ ^ 4 + σ ^ 2) * δ := by
      rw [hσ4]
      ring
    _ ≤ M * C * (σ + σ) * δ := by
      gcongr
      · exact pow_le_of_le_one hσ.le (by linarith) (by norm_num)
      · exact pow_le_of_le_one hσ.le (by linarith) (by norm_num)
    _ ≤ η * δ := by
      gcongr
      linarith

end SeibergWitten.VortexPosition
