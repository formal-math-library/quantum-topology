import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a surface that is nearly the vertical cylinder

Let a function on `ℂ × ℝ` vanish to first order along the unit circle of the horizontal plane, as
far as the horizontal directions go. Adding it to the distance from the axis, less one, gives an
equation of a surface through the circle; with the height scaled down, a small horizontal
displacement supported near the circle carries this surface to the vertical cylinder.

## Main results

* `Canon.Alexander.exists_diffeomorph_cylinder`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- A smooth field on the plane that is the unit radial vector away from the origin, of length at
most one. -/
lemma exists_radial_field : ∃ ν : ℂ → ℂ, ContDiff ℝ ∞ ν ∧ (∀ w, ‖ν w‖ ≤ 1) ∧
    ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ν w = ‖w‖⁻¹ • w := by
  refine ⟨fun w => (Real.smoothTransition (4 * ‖w‖ - 1) * ‖w‖⁻¹) • w,
    contDiff_iff_contDiffAt.2 fun w => ?_, fun w => ?_, fun w hw => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [mem_ball_zero_iff.1 hu]), zero_mul,
        zero_smul]
    · have hn : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) w := contDiffAt_norm ℝ hw
      exact (((Real.smoothTransition.contDiff.contDiffAt.comp w
        ((contDiffAt_const.mul hn).sub contDiffAt_const))).mul
        (hn.inv (norm_ne_zero_iff.2 hw))).smul contDiffAt_id
  · rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (by positivity)
      (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg w))
  · show (Real.smoothTransition (4 * ‖w‖ - 1) * ‖w‖⁻¹) • w = _
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- A function that vanishes on the unit circle of the plane to first order in the horizontal
directions is small over a thin band about the circle, with small horizontal derivatives. -/
lemma exists_band {E : ℂ × ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ w : ℂ, ‖w‖ = 1 → E (w, 0) = 0)
    (hd : ∀ w v : ℂ, ‖w‖ = 1 → fderiv ℝ E (w, 0) (v, 0) = 0) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ C, 0 < δ ∧ δ < ε ∧ δ ≤ 1 / 8 ∧ 0 ≤ C ∧ ∀ (w : ℂ) (s : ℝ), |‖w‖ - 1| ≤ δ → |s| ≤ δ →
      |E (w, s)| ≤ η * δ + C * |s| ∧
        ‖(fderiv ℝ E (w, s)).comp (.inl ℝ ℂ ℝ)‖ ≤ η ∧ ‖fderiv ℝ E (w, s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ × ℝ) 3).exists_bound_of_continuousOn
    (hE.continuous_fderiv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  -- the horizontal derivative of `E` is small near the circle
  set K : Set (ℂ × ℝ) := sphere 0 1 ×ˢ {0}
  set A : ℂ × ℝ → ℝ := fun p => ‖(fderiv ℝ E p).comp (.inl ℝ ℂ ℝ)‖
  have hA : Continuous A :=
    ((hE.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  have hK0 : K ⊆ A ⁻¹' Iio η := by
    rintro ⟨w, s⟩ ⟨hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have : (fderiv ℝ E (w, 0)).comp (.inl ℝ ℂ ℝ) = 0 :=
      ContinuousLinearMap.ext fun v => hd w v hw
    simp [A, this, hη]
  obtain ⟨δ₀, hδ₀, hδA⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    isCompact_singleton).exists_thickening_subset_open (isOpen_Iio.preimage hA) hK0
  set δ : ℝ := min (min (δ₀ / 2) (ε / 2)) (1 / 8)
  have hδ : 0 < δ := by positivity
  have hm₁ : δ ≤ min (δ₀ / 2) (ε / 2) := min_le_left _ _
  have hδε : δ < ε := by linarith [hm₁, min_le_right (δ₀ / 2) (ε / 2)]
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  have hδ₀' : δ < δ₀ := by linarith [hm₁, min_le_left (δ₀ / 2) (ε / 2)]
  refine ⟨δ, C, hδ, hδε, hδ8, hC0, fun w s hw hs => ?_⟩
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have hw0 : ‖w‖ ≠ 0 := by linarith
  set e : ℂ := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by simp [e, hw0]
  have hwe : ‖w - e‖ ≤ δ := by
    rw [show w - e = (‖w‖ - 1) • e by simp [e, sub_smul, hw0]]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    exact hw
  have hth : ∀ (u : ℂ) (σ : ℝ), ‖u - e‖ ≤ δ → |σ| ≤ δ → (u, σ) ∈ thickening δ₀ K := fun u σ hu hσ =>
    mem_thickening_iff.2 ⟨(e, 0), ⟨by simpa using he, rfl⟩, by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq, sub_zero]
      exact ⟨hu.trans_lt hδ₀', hσ.trans_lt hδ₀'⟩⟩
  have hin : ∀ σ, |σ| ≤ δ → ((w, σ) : ℂ × ℝ) ∈ closedBall (0 : ℂ × ℝ) 3 := fun σ hσ => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, le_of_lt (hδA (hth w s hwe hs)), hC _ (hin s hs)⟩
  have h1 : ‖E (w, 0) - E (e, 0)‖ ≤ η * ‖w - e‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun u => E (u, 0))
      (f' := fun u => (fderiv ℝ E (u, 0)).comp (.inl ℝ ℂ ℝ)) (fun u _ => ?_) (fun u hu => ?_)
      (convex_closedBall e δ) (mem_closedBall_self hδ.le)
      (by rwa [mem_closedBall, dist_eq_norm])
    · exact ((hE.differentiable (by simp) (u, 0)).hasFDerivAt.comp u
        (hasFDerivAt_prodMk_left u 0)).hasFDerivWithinAt
    · exact le_of_lt (hδA (hth u 0 (by rwa [mem_closedBall, dist_eq_norm] at hu)
        (by simp [hδ.le])))
  have h2 : ‖E (w, s) - E (w, 0)‖ ≤ C * ‖((w, s) : ℂ × ℝ) - (w, 0)‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun p _ => hE.differentiable (by simp) p) hC
      (convex_closedBall 0 3) (hin 0 (by simp [hδ.le])) (hin s hs)
  rw [h0 e he, sub_zero, Real.norm_eq_abs] at h1
  rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, Real.norm_eq_abs,
    max_eq_right (norm_nonneg _), Real.norm_eq_abs] at h2
  calc |E (w, s)| ≤ |E (w, 0)| + |E (w, s) - E (w, 0)| := by
        have := abs_add_le (E (w, 0)) (E (w, s) - E (w, 0))
        simpa using this
    _ ≤ η * δ + C * |s| := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hwe hη.le)) h2

/-- The derivative of a product of a height cut-off, a band cut-off, a function and a radial field
is bounded by those of the factors. -/
lemma norm_fderiv_displacement_le {β : ℂ → ℝ} {ξ : ℝ → ℝ} {F : ℂ × ℝ → ℝ} {ν : ℂ → ℂ}
    (hβ : Differentiable ℝ β) (hξ : Differentiable ℝ ξ) (hF : Differentiable ℝ F)
    (hν : Differentiable ℝ ν) {y : ℂ × ℝ} {a c e g m : ℝ} (hβ1 : |β y.1| ≤ 1)
    (ha : ‖fderiv ℝ β y.1‖ ≤ a) (hξ1 : |ξ y.2| ≤ 1) (hc : ‖fderiv ℝ ξ y.2‖ ≤ c)
    (he : |F y| ≤ e) (hg : ‖fderiv ℝ F y‖ ≤ g) (hν1 : ‖ν y.1‖ ≤ 1)
    (hm : ‖fderiv ℝ ν y.1‖ ≤ m) :
    ‖fderiv ℝ (fun z => ((β z.1 * ξ z.2 * F z) • ν z.1, (0 : ℝ))) y‖ ≤ g + e * (a + c + m) := by
  have hfst : ‖ContinuousLinearMap.fst ℝ ℂ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℂ ℝ
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℂ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℂ ℝ
  have hinl : ‖ContinuousLinearMap.inl ℝ ℂ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have h₁ := (hβ y.1).hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := y))
  have h₂ := (hξ y.2).hasFDerivAt.comp y (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := y))
  have h₃ := (hν y.1).hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := y))
  have h := (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt.comp y
    (((h₁.mul h₂).mul (hF y).hasFDerivAt).smul h₃)
  have hcomp : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (A : V →L[ℝ] W) (B : ℂ × ℝ →L[ℝ] V) {r : ℝ}, ‖A‖ ≤ r → ‖B‖ ≤ 1 →
      ‖A.comp B‖ ≤ r := fun A B r hA hB =>
    (A.opNorm_comp_le B).trans ((mul_le_of_le_one_right (norm_nonneg A) hB).trans hA)
  have e₁ := hcomp (fderiv ℝ β y.1) _ ha hfst
  have e₂ := hcomp (fderiv ℝ ξ y.2) _ hc hsnd
  have e₃ := hcomp (fderiv ℝ ν y.1) _ hm hfst
  rw [show (fun z : ℂ × ℝ => ((β z.1 * ξ z.2 * F z) • ν z.1, (0 : ℝ))) = _ from rfl]
  refine (le_of_eq (congrArg norm h.fderiv)).trans ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hinl).trans ?_)
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hp : |β y.1 * ξ y.2| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hβ1 (abs_nonneg _) hξ1
  refine (norm_add_le _ _).trans ?_
  simp only [Pi.mul_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs,
    ContinuousLinearMap.norm_smulRight_apply]
  have hval : |β y.1 * ξ y.2 * F y| ≤ e := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans he
  refine (add_le_add (mul_le_mul hval e₃ (norm_nonneg _) he0)
    (mul_le_of_le_one_right (norm_nonneg _) hν1)).trans ?_
  refine (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add ?_ ?_))).trans
    (show e * m + (g + e * (c + a)) ≤ _ by linarith)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans hg
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul he ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) he0
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hβ1).trans e₂
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hξ1).trans e₁

/-- With the height scaled down enough, a diffeomorphism that keeps heights, fixes the circle and
moves only points near the cylinder carries the surface `‖w‖ - 1 + E (w, t * h) = 0` onto the
cylinder `‖w‖ = 1` for `|h| ≤ 6`. -/
theorem exists_diffeomorph_cylinder {E : ℂ × ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ w : ℂ, ‖w‖ = 1 → E (w, 0) = 0)
    (hd : ∀ w v : ℂ, ‖w‖ = 1 → fderiv ℝ E (w, 0) (v, 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ δ < 1 / 4 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (∀ y, (H y).2 = y.2) ∧ (∀ y, δ ≤ |‖y.1‖ - 1| → H y = y) ∧
      (∀ w : ℂ, ‖w‖ = 1 → H (w, 0) = (w, 0)) ∧
      ∀ y, |‖y.1‖ - 1| < δ → |y.2| ≤ 6 →
        (‖(H y).1‖ = 1 ↔ ‖y.1‖ - 1 + E (y.1, t * y.2) = 0) := by
  obtain ⟨ν, hν, hν1, hνeq⟩ := exists_radial_field
  set b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hb
  set ξ : ContDiffBump (0 : ℝ) := ⟨6, 7, by norm_num, by norm_num⟩ with hξ
  have bound : ∀ f : ContDiffBump (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ s, ‖fderiv ℝ (f : ℝ → ℝ) s‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((f.contDiff (n := ⊤)).continuous_fderiv (by simp))
    exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
  obtain ⟨Cb, hCb0, hCb⟩ := bound b
  obtain ⟨Cξ, hCξ0, hCξ⟩ := bound ξ
  obtain ⟨Cν, hCν⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (hν.continuous_fderiv (by simp)).continuousOn
  have hCν0 : 0 ≤ Cν := (norm_nonneg _).trans (hCν 0 (mem_closedBall_self (by norm_num)))
  set η : ℝ := 1 / (16 * (Cb + Cξ + Cν + 2)) with hηdef
  have hη : 0 < η := by positivity
  have hηK : η * (Cb + Cξ + Cν + 2) = 1 / 16 := by rw [hηdef]; field_simp
  have hη16 : η ≤ 1 / 16 := by nlinarith
  obtain ⟨δ, C, hδ, hδε, hδ8, hC0, hband⟩ := exists_band hE h0 hd hη hε
  refine ⟨δ, hδ, hδε, by linarith, ?_⟩
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 7 * C * t ≤ η * δ ∧ C * t ≤ η ∧ 7 * t ≤ δ := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h : ∀ {c a : ℝ}, 0 < a → ∀ᶠ t in 𝓝 (0 : ℝ), c * t ≤ a := fun {c a} ha =>
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const
        ha).mono fun t ht => le_of_lt ht
    exact (h (by positivity)).and ((h hη).and (h hδ))
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ⟨ht1, ht2, ht3⟩ ht0
  have ht0' : (0 : ℝ) < t := ht0
  have hin : ∀ y : ℂ × ℝ, |‖y.1‖ - 1| ≤ δ → |y.2| ≤ 7 → |E (y.1, t * y.2)| ≤ 2 * η * δ ∧
      ‖(fderiv ℝ E (y.1, t * y.2)).comp (.inl ℝ ℂ ℝ)‖ ≤ η ∧
        ‖fderiv ℝ E (y.1, t * y.2)‖ ≤ C := fun y hw hh => by
    have hs : |t * y.2| ≤ 7 * t := by
      rw [abs_mul, abs_of_pos ht0']; nlinarith [abs_nonneg y.2]
    obtain ⟨h1, h2, h3⟩ := hband y.1 (t * y.2) hw (hs.trans ht3)
    exact ⟨h1.trans (by nlinarith), h2, h3⟩
  -- the displacement
  set β : ℂ → ℝ := fun w => b ((‖w‖ - 1) / δ)
  have hβb : ∀ w, |β w| ≤ 1 := fun w => abs_le.2 ⟨by linarith [b.nonneg (x := (‖w‖ - 1) / δ)],
    b.le_one⟩
  have hβout : ∀ w, δ ≤ |‖w‖ - 1| → β w = 0 := fun w hw => b.zero_of_le_dist (by
    rw [hb, dist_zero_right, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hδ.le]
    rwa [one_le_div hδ])
  have hβs : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
      refine hβout u ?_
      rw [abs_of_nonpos (by linarith [mem_ball_zero_iff.1 hu])]
      linarith [mem_ball_zero_iff.1 hu]
    · exact b.contDiff.contDiffAt.comp w
        (((contDiffAt_norm ℝ hw).sub contDiffAt_const).div_const δ)
  have hβd : ∀ w, ‖fderiv ℝ β w‖ ≤ Cb / δ := fun w => by
    have hlip : LipschitzWith ⟨Cb / δ, div_nonneg hCb0 hδ.le⟩ β := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (f := (b : ℝ → ℝ))
        (fun x _ => (b.contDiff (n := ⊤)).differentiable (by simp) x) (fun x _ => hCb x) convex_univ
        (mem_univ ((‖v‖ - 1) / δ)) (mem_univ ((‖u‖ - 1) / δ))
      rw [Real.dist_eq, dist_eq_norm]
      refine (h.trans (le_of_eq ?_)).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (div_nonneg hCb0 hδ.le))
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Real.norm_eq_abs,
        Real.norm_of_nonneg hδ.le]
      show _ = Cb / δ * _
      ring
    exact norm_fderiv_le_of_lipschitz ℝ hlip
  set ψ : ℂ × ℝ → ℝ := fun y => β y.1 * ξ y.2 * E (y.1, t * y.2)
  set X : ℂ × ℝ → ℂ × ℝ := fun y => (ψ y • ν y.1, 0)
  have hsc : ContDiff ℝ ∞ fun y : ℂ × ℝ => ((y.1, t * y.2) : ℂ × ℝ) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hψ : ContDiff ℝ ∞ ψ :=
    ((hβs.comp contDiff_fst).mul (ξ.contDiff.comp contDiff_snd)).mul (hE.comp hsc)
  have hX : ContDiff ℝ ∞ X := (hψ.smul (hν.comp contDiff_fst)).prodMk contDiff_const
  have hXd : ∀ y, ‖fderiv ℝ X y‖₊ ≤ 1 / 2 := fun y => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    by_cases hy : |‖y.1‖ - 1| ≤ δ ∧ |y.2| ≤ 7
    swap
    · have hz : X =ᶠ[𝓝 y] fun _ => 0 := by
        rcases not_and_or.1 hy with h | h
        · filter_upwards [(isOpen_lt continuous_const ((continuous_fst.norm.sub
            continuous_const).abs)).mem_nhds (not_le.1 h)] with z hz
          simp [X, ψ, hβout z.1 (le_of_lt hz)]
        · filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds
            (not_le.1 h)] with z hz
          have : ξ z.2 = 0 := ξ.zero_of_le_dist (by simpa [hξ] using le_of_lt hz)
          simp [X, ψ, this]
      simp [hz.fderiv_eq]
    obtain ⟨hyw, hyh⟩ := hy
    obtain ⟨hEv, hAv, hEd⟩ := hin y hyw hyh
    have hν2 : y.1 ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]; linarith [(abs_le.1 hyw).2]
    have hξ1 : |ξ y.2| ≤ 1 := abs_le.2 ⟨by linarith [ξ.nonneg (x := y.2)], ξ.le_one⟩
    have hEP : ‖fderiv ℝ (fun z : ℂ × ℝ => E (z.1, t * z.2)) y‖ ≤ 2 * η := by
      have hh := (hE.differentiable (by simp) (y.1, t * y.2)).hasFDerivAt.comp y
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).const_smul t))
      refine (le_of_eq (congrArg norm hh.fderiv)).trans
        (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
      have e : ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (t • ContinuousLinearMap.snd ℝ ℂ ℝ)) v =
          (v.1, 0) + (t * v.2) • ((0 : ℂ), (1 : ℝ)) := by simp
      simp only [ContinuousLinearMap.comp_apply, e, map_add, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs (t * v.2), abs_mul, abs_of_pos ht0', two_mul, add_mul]
      refine add_le_add ?_ ?_
      · exact (((fderiv ℝ E _).comp (.inl ℝ ℂ ℝ)).le_opNorm v.1).trans
          (mul_le_mul hAv (norm_fst_le v) (norm_nonneg _) hη.le)
      · have h1 : ‖fderiv ℝ E (y.1, t * y.2) ((0 : ℂ), (1 : ℝ))‖ ≤ C := by
          simpa [Prod.norm_def] using ((fderiv ℝ E (y.1, t * y.2)).le_opNorm
            ((0 : ℂ), (1 : ℝ))).trans (mul_le_mul_of_nonneg_right hEd (norm_nonneg _))
        calc t * |v.2| * _ ≤ t * ‖v‖ * C := by gcongr; exact norm_snd_le v
          _ = C * t * ‖v‖ := by ring
          _ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg _)
    refine (norm_fderiv_displacement_le (hβs.differentiable (by simp))
      ((ξ.contDiff (n := ⊤)).differentiable (by simp)) ((hE.comp hsc).differentiable (by simp))
      (hν.differentiable (by simp)) (hβb _) (hβd _) hξ1 (hCξ _) hEv hEP (hν1 _)
      (hCν _ hν2)).trans ?_
    push_cast
    have : δ * (Cb / δ) = Cb := mul_div_cancel₀ _ hδ.ne'
    nlinarith [mul_nonneg hη.le (add_nonneg hCξ0 hCν0)]
  obtain ⟨T, U, hT, hU, hUT, hTU, -, h1, -⟩ := exists_isotopy_of_small hX hXd
  let H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := ⟨⟨T 1, U 1, hUT 1, hTU 1⟩,
    (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  have hH : ∀ y, H y = y + X y := h1
  refine ⟨H, fun y => by simp [hH, X], fun y hy => by simp [hH, X, ψ, hβout y.1 hy],
    fun w hw => by simp [hH, X, ψ, h0 w hw], fun y hy hy6 => ?_⟩
  obtain ⟨hEv, -, -⟩ := hin y hy.le (by linarith)
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hξ6 : ξ y.2 = 1 := ξ.one_of_mem_closedBall (by simpa [hξ] using hy6)
  have hval : (H y).1 = (1 + β y.1 * E (y.1, t * y.2) / ‖y.1‖) • y.1 := by
    simp [hH, X, ψ, hξ6, hνeq y.1 (by linarith), add_smul, div_eq_mul_inv, mul_assoc]
  have hEd : |β y.1 * E (y.1, t * y.2)| ≤ 2 * η * δ := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hβb _)).trans hEv
  obtain ⟨hE1, hE2⟩ := abs_le.1 hEd
  have hηδ : 2 * η * δ ≤ δ / 8 := by nlinarith
  have hn : ‖(H y).1‖ = ‖y.1‖ + β y.1 * E (y.1, t * y.2) := by
    have hw : (0 : ℝ) < ‖y.1‖ := by linarith
    rw [hval, norm_smul, Real.norm_of_nonneg, add_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    rw [show (1 : ℝ) + β y.1 * E (y.1, t * y.2) / ‖y.1‖ =
      (‖y.1‖ + β y.1 * E (y.1, t * y.2)) / ‖y.1‖ by field_simp]
    exact div_nonneg (by linarith) hw.le
  rcases le_or_gt |‖y.1‖ - 1| (δ / 2) with hc | hc
  · have hβ1 : β y.1 = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hδ.le, hb]
      rw [div_le_iff₀ hδ]; linarith)
    rw [hn, hβ1, one_mul]
    constructor <;> intro h <;> linarith
  · obtain ⟨he1, he2⟩ := abs_le.1 hEv
    constructor <;> intro h
    · exfalso
      rcases lt_abs.1 hc with hc | hc <;> linarith
    · exfalso
      rcases lt_abs.1 hc with hc | hc <;> linarith

end Canon.Alexander

end
