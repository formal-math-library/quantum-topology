/-
Gauges in which a one-form has a small divergence.
-/
import Canon.Lemmas.Manifold.FrameHodge.Extension
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Gauges of small divergence

On a compact three-manifold with a frame every one-form `a` can be changed by the differential of a
small function so that its divergence is controlled by the bounds of `a` and of its exterior
derivative, without a bound of the derivatives of `a`.  The form is extended to a Euclidean space
around the manifold and smoothed there on a small scale `τ`.

## Main results

* `Manifold.FrameHodge.exists_codifferential_sub_le`: the gauge of scale `τ`.
-/

open Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace Manifold.FrameHodge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- The chain rule for the derivative along a vector field. -/
theorem frameDeriv_comp_fderiv {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Y → V} {y : Y}
    (hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) ι y) {g : V → F} (hg : DifferentiableAt ℝ g (ι y))
    (k : Fin 3) : frameDeriv e k (fun x => g (ι x)) y = fderiv ℝ g (ι y) (frameDeriv e k ι y) :=
  congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] F => L (e k y))
    ((hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt).comp y hι.hasMFDerivAt).mfderiv

/-- The divergence of the restriction of a one-form on a normed space is bounded by the form and its
first derivatives. -/
theorem exists_abs_codifferential_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {ι : Y → V} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ ι) :
    ∃ c : ℝ, 0 < c ∧ ∀ Γ : V → V →L[ℝ] ℝ, ContDiff ℝ ∞ Γ → ∀ y,
      |codifferential he (fun k x => Γ (ι x) (frameDeriv e k ι x)) y| ≤
        c * (‖Γ (ι y)‖ + ‖fderiv ℝ Γ (ι y)‖) := by
  let G (k : Fin 3) : Y → V := frameDeriv e k ι
  have hG (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (G k) :=
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hι
  have hGG (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (frameDeriv e k (G k)) :=
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) (hG k)
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y k => (G k y, frameDeriv e k (G k) y, frameDivergence he k y))
    (continuous_pi fun k => (hG k).continuous.prodMk ((hGG k).continuous.prodMk
      (continuous_frameDivergence he k))).continuousOn
  have hc' (y : Y) (k : Fin 3) : ‖G k y‖ ≤ |c| ∧ ‖frameDeriv e k (G k) y‖ ≤ |c| ∧
      |frameDivergence he k y| ≤ |c| := by
    have h1 := (norm_le_pi_norm (fun k => (G k y, frameDeriv e k (G k) y, frameDivergence he k y))
      k).trans ((hc y (mem_univ y)).trans (le_abs_self c))
    rw [norm_prod_le_iff, norm_prod_le_iff] at h1
    exact h1
  refine ⟨3 * (|c| + 2 * |c| ^ 2) + 1, by positivity, fun Γ hΓ y => ?_⟩
  have h1 (k : Fin 3) : frameDeriv e k (fun x => Γ (ι x) (G k x)) y =
      fderiv ℝ Γ (ι y) (G k y) (G k y) + Γ (ι y) (frameDeriv e k (G k) y) := by
    refine (frameDeriv_fun_bilin e k (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)) (F := fun x => Γ (ι x))
      ((hΓ.contMDiff.comp hι).mdifferentiableAt (by simp))
      ((hG k).mdifferentiableAt (by simp))).trans ?_
    rw [frameDeriv_comp_fderiv (hι.mdifferentiableAt (by simp)) (hΓ.differentiable (by simp) _)]
    rfl
  have h2 (k : Fin 3) : |frameDeriv e k (fun x => Γ (ι x) (G k x)) y +
      frameDivergence he k y * Γ (ι y) (G k y)| ≤
        (|c| + 2 * |c| ^ 2) * (‖Γ (ι y)‖ + ‖fderiv ℝ Γ (ι y)‖) := by
    obtain ⟨hc1, hc2, hc3⟩ := hc' y k
    have h3 : |fderiv ℝ Γ (ι y) (G k y) (G k y)| ≤ ‖fderiv ℝ Γ (ι y)‖ * |c| * |c| :=
      ((fderiv ℝ Γ (ι y)).le_opNorm₂ _ _).trans (by gcongr)
    have h4 : |Γ (ι y) (frameDeriv e k (G k) y)| ≤ ‖Γ (ι y)‖ * |c| :=
      (Γ (ι y)).le_opNorm_of_le hc2
    have h5 : |frameDivergence he k y * Γ (ι y) (G k y)| ≤ |c| * (‖Γ (ι y)‖ * |c|) := by
      rw [abs_mul]
      exact mul_le_mul hc3 ((Γ (ι y)).le_opNorm_of_le hc1) (abs_nonneg _) (abs_nonneg _)
    rw [h1]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4))
      h5).trans ?_)
    have h6 : 0 ≤ |c| * ‖fderiv ℝ Γ (ι y)‖ := by positivity
    have h7 : 0 ≤ |c| ^ 2 * ‖fderiv ℝ Γ (ι y)‖ := by positivity
    have h8 : 0 ≤ |c| ^ 2 * ‖Γ (ι y)‖ := by positivity
    nlinarith
  rw [codifferential, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h2 k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : 0 ≤ ‖Γ (ι y)‖ + ‖fderiv ℝ Γ (ι y)‖ := by positivity
  push_cast
  linarith

/-- **A gauge of small divergence.**  For every scale `τ ≤ 1` a one-form `a` is, up to the
differential of a function at most `C τ |a|`, a form whose divergence is at most
`C (|a| / τ + |da| + τ |∇ da|)`. -/
theorem exists_codifferential_sub_le [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Y → Fin 3 → ℝ) (τ A B D : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      0 < τ → τ ≤ 1 → (∀ y k, |a y k| ≤ A) →
      (∀ y k, |frameCurl he (fun l x => a x l) k y| ≤ B) →
      (∀ y i k, |frameDeriv e i (frameCurl he (fun l x => a x l) k) y| ≤ D) →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y, |f y| ≤ C * τ * A ∧
        |codifferential he (fun k x => a x k - frameDeriv e k f x) y| ≤
          C * (A / τ + B + τ * D) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, one_pos, fun a τ A B D _ _ _ _ _ _ => ⟨fun _ => 0, contMDiff_const, isEmptyElim⟩⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hιU, hrι⟩ := exists_smooth_retraction (n := 3) (M := Y)
  obtain ⟨δ, m, hδ, hm, hext⟩ := exists_oneForm_extension he hι hU hr hιU hrι
  obtain ⟨C₀, hC₀, hgauge⟩ := OneFormSmoothing.exists_gauge (V := EuclideanSpace ℝ (Fin N))
  obtain ⟨c, hc, hcod⟩ := exists_abs_codifferential_le he hι
  refine ⟨c * (m + 2 * C₀ * m / δ + δ * m) + δ * m, by positivity,
    fun a τ A B D ha hτ hτ1 hA hB hD => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA hY.some 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB hY.some 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD hY.some 0 0)
  obtain ⟨β, hβ, hβa, hβb⟩ := hext a ha
  obtain ⟨Λ, hΛ, hb⟩ := hgauge β hβ (τ * δ / 2) (by positivity)
  have hb (y : Y) := hb (ι y) (m * A) (m * B) (m * (B + D)) (by positivity) fun z hz => by
    have h1 : closedBall (ι y) (2 * (τ * δ / 2)) ⊆ closedBall (ι y) δ :=
      closedBall_subset_closedBall (by nlinarith)
    obtain ⟨h2, h3, h4⟩ := hβb A B D hA hB hD y z (h1 hz)
    exact ⟨h2, h3, fun z' hz' => h4 z' (h1 hz')⟩
  have hΓ : ContDiff ℝ ∞ fun z => β z + fderiv ℝ Λ z := hβ.add (hΛ.fderiv_right (by simp))
  refine ⟨fun y => -Λ (ι y), (hΛ.contMDiff.comp hι).neg, fun y => ⟨?_, ?_⟩⟩
  · rw [abs_neg]
    refine (hb y).1.trans ?_
    have h1 : 0 ≤ c * (m + 2 * C₀ * m / δ + δ * m) * (τ * A) := by positivity
    have h2 : 0 ≤ δ * m * (τ * A) := by positivity
    nlinarith
  · have h1 : (fun (k : Fin 3) x => a x k - frameDeriv e k (fun y => -Λ (ι y)) x) =
        fun k x => (β (ι x) + fderiv ℝ Λ (ι x)) (frameDeriv e k ι x) := by
      funext k x
      rw [add_apply, hβa, frameDeriv_comp_fderiv (g := fun z => -Λ z)
        (hι.mdifferentiableAt (by simp)) (hΛ.differentiable (by simp) _).neg, fderiv_fun_neg,
        neg_apply, sub_neg_eq_add]
    rw [h1]
    refine (hcod _ hΓ y).trans ?_
    have h2 := (hb y).2.1
    have h3 := (hb y).2.2
    have h4 : A ≤ A / τ := by
      rw [le_div_iff₀ hτ]
      exact mul_le_of_le_one_right hA0 hτ1
    have h5 : C₀ * (m * A) / (τ * δ / 2) = 2 * C₀ * m / δ * (A / τ) := by field_simp
    have h6 : τ * δ / 2 * (m * B) ≤ δ * m / 2 * B := by
      have : 0 ≤ δ * m * B := by positivity
      nlinarith
    have hP : 0 ≤ A / τ := by positivity
    have hR : 0 ≤ τ * D := by positivity
    have h7 : 0 ≤ 2 * C₀ * m / δ := by positivity
    have hδm : 0 ≤ δ * m := by positivity
    calc _ ≤ c * ((m + 2 * C₀ * m / δ + δ * m) * (A / τ + B + τ * D)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          nlinarith [mul_nonneg hm.le hB0, mul_nonneg hm.le hR, mul_nonneg h7 hB0,
            mul_nonneg h7 hR, mul_nonneg hδm hP, mul_nonneg hδm hB0, mul_nonneg hδm hR,
            mul_le_mul_of_nonneg_left h4 hm.le]
      _ ≤ _ := by
          have : 0 ≤ δ * m * (A / τ + B + τ * D) := by positivity
          nlinarith

end Manifold.FrameHodge

end
