/-
Bounds for the curvature of a solution for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Excess

/-!
# The curvature for a moving field

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. If the spinor is bounded and the anti-self-dual part of the curvature is at most
a multiple of `r`, then so is the whole curvature, and its divergence is at most a multiple of
`r (1 + |∇ φ|)`.

## Main definitions

* `SeibergWitten.MovingPath.IsSizedAt`: solutions of bounded size.

## Main results

* `SeibergWitten.MovingPath.exists_curvature_bounds`: the bounds.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Near the time `t` and the point `y` the path `z` solves the equations with the perturbation
`r l v`. There the number `D` bounds the field and the spinor, and `D r` the anti-self-dual part of
the curvature. -/
structure IsSizedAt (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (D : ℝ) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (r : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop extends
    IsFieldAt e D l v t y, IsPathAt he u l v r z t y where
  norm_sq_le : ‖(z t).2 y‖ ^ 2 ≤ D
  norm_antiSelfDual_le : ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤ D * r

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r D : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}

/-- The components of the curvature. -/
theorem IsSizedAt.abs_curvature_le (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : IsSizedAt he u D l v r z t y) (hr : 0 ≤ r) (k : Fin 3) :
    |deriv (fun s => (z s).1 y k) t| ≤ 2 * D * r ∧
      |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ 2 * D * r := by
  have h1 := (abs_apply_le_norm_imQ _ k).trans h.norm_antiSelfDual_le
  have h2 := h.deriv_form.self_of_nhds k
  have h3 := (abs_spinorVector_le (hn y) ((z t).2 y) k).trans h.norm_sq_le
  have h4 : |l t y * v t y k| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (abs_apply_le_one h.eventually_dotProduct_self.self_of_nhds k)).trans
        ((norm_le_derivSize 3 l t y).trans h.derivSize_length_le)
  have h5 : |r * (spinorVector (direction he u y) ((z t).2 y) k - l t y * v t y k)| ≤
      2 * D * r := by
    rw [abs_mul, abs_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hr
  rw [antiSelfDual] at h1
  have h6 : deriv (fun s => (z s).1 y k) t + MonopoleFloer.starCurvature he u (z t).1 y k =
      r * (spinorVector (direction he u y) ((z t).2 y) k - l t y * v t y k) := by
    rw [h2]
    ring
  rw [← h6] at h5
  have h7 := abs_le.1 h1
  have h8 := abs_le.1 h5
  have h9 : 0 ≤ D * r := (abs_nonneg _).trans h1
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The bounds of the curvature of a solution and of its divergence.** -/
theorem exists_curvature_bounds (D : ℝ) : ∃ K, 0 ≤ K ∧ ∀ l v r z t y, 1 ≤ r →
    IsSizedAt he u D l v r z t y →
      (∀ i j, |pathCurvature he u (fun t => (z t).1) i j t y| ≤ K * r) ∧
      ∀ j, |∑ i, pathDeriv e i (pathCurvature he u (fun t => (z t).1) i j) t y| ≤
        K * r * (1 + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) := by
  obtain ⟨W, hW, hlv⟩ := exists_derivSize_mul_le he D
  obtain ⟨P, hP, hcurl⟩ := exists_derivSize_pathCurl_le he 0
  obtain ⟨C, hC, hc⟩ := exists_norm_le_of_continuous fun p : Fin 3 × Fin 3 × Fin 3 =>
    (contMDiff_structureFunction he p.1 p.2.1 p.2.2).continuous
  obtain ⟨B, hB, hb⟩ := exists_norm_le_of_continuous
    fun i => (contMDiff_frameDivergence he i).continuous
  refine ⟨2 * |D| + 2 * (1 + |D|) + P * W + 6 * (B + C) * |D|, by positivity,
    fun l v r z t y hr hz => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hD : D ≤ |D| := le_abs_self D
  have h1 (k : Fin 3) := hz.abs_curvature_le hn hr0 k
  have h2 : 2 * D * r ≤ (2 * |D|) * r := by gcongr
  have h3 : 0 ≤ (2 * (1 + |D|) + P * W + 6 * (B + C) * |D|) * r := by positivity
  have h4 (k : Fin 3) : |deriv (fun s => (z s).1 y k) t| ≤
      (2 * |D| + 2 * (1 + |D|) + P * W + 6 * (B + C) * |D|) * r := by linarith [(h1 k).1]
  have h5 (k : Fin 3) : |MonopoleFloer.starCurvature he u (z t).1 y k| ≤
      (2 * |D| + 2 * (1 + |D|) + P * W + 6 * (B + C) * |D|) * r := by linarith [(h1 k).2]
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rw [pathCurvature_self, abs_zero]
      positivity
    · exact h4 j
    · rw [pathCurvature_swap, abs_neg]
      exact h4 i
    · rcases eq_or_exists_eq_add i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · rw [pathCurvature_self, abs_zero]
        positivity
      · exact h5 k
      · rw [pathCurvature_swap, abs_neg]
        exact h5 k
  · set f : ℝ → Y → Fin 3 → ℝ := fun t y k => deriv (fun s => (z s).1 y k) t +
      MonopoleFloer.starCurvature he u (z t).1 y k
    have hf : IsSmoothFunctionFamily f := contMDiff_pi_space.2 fun k =>
      (isSmoothFunctionFamily_apply ha k).deriv.add
        (isSmoothFunctionFamily_starCurvature hdir ha k)
    have heq (t : ℝ) (y : Y) (k : Fin 3) : deriv (fun s => (z s).1 y k) t =
        f t y k - MonopoleFloer.starCurvature he u (z t).1 y k := (add_sub_cancel_right _ _).symm
    obtain ⟨b1, b2⟩ := antiSelfDual_bianchi (he := he) (u := u) hdir hn ha t y
    obtain ⟨s1, s2⟩ := antiSelfDual_system hdir hn hz.smooth_length hz.smooth_direction
      hz.toIsPathAt
    have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
      (f := fun t => (z t).2) t y
    have hlw : IsSmoothFunctionFamily fun t y i => l t y * v t y i := contMDiff_pi_space.2
      fun k => hz.smooth_length.smul (isSmoothFunctionFamily_apply hz.smooth_direction k)
    obtain ⟨c1, c2⟩ := hcurl _ hlw t y
    have c3 : P * derivSize e (0 + 1) (fun t y i => l t y * v t y i) t y ≤ P * W :=
      mul_le_mul_of_nonneg_left ((derivSize_mono one_le_two _ t y).trans
        (hlv l v t y hz.toIsFieldAt)) hP
    have hp (i : Option (Fin 3)) : |phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) i t y| ≤
        (1 + |D|) * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_imQ (hn y), mul_one, mul_comm]
      refine mul_le_mul ?_ (norm_covariantPath_le i t y) (norm_nonneg _) (by positivity)
      nlinarith [hz.norm_sq_le, norm_nonneg ((z t).2 y)]
    set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
    have hs (g h : Fin 3 → ℝ) {x w : ℝ} (hx : 0 ≤ x) (hg : ∀ i, |g i| ≤ x) (hh : ∀ i, |h i| ≤ w) :
        |∑ i, g i * h i| ≤ 3 * (x * w) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (x * w) fun i _ => ?_).trans_eq (by simp))
      rw [abs_mul]
      exact mul_le_mul (hg i) (hh i) (abs_nonneg _) hx
    have h6 {p q : ℝ} (hp : |p| ≤ (1 + |D|) * G) (hq : |q| ≤ P * W) :
        |r * (2 * p - q)| ≤ r * (2 * ((1 + |D|) * G) + P * W) := by
      rw [abs_mul, abs_of_nonneg hr0]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ hq)) hr0
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left hp zero_le_two
    have h7 : r * (2 * ((1 + |D|) * G) + P * W) + 3 * ((B + C) * (2 * |D| * r)) ≤
        (2 * |D| + 2 * (1 + |D|) + P * W + 6 * (B + C) * |D|) * r * (1 + G) := by
      have e1 : 0 ≤ (2 * |D| + 2 * (1 + |D|)) * r := by positivity
      have e2 : 0 ≤ (2 * |D| + P * W + 6 * (B + C) * |D|) * r * G := by positivity
      linarith
    have hBC : 0 ≤ B + C := by positivity
    cases j with
    | none =>
      have h8 : ∑ i, (frameDeriv e i (fun y => f t y i) y +
          frameDivergence he i y * MonopoleFloer.starCurvature he u (z t).1 y i) =
          -FrameHodge.codifferential he (fun i y => f t y i) y -
            ∑ i, frameDivergence he i y * deriv (fun s => (z s).1 y i) t := by
        rw [FrameHodge.codifferential, neg_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [f]; ring
      rw [sum_pathDeriv_pathCurvature_none hdir ha hf heq hn, abs_neg, h8, ← b1, s1]
      refine ((abs_sub _ _).trans (add_le_add ?_ ?_)).trans h7
      · rw [abs_neg]
        exact h6 (hp none) ((norm_le_derivSize 0 _ t y).trans (c2.trans c3))
      · exact hs _ _ hBC (fun i => (hb i y).trans (by linarith)) fun i => (h1 i).1.trans h2
    | some k =>
      have h8 := (b2 k).symm.trans (s2 k)
      rw [pathCurl] at h8
      rw [sum_pathDeriv_pathCurvature_some hdir ha hf heq, h8]
      refine ((abs_sub _ _).trans (add_le_add (h6 (hp (some k)) ?_) ?_)).trans h7
      · exact (norm_le_derivSize 0 (fun t y => pathCurl he (fun t y i => l t y * v t y i) t y k)
          t y).trans ((c1 k).trans c3)
      · exact hs _ _ hBC (fun i => (hc (k + 1, k + 2, i) y).trans (by linarith))
          fun i => (h1 i).2.trans h2

end SeibergWitten.MovingPath
