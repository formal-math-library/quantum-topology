/-
Vortices in a tube whose flow has a shear stay near the orbit.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearDecay
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Flow
import Canon.Lemmas.SeibergWitten.VortexLine.Slices

/-!
# Vortices stay near a hyperbolic orbit

Where the section of a solution is small it is small along the flow, up to a bounded distance. The
flow `c z̄` stretches one coordinate of the plane, and its inverse the other; so the places where
the section is small are near the orbit.

## Main definition

* `SeibergWitten.VortexLine.IsShearSolution`: solutions in a tube with a shear, with bounded energy.

## Main result

* `SeibergWitten.VortexLine.exists_forall_norm_le`: **the section is nearly parallel away from the
  orbit.**
-/

open Complex Set Filter Metric MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- A bounded function which can be increased where it is large is not large. -/
theorem le_of_forall_exists_add_one_le {X : Type*} {S : Set X} {f : X → ℝ} {B C : ℝ}
    (hB : ∀ x ∈ S, f x ≤ B) (h : ∀ x ∈ S, C < f x → ∃ y ∈ S, f x + 1 ≤ f y) {x : X} (hx : x ∈ S) :
    f x ≤ C := by
  by_contra! hC
  have h1 (n : ℕ) : ∃ y ∈ S, f x + n ≤ f y := by
    induction n with
    | zero => exact ⟨x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, h2⟩ := ih
      obtain ⟨w, hw, h3⟩ := h y hy (by linarith [n.cast_nonneg (α := ℝ)])
      exact ⟨w, hw, by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B - f x)
  obtain ⟨y, hy, h2⟩ := h1 n
  linarith [hB y hy]

theorem div_sq_le {K η ρ : ℝ} (hη : 0 < η) (hρ : 1 ≤ ρ) (h : K / η ≤ ρ) : K / ρ ^ 2 ≤ η := by
  rw [div_le_iff₀ hη] at h
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hρ two_ne_zero) hη.le)

variable {κ c : ℝ}

/-- Solutions in a tube of radius `2 r` with a shear, with bounded energy, and nearly parallel near
the boundary. -/
structure IsShearSolution (κ K E c ρ r : ℝ) (s : ℝ → ℂ → ℝ) (q α b : ℝ → ℂ → ℂ) : Prop where
  isTubeSolution : IsTubeSolution κ K ρ (2 * r) (fun _ => 0) (fun _ => c) s q α b
  energy_le (t : ℝ) (S : Set ℂ) (hS : MeasurableSet S) (hr : S ⊆ ball 0 (2 * r)) :
    ∫ z in S, κ * (1 - ‖α t z‖ ^ 2) ≤ E
  one_sub_le (t : ℝ) (z : ℂ) (hz : r ≤ ‖z‖) (hz' : ‖z‖ < 2 * r) : 1 - ‖α t z‖ ^ 2 ≤ K / ρ ^ 2

namespace IsShearSolution

variable {K E c ρ r : ℝ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ}
  (h : IsShearSolution κ K E c ρ r s q α b)
include h

theorem nonneg (hr : 0 < r) (hρ : 1 ≤ ρ) : 0 ≤ K := by
  have h1 := (norm_nonneg _).trans
    (h.isTubeSolution.norm_dbar_first_le 0 0 (by rw [norm_zero]; linarith))
  exact nonneg_of_mul_nonneg_left h1 (inv_pos.2 (one_pos.trans_le hρ))

/-- The section is not small near the boundary. -/
theorem norm_lt {a : ℝ} (ha : K / ρ ^ 2 < 1 - a ^ 2) {t : ℝ} {z : ℂ} (hz : ‖z‖ < 2 * r)
    (hα : ‖α t z‖ ≤ a) : ‖z‖ < r := by
  by_contra! h1
  have h2 := h.one_sub_le t z h1 hz
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hα 2
  linarith

/-- The slices are near vortices. -/
theorem isNearVortex (hκ : 0 < κ) (hr : 0 < r) (hρ : 1 ≤ ρ) (t : ℝ) {z : ℂ} (hz : ‖z‖ < r) {R : ℝ}
    (hR : R ≤ r) : IsNearVortex κ ((1 + κ) * (1 + K) ^ 2) ρ z R (q t) (α t) ∧
      ∫ w in ball z R, κ * (1 - ‖α t w‖ ^ 2) ≤ E := by
  have h1 : ball z R ⊆ ball 0 (2 * r) := fun w hw => by
    have h2 := norm_add_le (w - z) z
    rw [mem_ball, dist_eq_norm] at hw
    rw [sub_add_cancel] at h2
    rw [mem_ball_zero_iff]
    linarith
  exact ⟨h.isTubeSolution.isNearVortex hκ (h.nonneg hr hρ) hρ t h1,
    h.energy_le t _ measurableSet_ball h1⟩

end IsShearSolution

/-- Near a point where the section is not nearly parallel there is one where it is small. -/
theorem exists_forall_exists_half (hκ : 0 < κ) (K E : ℝ) {a : ℝ} (ha : a < 1) :
    ∃ R r₀ ρ₀ : ℝ, 0 < R ∧ ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ c s q α b,
      IsShearSolution κ K E c ρ r s q α b → ∀ t z, ‖z‖ < 2 * r → ‖α t z‖ ≤ a →
        ∃ w, ‖w‖ < 2 * r ∧ ‖w - z‖ < R ∧ ‖α t w‖ ≤ 1 / 2 := by
  obtain ⟨R, ρ₁, hR, hρ₁, hZ⟩ := exists_forall_exists_norm_le hκ ((1 + κ) * (1 + K) ^ 2) E ha
  refine ⟨R, R, max ρ₁ (max 1 (|K| / ((1 - a ^ 2) / 2))), hR,
    fun r ρ hr hρ c s q α b h t z hz hα => ?_⟩
  simp only [max_le_iff] at hρ
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hα
  have ha1 : 0 < 1 - a ^ 2 := sub_pos.2 (pow_lt_one₀ ha0 ha two_ne_zero)
  have hr0 := hR.trans_le hr
  have hρ1 := hρ.2.1
  have h1 : K / ρ ^ 2 < 1 - a ^ 2 := (div_sq_le (half_pos ha1) hρ1
    (abs_of_nonneg (h.nonneg hr0 hρ1) ▸ hρ.2.2)).trans_lt (half_lt_self ha1)
  have h2 := h.norm_lt h1 hz hα
  obtain ⟨h3, h4⟩ := h.isNearVortex hκ hr0 hρ1 t h2 hr
  obtain ⟨w, hw, hw'⟩ := hZ ρ hρ.1 z (q t) (α t) h3 h4 hα
  rw [mem_ball, dist_eq_norm] at hw
  refine ⟨w, ?_, hw, hw'⟩
  have h5 := norm_add_le (w - z) z
  rw [sub_add_cancel] at h5
  linarith

/-- Where the section is small, it is small at a nearby point a short time earlier or later. -/
theorem exists_forall_exists_flow (hκ : 0 < κ) (hc : 0 ≤ c) (K E : ℝ) :
    ∃ R τ₀ r₀ ρ₀ : ℝ, 0 < R ∧ 0 < τ₀ ∧ ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b,
      IsShearSolution κ K E c ρ r s q α b → ∀ t τ z, |τ| ≤ τ₀ → ‖z‖ < 2 * r → ‖α t z‖ ≤ 1 / 2 →
        ∃ w, ‖w‖ < 2 * r ∧ ‖w - shearFlow c τ z‖ < R ∧ ‖α (t + τ) w‖ ≤ 1 / 2 := by
  obtain ⟨R, r₀, ρ₀, hR, hZ⟩ := exists_forall_exists_half hκ K E (by norm_num : (3 / 4 : ℝ) < 1)
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  refine ⟨R, min (1 / (16 * (|K| + 1))) (Real.log (3 / 2) / (c + 1)), max r₀ 1,
    max ρ₀ (max 1 (|K| / (1 / 4))), hR, by positivity, fun r ρ hr hρ s q α b h t τ z hτ hz hα => ?_⟩
  simp only [max_le_iff] at hr hρ
  have hK := h.nonneg (one_pos.trans_le hr.2) hρ.2.1
  rw [abs_of_nonneg hK] at hτ hρ
  have hKρ := div_sq_le (by norm_num) hρ.2.1 hρ.2.2
  have h1 : 4 * K * |τ| ≤ 1 / 4 := by
    have h2 : |τ| ≤ 1 / (16 * (K + 1)) := hτ.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg τ]
  have h2 : Real.exp (c * |τ|) ≤ 3 / 2 := by
    have h3 : |τ| ≤ Real.log (3 / 2) / (c + 1) := hτ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    exact (Real.exp_le_exp.2 (by linarith [abs_nonneg τ])).trans_eq (Real.exp_log (by norm_num))
  have hz' : ‖z‖ < r := h.norm_lt (a := 1 / 2) (by linarith) hz hα
  have h3 : Real.exp (c * |τ|) * ‖z‖ < 2 * r := by nlinarith [norm_nonneg z]
  have h4 := (abs_le.1 (h.isTubeSolution.abs_norm_sq_sub_le hc (by linarith) h3 (t := t))).2
  refine hZ r ρ hr.1 hρ.1 c s q α b h (t + τ) _ ((norm_shearFlow_le hc τ z).trans_lt h3) ?_
  by_contra! h6
  nlinarith [norm_nonneg (α t z)]

/-- **The vortices stay near the orbit.** -/
theorem exists_forall_norm_le_of_half (hκ : 0 < κ) (hc : 0 < c) (K E : ℝ) :
    ∃ C r₀ ρ₀ : ℝ, ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b, IsShearSolution κ K E c ρ r s q α b →
      ∀ t z, ‖z‖ < 2 * r → ‖α t z‖ ≤ 1 / 2 → ‖z‖ ≤ C := by
  obtain ⟨R, τ₀, r₀, ρ₀, hR, hτ₀, h⟩ := exists_forall_exists_flow hκ hc.le K E
  set δ := Real.exp (c * τ₀) - 1
  have hδ : 0 < δ := by
    have h1 := Real.add_one_lt_exp (mul_pos hc hτ₀).ne'
    have h2 := mul_pos hc hτ₀
    linarith
  refine ⟨2 * ((R + 1) / δ), r₀, ρ₀, fun r ρ hr hρ s q α b hs t z hz hz' => ?_⟩
  have key (f : ℂ → ℝ) (τ : ℝ) (hτ : |τ| = τ₀) (hf : ∀ z, f z ≤ ‖z‖)
      (hf' : ∀ z w, f z - ‖w - z‖ ≤ f w) (hfτ : ∀ z, f (shearFlow c τ z) = (δ + 1) * f z) :
      f z ≤ (R + 1) / δ := by
    refine le_of_forall_exists_add_one_le (S := {p : ℝ × ℂ | ‖p.2‖ < 2 * r ∧ ‖α p.1 p.2‖ ≤ 1 / 2})
      (f := fun p => f p.2) (B := 2 * r) (x := (t, z)) (fun p hp => (hf p.2).trans hp.1.le)
      (fun p hp hC => ?_) ⟨hz, hz'⟩
    obtain ⟨w, hw, hw', hw''⟩ := h r ρ hr hρ s q α b hs p.1 τ p.2 hτ.le hp.1 hp.2
    refine ⟨(p.1 + τ, w), ⟨hw, hw''⟩, ?_⟩
    have h1 := hf' (shearFlow c τ p.2) w
    rw [hfτ] at h1
    rw [div_lt_iff₀ hδ] at hC
    linarith
  have h1 := key (fun z => |z.re|) τ₀ (abs_of_pos hτ₀) abs_re_le_norm (fun z w => by
    have h2 := abs_re_le_norm (w - z)
    have h3 := abs_sub_abs_le_abs_sub z.re w.re
    rw [sub_re, abs_sub_comm] at h2
    linarith) fun z => by
      rw [re_shearFlow, abs_mul, Real.abs_exp]
      ring
  have h2 := key (fun z => |z.im|) (-τ₀) (by rw [abs_neg, abs_of_pos hτ₀]) abs_im_le_norm
    (fun z w => by
      have h2 := abs_im_le_norm (w - z)
      have h3 := abs_sub_abs_le_abs_sub z.im w.im
      rw [sub_im, abs_sub_comm] at h2
      linarith) fun z => by
      rw [im_shearFlow, abs_mul, Real.abs_exp, mul_neg, neg_neg]
      ring
  linarith [norm_le_abs_re_add_abs_im z]

/-- **The section is nearly parallel away from the orbit.** -/
theorem exists_forall_norm_le (hκ : 0 < κ) (hc : 0 < c) (K E : ℝ) {a : ℝ} (ha : a < 1) :
    ∃ C r₀ ρ₀ : ℝ, ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b, IsShearSolution κ K E c ρ r s q α b →
      ∀ t z, ‖z‖ < 2 * r → ‖α t z‖ ≤ a → ‖z‖ ≤ C := by
  obtain ⟨C, r₀, ρ₀, h⟩ := exists_forall_norm_le_of_half hκ hc K E
  obtain ⟨R, r₁, ρ₁, -, hZ⟩ := exists_forall_exists_half hκ K E ha
  refine ⟨C + R, max r₀ r₁, max ρ₀ ρ₁, fun r ρ hr hρ s q α b hs t z hz hα => ?_⟩
  rw [max_le_iff] at hr hρ
  obtain ⟨w, hw, hw', hw''⟩ := hZ r ρ hr.2 hρ.2 c s q α b hs t z hz hα
  have h1 := h r ρ hr.1 hρ.1 s q α b hs t w hw hw''
  have h2 := norm_sub_norm_le z w
  rw [norm_sub_rev] at h2
  linarith

end SeibergWitten.VortexLine
