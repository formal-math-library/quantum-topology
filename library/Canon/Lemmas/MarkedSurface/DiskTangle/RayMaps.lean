/-
Homeomorphisms of the plane that map rays to rays.
-/
import Canon.MarkedSurface.CurveDiagram

/-!
# Homeomorphisms of the plane that map rays to rays

A homeomorphism of the plane that commutes with the multiplication by nonnegative reals maps
every ray from the origin onto a ray from the origin, and a star onto a star
(`MarkedSurface.mem_star_image_iff`).  This file gives three such homeomorphisms, built from
rotations, linear shears `(x, y) ↦ (p * x + q * y, y)` and the folds
`(x, y) ↦ (x, k * y + l * |x|)`:

* `MarkedSurface.exists_homeomorph_rays_real` carries two given unit vectors to a positive and
  a negative real number, so that their rays become the two halves of the real axis;
* `MarkedSurface.exists_homeomorph_cone_of_sign` carries the upper or the lower half-plane onto
  the cone `|re z| ≤ im z`;
* `MarkedSurface.exists_homeomorph_rays_halfPlane` carries two given unit vectors of the open
  upper half-plane to the rays through `1 + i` and `-1 + i` and keeps imaginary parts, so that
  it restricts to the closed upper half-plane.

They normalise the directions of two arcs that leave a marked point of a surface as rays in a
chart.
-/

open Topology Metric Set

namespace MarkedSurface

/-- The map `(x, y) ↦ (x, k * y + l * |x|)` is a homeomorphism of the plane, for `k ≠ 0`. -/
theorem exists_homeomorph_shear_abs (k l : ℝ) (hk : k ≠ 0) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z, (F z).re = z.re ∧ (F z).im = k * z.im + l * |z.re| := by
  refine ⟨
    { toFun := fun z => ⟨z.re, k * z.im + l * |z.re|⟩
      invFun := fun z => ⟨z.re, k⁻¹ * (z.im - l * |z.re|)⟩
      left_inv := fun z => by
        apply Complex.ext
        · rfl
        · show k⁻¹ * (k * z.im + l * |z.re| - l * |z.re|) = z.im
          field_simp
          ring
      right_inv := fun z => by
        apply Complex.ext
        · rfl
        · show k * (k⁻¹ * (z.im - l * |z.re|)) + l * |z.re| = z.im
          field_simp
          ring
      continuous_toFun := by
        have : (fun z : ℂ => (⟨z.re, k * z.im + l * |z.re|⟩ : ℂ)) =
            fun z : ℂ => (z.re : ℂ) + ((k * z.im + l * |z.re| : ℝ) : ℂ) * Complex.I := by
          funext z
          apply Complex.ext <;> simp
        rw [this]
        fun_prop
      continuous_invFun := by
        have : (fun z : ℂ => (⟨z.re, k⁻¹ * (z.im - l * |z.re|)⟩ : ℂ)) =
            fun z : ℂ => (z.re : ℂ) + ((k⁻¹ * (z.im - l * |z.re|) : ℝ) : ℂ) * Complex.I := by
          funext z
          apply Complex.ext <;> simp
        rw [this]
        fun_prop }, fun z => ⟨rfl, rfl⟩⟩

/-- The closed upper (`s = 1`) or lower (`s = -1`) half-plane is carried onto the cone
`|re z| ≤ im z`, and `1`, `-1` to `1 + i`, `-1 + i`, by a homeomorphism of the plane that
commutes with the multiplication by nonnegative reals. -/
theorem exists_homeomorph_cone_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ (r : ℝ) (z : ℂ), 0 ≤ r → F (r * z) = r * F z) ∧
      F 1 = 1 + Complex.I ∧ F (-1) = -1 + Complex.I ∧
      ∀ z : ℂ, |(F z).re| ≤ (F z).im ↔ 0 ≤ s * z.im := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨F, hF⟩ := exists_homeomorph_shear_abs s 1 hs0
  refine ⟨F, fun r z hr => ?_, ?_, ?_, fun z => ?_⟩
  · apply Complex.ext
    · rw [(hF _).1, Complex.re_ofReal_mul, Complex.re_ofReal_mul, (hF z).1]
    · rw [(hF _).2, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        (hF z).2, abs_mul, abs_of_nonneg hr]
      ring
  · apply Complex.ext
    · rw [(hF _).1]
      simp
    · rw [(hF _).2]
      simp
  · apply Complex.ext
    · rw [(hF _).1]
      simp
    · rw [(hF _).2]
      simp
  · rw [(hF z).1, (hF z).2]
    constructor <;> intro h <;> linarith

/-- Two different unit vectors are carried to a positive and a negative real number by a
homeomorphism of the plane that commutes with the multiplication by nonnegative reals. -/
theorem exists_homeomorph_rays_real {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ (r : ℝ) (z : ℂ), 0 ≤ r → Φ (r * z) = r * Φ z) ∧
      ∃ c : ℝ, 0 < c ∧ Φ u = c ∧ Φ v = -c := by
  have hd : u - v ≠ 0 := sub_ne_zero.2 huv
  have hn : 0 < ‖u - v‖ := norm_pos_iff.2 hd
  -- the rotation that makes `u - v` a positive real number
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m = (starRingEnd ℂ) (u - v) / (‖u - v‖ : ℂ) := ⟨_, rfl⟩
  have hmn : ‖m‖ = 1 := by
    rw [hm, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hn.le,
      div_self hn.ne']
  have hm0 : m ≠ 0 := fun h => by
    rw [h, norm_zero] at hmn
    exact zero_ne_one hmn
  have hsub : m * u - m * v = (‖u - v‖ : ℂ) := by
    rw [← mul_sub, hm, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff
      (Complex.ofReal_ne_zero.2 hn.ne')]
    ring
  have hpn : ‖m * u‖ = 1 := by rw [norm_mul, hmn, hu, mul_one]
  have hqn : ‖m * v‖ = 1 := by rw [norm_mul, hmn, hv, mul_one]
  have him : (m * u).im = (m * v).im := by
    have h1 := congrArg Complex.im hsub
    rw [Complex.sub_im, Complex.ofReal_im] at h1
    linarith
  have hre : (m * u).re - (m * v).re = ‖u - v‖ := by
    have h1 := congrArg Complex.re hsub
    rwa [Complex.sub_re, Complex.ofReal_re] at h1
  have hsq : (m * u).re ^ 2 = (m * v).re ^ 2 := by
    have h1 := Complex.sq_norm (m * u)
    have h2 := Complex.sq_norm (m * v)
    rw [hpn, Complex.normSq_apply, him] at h1
    rw [hqn, Complex.normSq_apply] at h2
    rw [sq, sq]
    linarith
  have hsum : (m * u).re + (m * v).re = 0 := by
    have h1 : ((m * u).re - (m * v).re) * ((m * u).re + (m * v).re) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [hre] at h2
      exact absurd h2 hn.ne'
    · exact h2
  have hc : 0 < (m * u).re := by linarith
  -- the shear that moves the two images to the real axis
  obtain ⟨F, hF⟩ := exists_homeomorph_shear_abs 1 (-((m * u).im / (m * u).re)) one_ne_zero
  refine ⟨(Homeomorph.mulLeft₀ m hm0).trans F, fun r z hr => ?_, (m * u).re, hc, ?_, ?_⟩
  · show F (m * (r * z)) = r * F (m * z)
    rw [mul_left_comm]
    apply Complex.ext
    · rw [(hF _).1, Complex.re_ofReal_mul, Complex.re_ofReal_mul, (hF _).1]
    · rw [(hF _).2, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        (hF _).2, abs_mul, abs_of_nonneg hr]
      ring
  · show F (m * u) = ((m * u).re : ℂ)
    apply Complex.ext
    · rw [(hF _).1, Complex.ofReal_re]
    · rw [(hF _).2, Complex.ofReal_im, abs_of_pos hc]
      field_simp
      ring
  · show F (m * v) = -((m * u).re : ℂ)
    have hvre : (m * v).re = -(m * u).re := by linarith
    apply Complex.ext
    · rw [(hF _).1, Complex.neg_re, Complex.ofReal_re, hvre]
    · rw [(hF _).2, Complex.neg_im, Complex.ofReal_im, hvre, abs_neg, abs_of_pos hc, ← him]
      field_simp
      ring

/-- Two different unit vectors of the open upper half-plane are carried to positive multiples
of `1 + i` and `-1 + i` by a homeomorphism of the plane that commutes with the multiplication
by nonnegative reals and keeps the imaginary part of every point. -/
theorem exists_homeomorph_rays_halfPlane {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hui : 0 < u.im) (hvi : 0 < v.im) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ (r : ℝ) (z : ℂ), 0 ≤ r → T (r * z) = r * T z) ∧ (∀ z, (T z).im = z.im) ∧
      T u = u.im * (1 + Complex.I) ∧ T v = v.im * (-1 + Complex.I) := by
  -- the two vectors are not parallel
  have hΔ : u.re * v.im - v.re * u.im ≠ 0 := by
    intro hΔ
    have h1 := Complex.sq_norm u
    have h2 := Complex.sq_norm v
    rw [hu, Complex.normSq_apply] at h1
    rw [hv, Complex.normSq_apply] at h2
    have h3 : u.im ^ 2 = v.im ^ 2 := by
      have h0 : (u.re * v.im) ^ 2 - (v.re * u.im) ^ 2 = 0 := by
        rw [sub_eq_zero.1 hΔ, sub_self]
      linear_combination (-v.im ^ 2) * h1 + u.im ^ 2 * h2 - h0
    have h4 : u.im = v.im := (sq_eq_sq₀ hui.le hvi.le).1 h3
    have h5 : u.re = v.re := by
      rw [h4] at hΔ
      have h6 : (u.re - v.re) * v.im = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · linarith
      · exact absurd h7 hvi.ne'
    exact huv (Complex.ext h5 h4)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * u.im * v.im / (u.re * v.im - v.re * u.im) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = -(u.re * v.im + v.re * u.im) / (u.re * v.im - v.re * u.im) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    rw [hp]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hui.ne') hvi.ne') hΔ
  have hpu : p * u.re + q * u.im = u.im := by
    rw [hp, hq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
    ring
  have hpv : p * v.re + q * v.im = -v.im := by
    rw [hp, hq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
    ring
  refine ⟨
    { toFun := fun z => ⟨p * z.re + q * z.im, z.im⟩
      invFun := fun z => ⟨p⁻¹ * (z.re - q * z.im), z.im⟩
      left_inv := fun z => by
        apply Complex.ext
        · show p⁻¹ * (p * z.re + q * z.im - q * z.im) = z.re
          field_simp
          ring
        · rfl
      right_inv := fun z => by
        apply Complex.ext
        · show p * (p⁻¹ * (z.re - q * z.im)) + q * z.im = z.re
          field_simp
          ring
        · rfl
      continuous_toFun := by
        have : (fun z : ℂ => (⟨p * z.re + q * z.im, z.im⟩ : ℂ)) =
            fun z : ℂ => ((p * z.re + q * z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
          funext z
          apply Complex.ext <;> simp
        rw [this]
        fun_prop
      continuous_invFun := by
        have : (fun z : ℂ => (⟨p⁻¹ * (z.re - q * z.im), z.im⟩ : ℂ)) =
            fun z : ℂ => ((p⁻¹ * (z.re - q * z.im) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
          funext z
          apply Complex.ext <;> simp
        rw [this]
        fun_prop }, fun r z _ => ?_, fun z => rfl, ?_, ?_⟩
  · apply Complex.ext
    · show p * (r * z).re + q * (r * z).im = (r * (⟨p * z.re + q * z.im, z.im⟩ : ℂ)).re
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
      ring
    · show (r * z).im = (r * (⟨p * z.re + q * z.im, z.im⟩ : ℂ)).im
      rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  · apply Complex.ext
    · show p * u.re + q * u.im = (u.im * (1 + Complex.I)).re
      rw [hpu]
      simp
    · show u.im = (u.im * (1 + Complex.I)).im
      simp
  · apply Complex.ext
    · show p * v.re + q * v.im = (v.im * (-1 + Complex.I)).re
      rw [hpv]
      simp
    · show v.im = (v.im * (-1 + Complex.I)).im
      simp

/-- A homeomorphism of the plane that commutes with the multiplication by nonnegative reals
maps a star onto the star of the normalised images of its directions. -/
theorem mem_star_image_iff (Φ : ℂ ≃ₜ ℂ) (hΦ : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → Φ (r * z) = r * Φ z)
    (dirs : Finset ℂ) (z : ℂ) :
    Φ z ∈ star (dirs.image fun w => Φ w / (‖Φ w‖ : ℂ)) ↔ z ∈ star dirs := by
  have h0 : Φ 0 = 0 := by simpa using hΦ 0 0 le_rfl
  constructor
  · rintro ⟨w, hw, t, ht, hz⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨u, hu, t / ‖Φ u‖, div_nonneg ht (norm_nonneg _), Φ.injective ?_⟩
    rw [hΦ _ u (div_nonneg ht (norm_nonneg _)), hz]
    push_cast
    ring
  · rintro ⟨u, hu, t, ht, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ hu, t * ‖Φ u‖, mul_nonneg ht (norm_nonneg _), ?_⟩
    rw [hΦ t u ht]
    by_cases hu0 : Φ u = 0
    · rw [hu0]
      simp
    · have hn : (‖Φ u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
      push_cast
      field_simp

end MarkedSurface
