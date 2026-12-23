/-
Round annuli about a centre as annuli of the oval chart.
-/
import Canon.Lemmas.Skein.TwoCentre.RoundRadii
import Canon.Lemmas.Skein.TwoCentre.RayPoints

/-!
# Round annuli about a centre in the oval chart

For `0 < r < f` the round disc of radius `r` about a centre `m + e f` is the region below a
curve `R = D s` of the oval chart of that centre (`Skein.TwoCentre.exists_roundRadius`).  The
radii of three concentric circles are ordered like the circles, so a round annulus about a
centre is an annulus of the oval chart, and the points of the chart above the curve of the
smallest circle are those outside that circle (`Skein.TwoCentre.exists_roundRadii`).
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.CircleBand Skein.PlanarAnnuli

/-- **Round annuli about a centre are annuli of the oval chart.**  For `0 < r₀ < r₁ < r₂ < f`
there are smooth radii `0 < D₀ < D₁ < D₂` of period one, with `D₂ ≤ r₂ (2 f + r₂)` and less than
`f ^ 2` at the angle of the cut, such that for each of the two centres `m + e f`: the points of
the oval chart above `D₀` are those further than `r₀` from the centre, and the annulus of the oval
chart between `D₁` and `D₂` is the round annulus between the radii `r₁` and `r₂` about the
centre. -/
theorem exists_roundRadii {f r₀ r₁ r₂ : ℝ} (h0 : 0 < r₀) (h01 : r₀ < r₁) (h12 : r₁ < r₂)
    (h2 : r₂ < f) (m : ℂ) :
    ∃ D₀ D₁ D₂ : ℝ → ℝ, ContDiff ℝ ∞ D₀ ∧ ContDiff ℝ ∞ D₁ ∧ ContDiff ℝ ∞ D₂ ∧
      (∀ s, D₀ (s + 1) = D₀ s) ∧ (∀ s, D₁ (s + 1) = D₁ s) ∧ (∀ s, D₂ (s + 1) = D₂ s) ∧
      (∀ s, 0 < D₀ s) ∧ (∀ s, D₀ s < D₁ s) ∧ (∀ s, D₁ s < D₂ s) ∧
      (∀ s, D₂ s ≤ r₂ * (2 * f + r₂)) ∧ (∀ s, curve s = -1 → D₂ s < f ^ 2) ∧
      ∀ e : ℝ, e ^ 2 = 1 →
        (∀ s R : ℝ, 0 < R → (curve s = -1 → R < f ^ 2) →
          (r₀ < ‖ovalChart m f e (s, R) - (m + e * f)‖ ↔ D₀ s < R)) ∧
        chartAnnulus (ovalChart m f e) D₁ D₂ =
          {z | r₁ ≤ ‖z - (m + e * f)‖ ∧ ‖z - (m + e * f)‖ ≤ r₂} := by
  have hf : 0 < f := by linarith
  have hr₁ : 0 < r₁ := h0.trans h01
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have he1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  obtain ⟨D₀, hD₀, hp₀, hpos₀, -, hiff₀⟩ := exists_roundRadius h0 (by linarith) m
  obtain ⟨D₁, hD₁, hp₁, hpos₁, hcut₁, hiff₁⟩ := exists_roundRadius hr₁ (by linarith) m
  obtain ⟨D₂, hD₂, hp₂, hpos₂, hcut₂, hiff₂⟩ := exists_roundRadius hr₂ h2 m
  -- on the curve of a circle the distance from the centre is the radius of the circle
  have hon₁ : ∀ s, ‖ovalChart m f 1 (s, D₁ s) - (m + ((1 : ℝ) : ℂ) * f)‖ = r₁ := fun s => by
    obtain ⟨a1, a2⟩ := hiff₁ 1 he1 s (D₁ s) (hpos₁ s) (hcut₁ s)
    exact le_antisymm (a1.2 le_rfl) (not_lt.1 fun h => lt_irrefl _ (a2.1 h))
  have hon₂ : ∀ s, ‖ovalChart m f 1 (s, D₂ s) - (m + ((1 : ℝ) : ℂ) * f)‖ = r₂ := fun s => by
    obtain ⟨a1, a2⟩ := hiff₂ 1 he1 s (D₂ s) (hpos₂ s) (hcut₂ s)
    exact le_antisymm (a1.2 le_rfl) (not_lt.1 fun h => lt_irrefl _ (a2.1 h))
  -- the curves are ordered like the circles
  have hlt₀₁ : ∀ s, D₀ s < D₁ s := fun s => by
    by_contra hcon
    have h := (hiff₀ 1 he1 s (D₁ s) (hpos₁ s) (hcut₁ s)).1.2 (not_lt.1 hcon)
    rw [hon₁ s] at h
    linarith
  have hlt₁₂ : ∀ s, D₁ s < D₂ s := fun s => by
    by_contra hcon
    have h := (hiff₁ 1 he1 s (D₂ s) (hpos₂ s) (hcut₂ s)).1.2 (not_lt.1 hcon)
    rw [hon₂ s] at h
    linarith
  refine ⟨D₀, D₁, D₂, hD₀, hD₁, hD₂, hp₀, hp₁, hp₂, hpos₀, hlt₀₁, hlt₁₂, fun s => ?_, hcut₂,
    fun e he => ⟨fun s R hR hcut => ?_, ?_⟩⟩
  · -- the product of the distances from the two centres is the radius of the chart
    have hsq := ovalChart_sub_sq m f he1 (s, D₂ s)
    have hprod := norm_sub_mul_norm_add hsq (norm_curve s) (hpos₂ s).le
    have hW : ‖ovalChart m f 1 (s, D₂ s) - m - f‖ = r₂ := by
      rw [← hon₂ s]
      congr 1
      push_cast
      ring
    have h1 : ‖ovalChart m f 1 (s, D₂ s) - m + f‖ ≤ r₂ + 2 * f := by
      have h3 : ovalChart m f 1 (s, D₂ s) - m + f =
          ovalChart m f 1 (s, D₂ s) - m - f + ((2 * f : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hW]
    rw [hW] at hprod
    calc D₂ s = r₂ * ‖ovalChart m f 1 (s, D₂ s) - m + f‖ := hprod.symm
      _ ≤ r₂ * (r₂ + 2 * f) := mul_le_mul_of_nonneg_left h1 hr₂.le
      _ = r₂ * (2 * f + r₂) := by ring
  · -- above the curve of the smallest circle
    rw [← not_le, ← not_le, (hiff₀ e he s R hR hcut).1]
  · -- the annulus
    ext z
    simp only [chartAnnulus, mem_ofPred_eq]
    constructor
    · rintro ⟨s, R, h1, h2', rfl⟩
      have hR : 0 < R := (hpos₁ s).trans_le h1
      have hcut : curve s = -1 → R < f ^ 2 := fun hc => h2'.trans_lt (hcut₂ s hc)
      exact ⟨not_lt.1 fun h => absurd ((hiff₁ e he s R hR hcut).2.1 h) (not_lt.2 h1),
        (hiff₂ e he s R hR hcut).1.2 h2'⟩
    · rintro ⟨hz1, hz2⟩
      have heC : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
      have hzW : z - (m + e * f) = z - m - e * f := by ring
      -- the point lies on the side of the centre
      have hre : 0 < e * (z - m).re := by
        have h1 : |(z - m - e * f).re| ≤ r₂ := by
          rw [← hzW]
          exact (Complex.abs_re_le_norm _).trans hz2
        have h3 : (z - m - e * f).re = (z - m).re - e * f := by
          simp [Complex.sub_re]
        rw [h3] at h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (he.trans he1.symm) with h | h
        · rw [h] at h1 ⊢
          linarith [(abs_le.1 h1).1]
        · rw [h] at h1 ⊢
          linarith [(abs_le.1 h1).2]
      -- and is not a centre
      have hne : (z - m) ^ 2 ≠ (f : ℂ) ^ 2 := by
        intro hsq
        have h1 : ((e : ℂ) * (z - m)) ^ 2 = (f : ℂ) ^ 2 := by rw [mul_pow, heC, one_mul, hsq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
        · have h3 : z - (m + e * f) = 0 := by
            have h4 : z - (m + e * f) = e * (e * (z - m) - f) := by
              linear_combination (-(z - m)) * heC
            rw [h4, h, sub_self, mul_zero]
          rw [h3, norm_zero] at hz1
          linarith
        · have h3 := congrArg Complex.re h
          rw [Complex.re_ofReal_mul, Complex.neg_re, Complex.ofReal_re] at h3
          linarith
      obtain ⟨R, α, hR, hW⟩ := exists_sq_eq_of_ne hne
      have hα : 2 * Real.pi * (α / (2 * Real.pi)) = α := by
        have := Real.pi_ne_zero
        field_simp
      have hsq : (z - m) ^ 2 = (f : ℂ) ^ 2 + R * curve (α / (2 * Real.pi)) := by
        rw [hW, curve_eq_exp, hα]
        ring
      have hz := ovalChart_eq_of_sq_eq he hsq hre
      -- the radius is below `f ^ 2` at the angle of the cut
      have hcut : curve (α / (2 * Real.pi)) = -1 → R < f ^ 2 := by
        intro hc
        by_contra hcon
        rw [hc] at hsq
        have h1 : ((z - m) ^ 2).re = f ^ 2 - R := by
          rw [hsq]
          simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
            ← Complex.ofReal_pow]
          ring
        have h3 : ((z - m) ^ 2).im = 0 := by
          rw [hsq]
          simp [← Complex.ofReal_pow]
        rw [sq, Complex.mul_re] at h1
        rw [sq, Complex.mul_im] at h3
        have h4 : (z - m).re = 0 := by
          rcases mul_eq_zero.1 (show (z - m).re * (z - m).im = 0 by linarith) with h | h
          · exact h
          · rw [h] at h1
            nlinarith [not_lt.1 hcon]
        rw [h4, mul_zero] at hre
        exact lt_irrefl _ hre
      refine ⟨α / (2 * Real.pi), R, ?_, ?_, hz.symm⟩
      · refine not_lt.1 fun h => ?_
        have h5 := (hiff₁ e he _ R hR hcut).2.2 h
        rw [hz] at h5
        linarith
      · refine (hiff₂ e he _ R hR hcut).1.1 ?_
        rw [hz]
        exact hz2

end Skein.TwoCentre
