/-
A loop of two-centre coordinates capped off by thin turn-backs.
-/
import Canon.Lemmas.Skein.TwoCentre.CapRadii
import Canon.Lemmas.Skein.TwoCentre.CappedLoop
import Canon.Lemmas.Skein.TwoCentre.RayPoints

/-!
# Capping off two thin strips of a pair of ovals

Let `0 < μ ≤ μ₀`.  In two-centre coordinates about the centres `± 400 μ₀` (the points `W` with
`W ^ 2 - (400 μ₀) ^ 2 = R * exp (4πs * I)`, as in the loop chart), consider a band between two
smooth radii `o₁ < o₂` which runs through the box `|im W| ≤ 40 μ₀`, `|re W| ≤ 80 μ₀` in the
two vertical strips `||re W| - 60 μ₀| ≤ μ / 2`: two ovals, one round each centre.  Replacing
the strips in the box by the two turn-backs
`Skein.TwoStrand.turnBacks (60 μ₀) (μ / 2) μ (40 μ₀)` gives one band round both centres, again
a band between two smooth radii.

## Main results

* `Skein.TwoCentre.exists_cappedRadii_of_le`: the radii `r₁ < r₂` of the capped band.
* `Skein.TwoCentre.re_ne_zero_of_le_strip_of_le`: the band between `o₁` and `o₂` does not meet
  the imaginary axis.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.TwoStrand

variable {μ μ₀ : ℝ} {W : ℂ}

/-- The rays of an angle close to `π` run to the left, and leave the circle through the centres
`± 400 μ₀` between the imaginary axis and the inner edges of the two strips. -/
theorem cos_neg_and_sin_sq_lt_of_le (hμ : 0 < μ) (hμ₀ : μ ≤ μ₀) {α : ℝ}
    (hα : 1 + Real.cos α < 1 / 500) :
    Real.cos α < 0 ∧ (400 * μ₀) ^ 2 * Real.sin α ^ 2 < (60 * μ₀ - μ / 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := cos_neg_and_sin_sq_lt_of_one_add_cos_lt (hμ.trans_le hμ₀) hα
  exact ⟨h1, h2.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 2)⟩

/-- A ray on which the radius is at most the radius of the inner edge of the strip does not
meet the imaginary axis, when the strip is straight on the rays of an angle close to `π`. -/
theorem re_ne_zero_of_le_strip_of_le (hμ : 0 < μ) (hμ₀ : μ ≤ μ₀) {o₂ : ℝ → ℝ}
    (ho : ∀ s, 1 + Real.cos (4 * Real.pi * s) < 1 / 500 →
      o₂ s = vertRadius (400 * μ₀) (60 * μ₀ - μ / 2) (4 * Real.pi * s))
    {s R : ℝ} (hR : 0 < R)
    (hW : W ^ 2 = (R : ℂ) * Complex.exp (((4 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
      ((400 * μ₀ : ℝ) : ℂ) ^ 2) (h2 : R ≤ o₂ s) : W.re ≠ 0 := by
  by_cases hs : 1 + Real.cos (4 * Real.pi * s) < 1 / 500
  · obtain ⟨hc, hsin⟩ := cos_neg_and_sin_sq_lt_of_le hμ hμ₀ hs
    rw [ho s hs] at h2
    have h3 := le_abs_re_of_le_vertRadius (by linarith) (by linarith) hc hsin hR h2 hW
    intro h0
    rw [h0, abs_zero] at h3
    linarith
  · exact re_ne_zero_of_sq_eq hR hW fun h => hs (by rw [h]; norm_num)

/-- **The radii of a loop capped by thin turn-backs.**  Let `0 < μ ≤ μ₀`, and let `o₁ < o₂` be
smooth radii, functions of the ray `s` of the angle `4πs` of two-centre coordinates about the
centres `± 400 μ₀`, which on the rays of an angle close to `π` are the radii at which the rays
cross the vertical lines at the distances `60 μ₀ + μ / 2` and `60 μ₀ - μ / 2` from the
imaginary axis: the band between them runs through the box `|im W| ≤ 40 μ₀`, `|re W| ≤ 80 μ₀`
in the two vertical strips `||re W| - 60 μ₀| ≤ μ / 2`.

Then there are smooth radii `r₁ < r₂`, equal to `o₁`, `o₂` off the rays of an angle close to
`π`, such that the points `W` between the radii `r₁` and `r₂` are those between the radii `o₁`
and `o₂` outside the box, and those of the turn-backs of width `μ` joining the two strips in
the box. -/
theorem exists_cappedRadii_of_le (hμ : 0 < μ) (hμ₀ : μ ≤ μ₀) {o₁ o₂ : ℝ → ℝ}
    (ho₁ : ContDiff ℝ ∞ o₁) (ho₁per : ∀ s, o₁ (s + 1) = o₁ s) (ho₂ : ContDiff ℝ ∞ o₂)
    (ho₂per : ∀ s, o₂ (s + 1) = o₂ s)
    (ho : ∀ s, 1 + Real.cos (4 * Real.pi * s) < 1 / 500 →
      o₁ s = vertRadius (400 * μ₀) (60 * μ₀ + μ / 2) (4 * Real.pi * s) ∧
      o₂ s = vertRadius (400 * μ₀) (60 * μ₀ - μ / 2) (4 * Real.pi * s)) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧
      (∀ s, 1 / 1000 < 1 + Real.cos (4 * Real.pi * s) → r₁ s = o₁ s ∧ r₂ s = o₂ s) ∧
      (∀ s, 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000 →
        (400 * μ₀) ^ 2 - (60 * μ₀ + μ / 2) ^ 2 ≤ r₁ s ∧ r₁ s < r₂ s ∧
          r₂ s < -(2 * (400 * μ₀) ^ 2 * Real.cos (4 * Real.pi * s))) ∧
      (∀ s, Real.cos (4 * Real.pi * s) = -1 → (400 * μ₀) ^ 2 + (8 * μ) ^ 2 < r₁ s) ∧
      ∀ (s R : ℝ) (W : ℂ), 0 < R →
        W ^ 2 = (R : ℂ) * Complex.exp (((4 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
          ((400 * μ₀ : ℝ) : ℂ) ^ 2 →
        ((r₁ s ≤ R ∧ R ≤ r₂ s) ↔
          (o₁ s ≤ R ∧ R ≤ o₂ s ∧ ¬(|W.im| ≤ 40 * μ₀ ∧ |W.re| ≤ 80 * μ₀)) ∨
            (8 * μ < |W.im| ∧ |W.im| ≤ 40 * μ₀ ∧
              |legCentre (60 * μ₀) μ |W.im| - μ * smoothAbs (W.re / μ)| ≤ μ / 2)) := by
  have hμ₀0 : 0 < μ₀ := hμ.trans_le hμ₀
  have hf : (0 : ℝ) < 400 * μ₀ := by positivity
  have hμ2 : 0 < μ₀ ^ 2 := by positivity
  have hd₁ : (0 : ℝ) < 60 * μ₀ + μ / 2 := by positivity
  have hd₂ : (0 : ℝ) < 60 * μ₀ - μ / 2 := by linarith
  have hd₁f : 60 * μ₀ + μ / 2 < 400 * μ₀ := by linarith
  have hd₂f : 60 * μ₀ - μ / 2 < 400 * μ₀ := by linarith
  have hd₁' : 60 * μ₀ + μ / 2 ≤ 121 / 2 * μ₀ := by linarith
  have hμh : 8 * μ ≤ 60 * μ₀ := by linarith
  have hper : ∀ s, Real.cos (4 * Real.pi * (s + 1)) = Real.cos (4 * Real.pi * s) := fun s => by
    rw [show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hcont : Continuous fun s : ℝ => 1 + Real.cos (4 * Real.pi * s) := by fun_prop
  have hwin : ∀ s, 1 + Real.cos (4 * Real.pi * s) < 1 / 500 →
      Real.cos (4 * Real.pi * s) < 0 ∧
        (400 * μ₀) ^ 2 * Real.sin (4 * Real.pi * s) ^ 2 < (60 * μ₀ - μ / 2) ^ 2 := fun s hs =>
    cos_neg_and_sin_sq_lt_of_le hμ hμ₀ hs
  have hwin₁ : ∀ s, 1 + Real.cos (4 * Real.pi * s) < 1 / 500 →
      (400 * μ₀) ^ 2 * Real.sin (4 * Real.pi * s) ^ 2 < (60 * μ₀ + μ / 2) ^ 2 := fun s hs =>
    (hwin s hs).2.trans_le (pow_le_pow_left₀ hd₂.le (by linarith) 2)
  have hsq₁ : (60 * μ₀ + μ / 2) ^ 2 ≤ (121 / 2 * μ₀) ^ 2 := pow_le_pow_left₀ hd₁.le hd₁' 2
  have hsq33 : (33 * μ) ^ 2 ≤ (33 * μ₀) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hro, hr⟩ := exists_capRadii_vert
    (f := 400 * μ₀) (κ := legCentre (60 * μ₀) μ) (α := fun s => 4 * Real.pi * s) (ρ₁ := o₁)
    (ρ₂ := o₂) (Win := {s | 1 + Real.cos (4 * Real.pi * s) < 1 / 500})
    (Core := {s | 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000}) (y₀ := 8 * μ)
    (y₁ := 29 / 2 * μ) (y₂ := 33 * μ) (h := 60 * μ₀) hμ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    (by
      have h1 : (60 * μ₀ - μ / 2) ^ 2 ≤ (60 * μ₀) ^ 2 := pow_le_pow_left₀ hd₂.le (by linarith) 2
      nlinarith)
    (contDiff_legCentre _ _) (legCentre_eight_mul _ hμ)
    (fun y h1 h2 => deriv_legCentre_of_le hμ (by linarith) h2)
    (fun y h1 => deriv_legCentre_nonneg hμ hμh (by linarith))
    (fun y h1 => legCentre_eq hμ (by rwa [abs_of_nonneg (by linarith)]))
    (contDiff_const.mul contDiff_id) hper (isOpen_lt hcont continuous_const)
    (fun s => by
      change 1 + Real.cos (4 * Real.pi * (s + 1)) < 1 / 500 ↔
        1 + Real.cos (4 * Real.pi * s) < 1 / 500
      rw [hper])
    (fun s hs => hwin s hs)
    (isClosed_le hcont continuous_const)
    (fun s (hs : 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000) =>
      show 1 + Real.cos (4 * Real.pi * s) < 1 / 500 by linarith)
    ho₁ ho₁per ho₂ ho₂per
    (fun s hs hsC => by
      have hsC' : 1 / 1000 < 1 + Real.cos (4 * Real.pi * s) := not_le.1 hsC
      have hs' : 1 + Real.cos (4 * Real.pi * s) < 1 / 500 := hs
      refine ⟨(ho s hs).1, (ho s hs).2, ?_⟩
      have h1 := Real.sin_sq_add_cos_sq (4 * Real.pi * s)
      have hs2 : 1998 / 1000000 ≤ Real.sin (4 * Real.pi * s) ^ 2 := by nlinarith
      have hμ4 : 0 < μ₀ ^ 4 := by positivity
      have hgap : (400 * μ₀) ^ 2 - (121 / 2 * μ₀) ^ 2 ≤
          (400 * μ₀) ^ 2 - (60 * μ₀ + μ / 2) ^ 2 := by linarith
      have hgap0 : 0 ≤ (400 * μ₀) ^ 2 - (121 / 2 * μ₀) ^ 2 := by nlinarith
      calc 4 * (60 * μ₀ + μ / 2) ^ 2 * (33 * μ) ^ 2
          ≤ 4 * (121 / 2 * μ₀) ^ 2 * (33 * μ₀) ^ 2 := by
            have := mul_le_mul hsq₁ hsq33 (by positivity) (by positivity)
            nlinarith
        _ = 15944049 * μ₀ ^ 4 := by ring
        _ ≤ 391073878881 / 16 * μ₀ ^ 4 * (1998 / 1000000) := by nlinarith
        _ ≤ 391073878881 / 16 * μ₀ ^ 4 * Real.sin (4 * Real.pi * s) ^ 2 :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ = ((400 * μ₀) ^ 2 - (121 / 2 * μ₀) ^ 2) ^ 2 * Real.sin (4 * Real.pi * s) ^ 2 := by
          ring
        _ ≤ ((400 * μ₀) ^ 2 - (60 * μ₀ + μ / 2) ^ 2) ^ 2 *
            Real.sin (4 * Real.pi * s) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgap0 hgap 2) (sq_nonneg _))
  -- the point of a ray of the window at the inner radius
  have hinner : ∀ s, 1 + Real.cos (4 * Real.pi * s) < 1 / 500 → ∃ W : ℂ,
      W ^ 2 = (r₁ s : ℂ) * Complex.exp (((4 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
        ((400 * μ₀ : ℝ) : ℂ) ^ 2 ∧ 8 * μ < |W.im| ∧ |W.re| ≤ 60 * μ₀ + μ / 2 := by
    intro s hs
    obtain ⟨h0, h12, h2c, hiff⟩ := hr s hs
    obtain ⟨W, hW⟩ := IsAlgClosed.exists_pow_nat_eq
      ((r₁ s : ℂ) * Complex.exp (((4 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
        ((400 * μ₀ : ℝ) : ℂ) ^ 2) (n := 2) two_pos
    obtain ⟨h8, hcap⟩ := (hiff (r₁ s) W h0 (h12.trans h2c) hW).2 ⟨le_rfl, h12.le⟩
    exact ⟨W, hW, h8, abs_re_le_of_abs_legCentre_sub_le hμ hμh hcap⟩
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, fun s hs => hro s (not_le.2 hs), fun s hs => ?_,
    fun s hs => ?_, fun s R W hR hW => ?_⟩
  · have hs' : 1 + Real.cos (4 * Real.pi * s) < 1 / 500 := by linarith
    obtain ⟨h0, h12, h2c, -⟩ := hr s hs'
    obtain ⟨W, hW, -, hre⟩ := hinner s hs'
    refine ⟨?_, h12, h2c⟩
    have h1 := sq_sub_re_sq_le h0.le hW
    have h2 : W.re ^ 2 ≤ (60 * μ₀ + μ / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hre).1])
      (abs_le.1 hre).2
    linarith
  · have hs' : 1 + Real.cos (4 * Real.pi * s) < 1 / 500 := by rw [hs]; norm_num
    obtain ⟨h0, -, -, -⟩ := hr s hs'
    obtain ⟨W, hW, h8, -⟩ := hinner s hs'
    obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
    have hsin : Real.sin (4 * Real.pi * s) = 0 := by
      have h3 := Real.sin_sq_add_cos_sq (4 * Real.pi * s)
      rw [hs] at h3
      have : Real.sin (4 * Real.pi * s) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [hs] at h1
    rw [hsin, mul_zero] at h2
    have him : W.im ≠ 0 := fun h => by
      rw [h, abs_zero] at h8
      linarith
    have hre : W.re = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' two_ne_zero
        · exact h'
      · exact absurd h him
    rw [hre] at h1
    have h4 : (8 * μ) ^ 2 < W.im ^ 2 := by
      rw [← sq_abs W.im]
      exact pow_lt_pow_left₀ h8 (by positivity) two_ne_zero
    linarith
  · by_cases hs : 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000
    · have hs' : 1 + Real.cos (4 * Real.pi * s) < 1 / 500 := by linarith
      obtain ⟨h0, h12, h2c, hiff⟩ := hr s hs'
      obtain ⟨hc, hsin⟩ := hwin s hs'
      have hsin₁ := hwin₁ s hs'
      obtain ⟨eo₁, eo₂⟩ := ho s hs'
      constructor
      · rintro ⟨hR1, hR2⟩
        have hRc := lt_of_le_of_lt hR2 h2c
        obtain ⟨h8, hcap⟩ := (hiff R W hR hRc hW).2 ⟨hR1, hR2⟩
        by_cases him : |W.im| ≤ 40 * μ₀
        · exact Or.inr ⟨h8, him, hcap⟩
        · left
          rw [not_le] at him
          have h3 := abs_le.1 ((abs_legCentre_sub_le_iff_of_le hμ (by linarith)
            (by linarith)).1 hcap)
          refine ⟨?_, ?_, fun hb => not_le.2 him hb.1⟩
          · rw [eo₁]
            exact (abs_re_le_iff_vertRadius_le hd₁ hd₁f hc hsin₁ hR hRc.le hW).1
              (by linarith [h3.2])
          · rw [eo₂]
            refine not_lt.1 fun hlt => ?_
            have := (abs_re_lt_iff_vertRadius_lt hd₂ hd₂f hc hsin hR hRc.le hW).2 hlt
            linarith [h3.1]
      · rintro (⟨ho1, ho2, hbox⟩ | ⟨h8, him, hcap⟩)
        · rw [eo₁] at ho1
          rw [eo₂] at ho2
          have hRc : R < -(2 * (400 * μ₀) ^ 2 * Real.cos (4 * Real.pi * s)) :=
            lt_of_le_of_lt ho2 (vertRadius_lt_neg_mul_cos hd₂ hd₂f hc hsin)
          have hre1 := (abs_re_le_iff_vertRadius_le hd₁ hd₁f hc hsin₁ hR hRc.le hW).2 ho1
          have hre2 := le_abs_re_of_le_vertRadius hd₂ hd₂f hc hsin hR ho2 hW
          have him : 40 * μ₀ < |W.im| := by
            by_contra hcon
            exact hbox ⟨not_lt.1 hcon, by linarith⟩
          exact (hiff R W hR hRc hW).1 ⟨by linarith,
            (abs_legCentre_sub_le_iff_of_le hμ (by linarith) (by linarith)).2
              (abs_le.2 ⟨by linarith, by linarith⟩)⟩
        · have hre : |W.re| ≤ 60 * μ₀ + μ / 2 :=
            abs_re_le_of_abs_legCentre_sub_le hμ hμh hcap
          have hRc : R < -(2 * (400 * μ₀) ^ 2 * Real.cos (4 * Real.pi * s)) := by
            rw [← sqNorm_lt_iff (Real.abs_cos_le_one _) hf hR, ← sqRe_add_sqIm,
              ← (re_sq_eq_sqRe hW).1, ← (re_sq_eq_sqRe hW).2]
            have h1 : W.re ^ 2 ≤ (121 / 2 * μ₀) ^ 2 :=
              sq_le_sq' (by linarith [(abs_le.1 hre).1]) (by linarith [(abs_le.1 hre).2])
            have h2 : W.im ^ 2 ≤ (40 * μ₀) ^ 2 :=
              sq_le_sq' (by linarith [(abs_le.1 him).1]) (abs_le.1 him).2
            nlinarith
          exact (hiff R W hR hRc hW).1 ⟨h8, hcap⟩
    · rw [not_le] at hs
      obtain ⟨er₁, er₂⟩ := hro s (not_le.2 hs)
      rw [er₁, er₂]
      have hnbox : ¬(|W.im| ≤ 40 * μ₀ ∧ |W.re| ≤ 80 * μ₀) := fun hb =>
        not_lt.2 hs.le (one_add_cos_lt_of_abs_le hf hR hW (by linarith [hb.2])
          (by linarith [hb.1]))
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2, hnbox⟩
      · rintro (⟨h1, h2, -⟩ | ⟨h8, him, hcap⟩)
        · exact ⟨h1, h2⟩
        · refine absurd ⟨him, ?_⟩ hnbox
          have := abs_re_le_of_abs_legCentre_sub_le hμ hμh hcap
          linarith

end Skein.TwoCentre
