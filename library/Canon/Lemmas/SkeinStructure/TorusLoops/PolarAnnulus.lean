/-
The class of a loop of configurations in the annulus, read in polar coordinates round an axis.
-/
import Canon.Lemmas.Homfly.FramedSkein.LoopBands
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar coordinates round a distant axis

Let a loop of configurations of the half-plane stay at radius less than `a`.  Seen from the point
`(a, 0)` each of its points has the slope `z / (a - r)` and the distance `√((a - r) ^ 2 + z ^ 2)`,
and these are the coordinates in which a strand winding round an axis is drawn in the torus.  The
loop in the coordinates `(c + z / (a - r), log √((a - r) ^ 2 + z ^ 2))`, `c` a large constant, is
a loop of configurations with the same class in the annulus: the plane is turned by a quarter,
and a convex combination leads from there to the new coordinates.

## Main results

* `SkeinStructure.TorusLoops.pos_or_pos_polar`: the order pattern of the polar coordinates.
* `SkeinStructure.TorusLoops.confHomotopic_polar`: the homotopy.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid
open Real
open scoped ContDiff

/-- Two points of the open half-plane `0 < X` differ in the same sense in their second coordinate
and in their slope, or in their first coordinate and in their distance from the origin. -/
theorem pos_or_pos_polar {X X' z z' : ℝ} (hX : 0 < X) (hX' : 0 < X')
    (hne : z ≠ z' ∨ X ≠ X') :
    0 < (z - z') * (z / X - z' / X') ∨
      0 < (X - X') * (log (X ^ 2 + z ^ 2) / 2 - log (X' ^ 2 + z' ^ 2) / 2) := by
  have hlog : ∀ {A B u v : ℝ}, 0 < A → A < B → u ^ 2 ≤ v ^ 2 →
      log (A ^ 2 + u ^ 2) < log (B ^ 2 + v ^ 2) := fun hA hAB huv =>
    log_lt_log (by positivity) (by nlinarith)
  have hslope : z / X - z' / X' = (z * X' - z' * X) / (X * X') := by field_simp
  have key : (z - z') * (z * X' - z' * X) ≤ 0 → X ≠ X' →
      0 < (X - X') * (log (X ^ 2 + z ^ 2) / 2 - log (X' ^ 2 + z' ^ 2) / 2) := by
    intro h hXX
    rcases lt_or_gt_of_ne hXX with hlt | hlt
    · have h2 : z ^ 2 ≤ z' ^ 2 := by
        rcases le_or_gt (z ^ 2) (z' ^ 2) with h2 | h2
        · exact h2
        · exfalso
          nlinarith [sq_nonneg (z - z'), mul_pos (sub_pos.2 hlt) (sub_pos.2 h2),
            mul_nonneg (add_pos hX hX').le (sq_nonneg (z - z'))]
      exact mul_pos_of_neg_of_neg (sub_neg.2 hlt) (by linarith [hlog hX hlt h2])
    · have h2 : z' ^ 2 ≤ z ^ 2 := by
        rcases le_or_gt (z' ^ 2) (z ^ 2) with h2 | h2
        · exact h2
        · exfalso
          nlinarith [sq_nonneg (z - z'), mul_pos (sub_pos.2 hlt) (sub_pos.2 h2),
            mul_nonneg (add_pos hX hX').le (sq_nonneg (z - z'))]
      exact mul_pos (sub_pos.2 hlt) (by linarith [hlog hX' hlt h2])
  by_cases hs : 0 < (z - z') * (z / X - z' / X')
  · exact Or.inl hs
  have h0 : (z - z') * (z * X' - z' * X) ≤ 0 := by
    by_contra hc
    push Not at hc
    exact hs (by rw [hslope, ← mul_div_assoc]; exact div_pos hc (mul_pos hX hX'))
  refine Or.inr (key h0 fun hXX => ?_)
  subst hXX
  rcases hne with hne | hne
  · exact (mul_pos (mul_self_pos.2 (sub_ne_zero.2 hne)) hX).not_ge (by linarith)
  · exact hne rfl

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The slope of a strand seen from `(a, 0)`, moved by `c`. -/
def polarRadius (r z : Fin n → ℝ → ℝ) (a c : ℝ) (k : Fin n) (θ : ℝ) : ℝ :=
  c + z k θ / (a - r k θ)

/-- The logarithm of the distance of a strand from `(a, 0)`. -/
def polarHeight (r z : Fin n → ℝ → ℝ) (a : ℝ) (k : Fin n) (θ : ℝ) : ℝ :=
  log ((a - r k θ) ^ 2 + z k θ ^ 2) / 2

/-- **A loop keeps its class when it is read in polar coordinates round a distant axis.** -/
theorem confHomotopic_polar (h : IsConfLoop σ r z) {a : ℝ} (ha : ∀ k θ, r k θ < a) {c M : ℝ}
    (hM : ∀ k θ, |z k θ| ≤ M) (hc : M + 1 ≤ c)
    (hc' : ∀ k θ, 0 < polarRadius r z a c k θ) :
    ConfHomotopic σ r z (polarRadius r z a c) (polarHeight r z a) := by
  set R : ℝ → Fin n → ℝ → ℝ := fun u k θ =>
    cos (u * (Real.pi / 2)) * r k θ + sin (u * (Real.pi / 2)) * (z k θ + c) with hR
  set Z : ℝ → Fin n → ℝ → ℝ := fun u k θ =>
    cos (u * (Real.pi / 2)) * z k θ - sin (u * (Real.pi / 2)) * r k θ with hZ
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (Real.pi / 2) := contDiff_fst.mul contDiff_const
  have hcR : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 k p.2 := fun k =>
    ((contDiff_cos.comp hang).mul ((h.contDiff_r k).comp contDiff_snd)).add
      ((contDiff_sin.comp hang).mul (((h.contDiff_z k).comp contDiff_snd).add contDiff_const))
  have hcZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 k p.2 := fun k =>
    ((contDiff_cos.comp hang).mul ((h.contDiff_z k).comp contDiff_snd)).sub
      ((contDiff_sin.comp hang).mul ((h.contDiff_r k).comp contDiff_snd))
  have hconf : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsConfLoop σ (R u) (Z u) := by
    intro u hu
    have hu' : ContDiff ℝ ∞ fun θ : ℝ => (u, θ) := contDiff_prodMk_right u
    refine ⟨fun k => by simpa [Function.comp_def] using (hcR k).comp hu',
      fun k => by simpa [Function.comp_def] using (hcZ k).comp hu', fun k θ => ?_,
      fun θ k l hr hz => ?_, fun k θ => by simp [hR, h.shift_r, h.shift_z],
      fun k θ => by simp [hZ, h.shift_r, h.shift_z]⟩
    · have hpi := Real.pi_pos
      have h1 : 0 ≤ u * (Real.pi / 2) := by nlinarith [hu.1]
      have h2 : u * (Real.pi / 2) ≤ Real.pi / 2 := by nlinarith [hu.2]
      have hcos : 0 ≤ cos (u * (Real.pi / 2)) :=
        cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
      have hsin : 0 ≤ sin (u * (Real.pi / 2)) :=
        sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
      have hzc : 1 ≤ z k θ + c := by linarith [(abs_le.1 (hM k θ)).1]
      have hsq := sin_sq_add_cos_sq (u * (Real.pi / 2))
      show 0 < cos _ * r k θ + sin _ * (z k θ + c)
      rcases hsin.lt_or_eq with hs | hs
      · nlinarith [mul_nonneg hcos (h.pos k θ).le]
      · rw [← hs] at hsq ⊢
        have : 0 < cos (u * (Real.pi / 2)) := by nlinarith
        simp only [zero_mul, add_zero]
        exact mul_pos this (h.pos k θ)
    · have hsq := sin_sq_add_cos_sq (u * (Real.pi / 2))
      simp only [hR, hZ] at hr hz
      refine h.inj θ k l ?_ ?_
      · linear_combination cos (u * (Real.pi / 2)) * hr - sin (u * (Real.pi / 2)) * hz -
          (r k θ - r l θ) * hsq
      · linear_combination sin (u * (Real.pi / 2)) * hr + cos (u * (Real.pi / 2)) * hz -
          (z k θ - z l θ) * hsq
  have h1 : ConfHomotopic σ r z (R 1) (Z 1) :=
    ⟨R, Z, hcR, hcZ, hconf, by funext k θ; simp [hR], by funext k θ; simp [hZ], rfl, rfl⟩
  have hX : ∀ k θ, 0 < a - r k θ := fun k θ => sub_pos.2 (ha k θ)
  refine h1.trans (ConfHomotopic.of_pattern (hconf 1 ⟨zero_le_one, le_rfl⟩) (fun k => ?_)
    (fun k => ?_) hc' (fun k θ => by simp [polarRadius, h.shift_r, h.shift_z])
    (fun k θ => by simp [polarHeight, h.shift_r, h.shift_z]) fun θ k l hkl => ?_)
  · exact contDiff_const.add
      ((h.contDiff_z k).div (contDiff_const.sub (h.contDiff_r k)) fun θ => (hX k θ).ne')
  · exact ((((contDiff_const.sub (h.contDiff_r k)).pow 2).add ((h.contDiff_z k).pow 2)).log
      fun θ => (by have := hX k θ; positivity)).div_const _
  · have hne : z k θ ≠ z l θ ∨ a - r k θ ≠ a - r l θ := by
      by_contra hcon
      push Not at hcon
      exact hkl (h.inj θ k l (by linarith [hcon.2]) hcon.1)
    rcases pos_or_pos_polar (hX k θ) (hX l θ) hne with hp | hp
    · left
      simpa [hR, polarRadius] using hp
    · right
      simpa [hZ, polarHeight, neg_add_eq_sub] using hp

end SkeinStructure.TorusLoops
