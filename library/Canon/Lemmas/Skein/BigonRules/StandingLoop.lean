/-
The transversals of a tangle together with the standing cylinder in a ball.
-/
import Canon.Lemmas.Skein.BigonRules.Picture
import Canon.Lemmas.Skein.BigonRules.Transversal
import Canon.Lemmas.Skein.TrivialKnot

/-!
# The transversals of the standing cylinder

A system of bands of the thickened strip which misses the image of the standard ball under a
map `φ`, together with the closed band `φ ∘ tiltedBand (π / 2)` of the standing cylinder over
the circle of radius `3/2`, has as its transversals through the image of the ball exactly the
standing segments over the points of that circle: for the point `x = tiltedBand (π / 2) (s, 0)`
of the circle, `tiltedBand (π / 2) (s, t) = (x₁, x₂, x₃ + t / 2)`.

## Main statement

* `Skein.Bigon.standing_loop`
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ}

/-- The point of the circle of radius `3/2`, in the plane of the first two coordinates, at the
parameter `s` of the core of the standing cylinder. -/
private def ringPoint (s : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 * Real.cos (2 * Real.pi * s), 3 / 2 * Real.sin (2 * Real.pi * s), 0)

/-- The band of the standing cylinder runs across its core along the standing segments. -/
private theorem tiltedBand_pi_div_two (s t : ℝ) :
    tiltedBand (Real.pi / 2) (s, t) =
      !₂[(ringPoint s).1, (ringPoint s).2.1, (ringPoint s).2.2 + t / 2] := by
  simp only [tiltedBand, ringPoint, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext k
  fin_cases k <;> simp

/-- The points of the core of the standing cylinder lie on the circle of radius `3/2`, inside
the cube of the picture. -/
private theorem ringPoint_mem (s : ℝ) :
    ringPoint s ∈ FramedTangleB.loopCore ∩ FramedTangleB.pictureCube := by
  have hc := Real.abs_cos_le_one (2 * Real.pi * s)
  have hs := Real.abs_sin_le_one (2 * Real.pi * s)
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · show 3 / 2 * Real.cos (2 * Real.pi * s) * (3 / 2 * Real.cos (2 * Real.pi * s)) +
      3 / 2 * Real.sin (2 * Real.pi * s) * (3 / 2 * Real.sin (2 * Real.pi * s)) = 9 / 4
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * s)]
  · show |3 / 2 * Real.cos (2 * Real.pi * s)| ≤ 3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  · show |3 / 2 * Real.sin (2 * Real.pi * s)| ≤ 3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  · show |(0 : ℝ)| ≤ 3
    norm_num

/-- A point of the circle of radius `3/2` in the plane of the first two coordinates is a point
of the core of the standing cylinder. -/
private theorem exists_ringPoint_eq {x : ℝ × ℝ × ℝ} (hx : x ∈ FramedTangleB.loopCore) :
    ∃ s : ℝ, ringPoint s = x := by
  obtain ⟨x₁, x₂, x₃⟩ := x
  obtain ⟨h3, hc⟩ := hx
  have h3' : x₃ = 0 := h3
  have hc' : x₁ * x₁ + x₂ * x₂ = 9 / 4 := hc
  have hnorm : ‖(⟨2 / 3 * x₁, 2 / 3 * x₂⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    nlinarith
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hnorm
  have hcos : Real.cos θ = 2 / 3 * x₁ := by
    have := congrArg Complex.re hθ
    rwa [Complex.exp_ofReal_mul_I_re] at this
  have hsin : Real.sin θ = 2 / 3 * x₂ := by
    have := congrArg Complex.im hθ
    rwa [Complex.exp_ofReal_mul_I_im] at this
  have hθ' : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  refine ⟨θ / (2 * Real.pi), ?_⟩
  rw [ringPoint, hθ', hcos, hsin, h3']
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show 3 / 2 * (2 / 3 * x₁) = x₁
    ring
  · show 3 / 2 * (2 / 3 * x₂) = x₂
    ring

/-- **The transversals of a tangle with a standing loop.** The transversals through the image
of the standard ball of a system of bands which misses that image, together with the band of
the standing cylinder, are exactly the standing segments of half length `1/2` over the circle
of radius `3/2`. -/
theorem standing_loop {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hdisj : Disjoint (φ '' standardBall) (bandSystemSet c a)) :
    (∀ x ∈ FramedTangleB.loopCore ∩ FramedTangleB.pictureCube,
      IsTransversal (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) a fun t =>
        φ !₂[x.1, x.2.1, x.2.2 + t / 2]) ∧
    ∀ f, IsTransversal (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) a f →
      f 0 ∈ φ '' standardBall →
      ∃ x ∈ FramedTangleB.loopCore ∩ FramedTangleB.pictureCube,
        ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ !₂[x.1, x.2.1, x.2.2 + t / 2] := by
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  constructor
  · intro x hx
    obtain ⟨s, rfl⟩ := exists_ringPoint_eq hx.1
    refine ⟨Sum.inl (Fin.natAdd n 0), s, mem_univ _, fun t _ => ?_⟩
    rw [Sum.elim_inl, Fin.append_right, Function.comp_apply, tiltedBand_pi_div_two]
  · rintro f ⟨k, s, hs, hk⟩ hf0
    rcases k with i | j
    · induction i using Fin.addCases with
      | left i =>
        refine absurd ?_ (disjoint_left.1 hdisj hf0)
        rw [← hk 0 h0, Sum.elim_inl, Fin.append_left]
        exact Or.inl ⟨i, s, 0, by norm_num, rfl⟩
      | right i =>
        refine ⟨ringPoint s, ringPoint_mem s, fun t ht => ?_⟩
        rw [← hk t ht, Sum.elim_inl, Fin.append_right, Function.comp_apply,
          tiltedBand_pi_div_two]
    · refine absurd ?_ (disjoint_left.1 hdisj hf0)
      rw [← hk 0 h0, Sum.elim_inr]
      exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, by norm_num, by norm_num⟩, rfl⟩)

end Bigon

end Skein
