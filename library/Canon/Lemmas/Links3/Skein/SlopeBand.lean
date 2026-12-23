/-
Flat bands around the slope curves of the torus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Skein.FramedLink
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flat bands around the slope curves of the torus

For coprime integers `p` and `q` the curve `z ↦ (z ^ p, z ^ q)` of the torus `S¹ × S¹` has a
neighbourhood which is an annulus: it is swept out by short segments across the curve.  This file
parametrises such an annulus by a strip and proves that the parametrisation is a band.

## Main results

* `Published3.SlopeBand.band p q`: the parametrisation.
* `Published3.SlopeBand.isBandFamily_band`: it is a band of the torus for coprime `p` and `q`.
* `Published3.SlopeBand.bandSet_level`: the annulus that it sweeps out at a height of the thickened
  torus.
-/

open Set Function Real Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published3.SlopeBand

/-- The linear map of the plane with the columns `2π (p, q)` and `(-q, p) / (p² + q²)`. -/
def frame (p q : ℤ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((2 * π * p) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (q / (p ^ 2 + q ^ 2) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((2 * π * q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (p / (p ^ 2 + q ^ 2) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem frame_apply (p q : ℤ) (x : ℝ × ℝ) :
    frame p q x = (2 * π * p * x.1 - q / (p ^ 2 + q ^ 2) * x.2,
      2 * π * q * x.1 + p / (p ^ 2 + q ^ 2) * x.2) := rfl

/-- The band around the curve of slope `(p, q)` of the torus: the point of parameter `(s, t)` lies
on the segment across the curve through the point of parameter `s`, at the distance given by
`t`. -/
def band (p q : ℤ) (x : ℝ × ℝ) : Circle × Circle :=
  Prod.map Circle.exp Circle.exp (frame p q x)

variable {p q : ℤ}

/-- The sum of the squares of two coprime integers is positive. -/
theorem sq_add_sq_pos (h : IsCoprime p q) : (0 : ℝ) < p ^ 2 + q ^ 2 := by
  have h0 : (p : ℝ) ≠ 0 ∨ (q : ℝ) ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not, Int.cast_eq_zero, Int.cast_eq_zero] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  rcases h0 with h0 | h0 <;> positivity

/-- The coordinates of a vector of the plane in the frame. -/
theorem eq_of_frame (h : IsCoprime p q) (x : ℝ × ℝ) :
    2 * π * (p ^ 2 + q ^ 2) * x.1 = p * (frame p q x).1 + q * (frame p q x).2 ∧
      x.2 = p * (frame p q x).2 - q * (frame p q x).1 := by
  have hn := (sq_add_sq_pos h).ne'
  rw [frame_apply]
  constructor <;> field_simp <;> ring

theorem frame_injective (h : IsCoprime p q) : Injective (frame p q) := by
  intro x y hxy
  have hx := eq_of_frame h x
  have hy := eq_of_frame h y
  rw [hxy] at hx
  have hn : 2 * π * ((p : ℝ) ^ 2 + q ^ 2) ≠ 0 := by
    have := sq_add_sq_pos h
    positivity
  exact Prod.ext (mul_left_cancel₀ hn (hx.1.trans hy.1.symm)) (hx.2.trans hy.2.symm)

/-- For coprime `p` and `q` the band around the curve of slope `(p, q)` is a band of the torus. -/
theorem isBandFamily_band (h : IsCoprime p q) :
    IsBandFamily ((𝓡 1).prod (𝓡 1)) fun _ : Fin 1 => band p q := by
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.map Circle.exp Circle.exp) :=
    IsLocalDiffeomorph.prodMap Manifold.isLocalDiffeomorph_circleExp
      Manifold.isLocalDiffeomorph_circleExp
  have hloc' : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.map Circle.exp Circle.exp) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hloc
  have hlin : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (frame p q) :=
    (frame p q).contDiff.contMDiff
  refine ⟨fun _ => hloc'.contMDiff.comp hlin, fun _ s t => ?_, fun _ s t _ => ?_,
    fun i j s t s' t' ht ht' hst => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · show Prod.map Circle.exp Circle.exp (frame p q (s + 1, t)) =
      Prod.map Circle.exp Circle.exp (frame p q (s, t))
    rw [frame_apply, frame_apply]
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨p, ?_⟩) (Circle.exp_eq_exp.2 ⟨q, ?_⟩) <;> simp only <;>
      ring
  · show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1))
      (Prod.map Circle.exp Circle.exp ∘ frame p q) (s, t))
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) _ (hloc'.contMDiff.mdifferentiableAt (by simp))
      (hlin.mdifferentiableAt (by simp))]
    rw [ContinuousLinearMap.coe_comp]
    refine Injective.comp
      ((hloc' (frame p q (s, t))).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    rw [mfderiv_eq_fderiv, (frame p q).fderiv]
    exact frame_injective h
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, (frame p q (s, t)).1 = (frame p q (s', t')).1 + m * (2 * π) :=
      Circle.exp_eq_exp.1 (congrArg Prod.fst hst)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (frame p q (s, t)).2 = (frame p q (s', t')).2 + k * (2 * π) :=
      Circle.exp_eq_exp.1 (congrArg Prod.snd hst)
    obtain ⟨hs, ht₁⟩ := eq_of_frame h (s, t)
    obtain ⟨hs', ht₂⟩ := eq_of_frame h (s', t')
    simp only [hm, hk] at hs hs' ht₁ ht₂
    have htt : t - t' = 2 * π * ((p * k - q * m : ℤ) : ℝ) := by
      push_cast
      linear_combination ht₁ - ht₂
    have h0 : p * k - q * m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((p * k - q * m : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      have h2 : |t - t'| = 2 * π * |((p * k - q * m : ℤ) : ℝ)| := by
        rw [htt, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h3 : |t - t'| ≤ 2 := (abs_sub _ _).trans (by linarith)
      nlinarith [Real.pi_gt_three]
    have hn : 2 * π * ((p : ℝ) ^ 2 + q ^ 2) ≠ 0 := by
      have := sq_add_sq_pos h
      positivity
    obtain ⟨u, v, huv⟩ := h
    refine ⟨Subsingleton.elim i j, by simpa [h0, sub_eq_zero] using htt, -(u * m + v * k),
      mul_left_cancel₀ hn ?_⟩
    have hm' : m = p * (u * m + v * k) := by linear_combination -m * huv - v * h0
    have hk' : k = q * (u * m + v * k) := by linear_combination -k * huv + u * h0
    have hmr : (m : ℝ) = p * ((u * m + v * k : ℤ) : ℝ) := by exact_mod_cast hm'
    have hkr : (k : ℝ) = q * ((u * m + v * k : ℤ) : ℝ) := by exact_mod_cast hk'
    rw [Int.cast_neg]
    linear_combination hs' - hs - 2 * π * p * hmr - 2 * π * q * hkr

/-- The points of the band, in terms of the point `exp (2π i s)` of the circle. -/
theorem band_apply (s t : ℝ) : band p q (s, t) =
    (Circle.exp (2 * π * s) ^ p * Circle.exp (-(q / (p ^ 2 + q ^ 2) * t)),
      Circle.exp (2 * π * s) ^ q * Circle.exp (p / (p ^ 2 + q ^ 2) * t)) := by
  rw [band, frame_apply, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add,
    ← Circle.exp_add]
  exact Prod.ext (congrArg Circle.exp (by simp only; ring))
    (congrArg Circle.exp (by simp only; ring))

/-- The annulus that the band around the curve of slope `(p, q)` sweeps out in the torus of height
`h` of the thickened torus. -/
theorem bandSet_level (h : ℝ) :
    bandSet (fun (_ : Fin 1) x => (band p q x, h)) =
      {x | ∃ z : Circle, ∃ θ ∈ Icc (-1 : ℝ) 1,
        x = ((z ^ p * Circle.exp (-(q / (p ^ 2 + q ^ 2) * θ)),
          z ^ q * Circle.exp (p / (p ^ 2 + q ^ 2) * θ)), h)} := by
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨_, t, abs_le.1 ht, Prod.ext (band_apply s t) rfl⟩
  · rintro ⟨z, θ, hθ, rfl⟩
    refine ⟨0, Complex.arg (z : ℂ) / (2 * π), θ, abs_le.2 hθ,
      Prod.ext ((band_apply _ _).trans ?_) rfl⟩
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

end Published3.SlopeBand
