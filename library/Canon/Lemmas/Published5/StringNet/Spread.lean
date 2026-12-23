import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.Published5.StringNet.FamilyMove

/-!
# Spreading a disc from its centre

Spreading moves the points of a square away from its centre, by a small factor and by at most a
given length, which depends on the point. It keeps the ray that goes straight up.

## Main definitions

* `Published5.StringNet.spread`: the map of the plane.

## Main results

* `Published5.StringNet.exists_isPlaneAut_spread`: it is a piecewise-linear homeomorphism.
* `Published5.StringNet.exists_orderIso_spread`: it keeps the ray that goes straight up.
* `Published5.StringNet.boxDist_spread`: it stretches small boxes.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u a

namespace Published5.StringNet

/-- The displacement away from the centre of the square by the factor `μ`, but in every coordinate
by at most `δ`. -/
noncomputable def spread (μ : ℝ) (δ : ℂ → ℝ) : ℂ → ℂ :=
  disp (fun z => clampTo (δ z) (μ * (z.re - 1 / 2))) fun z => clampTo (δ z) (μ * (z.im - 1 / 2))

variable {μ : ℝ} {δ : ℂ → ℝ}

theorem isTameFun_mul_sub (hμ : |μ| ≤ 1 / 4) {f : ℂ → ℝ} (hf : IsTameFun 1 f) :
    IsTameFun (1 / 4) fun z => μ * (f z - 1 / 2) := by
  simpa [sub_eq_add_neg] using (hf.add_const (-(1 / 2))).const_mul (c := μ) (K' := 1 / 4)
    (by simpa using hμ)

/-- Spreading is a move of the plane. -/
theorem exists_isPlaneAut_spread (hμ : |μ| ≤ 1 / 4) (hδ : IsTameFun (1 / 4) δ)
    (hδ0 : ∀ z ∉ openUnitSquare, δ z = 0) : ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ ∀ z, F z = spread μ δ z :=
  let ⟨F, hF, hFd, _⟩ := exists_isPlaneAut_disp ((isTameFun_mul_sub hμ isTameFun_re).clamp hδ)
    ((isTameFun_mul_sub hμ isTameFun_im).clamp hδ)
    (fun x hx => by rw [hδ0 x hx, clampTo_zero_left]) fun x hx => by
      rw [hδ0 x hx, clampTo_zero_left]
  ⟨F, hF, hFd⟩

/-- Spreading keeps the ray that goes straight up from the centre. -/
theorem exists_orderIso_spread (hμ : |μ| ≤ 1 / 4) (hδ : IsTameFun (1 / 4) δ) (hδn : ∀ z, 0 ≤ δ z)
    (hδ0 : ∀ z ∉ openUnitSquare, δ z = 0) : ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ∀ t : ℝ, spread μ δ ⟨1 / 2, (1 + t) / 2⟩ = ⟨1 / 2, (1 + ψ t) / 2⟩ := by
  set g : ℝ → ℝ := fun t => clampTo (δ ⟨1 / 2, (1 + t) / 2⟩) (μ * ((1 + t) / 2 - 1 / 2)) with hg
  have hG := (isTameFun_mul_sub hμ isTameFun_im).clamp hδ
  have hgl : ∀ s t, |g s - g t| ≤ |s - t| / 8 := fun s t => by
    have h1 := hG.1.dist_le_mul ⟨1 / 2, (1 + s) / 2⟩ ⟨1 / 2, (1 + t) / 2⟩
    have h2 : dist (⟨1 / 2, (1 + s) / 2⟩ : ℂ) ⟨1 / 2, (1 + t) / 2⟩ = |s - t| / 2 := by
      refine (Complex.dist_of_re_eq (by rfl)).trans ?_
      rw [Real.dist_eq, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
    rw [h2, Real.dist_eq] at h1
    refine h1.trans_eq ?_
    simp
    ring
  have hmono : StrictMono fun t => t + 2 * g t := fun s t hst => by
    have h1 := (abs_le.1 (hgl s t)).2
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hst)] at h1
    simp only
    linarith
  have hcont : Continuous fun t => t + 2 * g t := by
    have : Continuous g := hG.continuous.comp (f := fun t : ℝ => (⟨1 / 2, (1 + t) / 2⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ => (1 / 2, (1 + t) / 2))
        (by fun_prop))
    fun_prop
  have hout : ∀ t : ℝ, 1 ≤ |t| → g t = 0 := fun t ht => by
    rw [hg]
    simp only
    rw [hδ0, clampTo_zero_left]
    rintro ⟨-, h3, h4⟩
    simp only at h3 h4
    exact ht.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hsurj : Surjective fun t => t + 2 * g t :=
    hcont.surjective (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun t ht => by
        simp [hout t (ht.trans (le_abs_self t))]))
      (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot (-1)).mono fun t ht => by
        simp [hout t (by rw [abs_of_neg (by linarith)]; linarith)]))
  refine ⟨hmono.orderIsoOfSurjective _ hsurj, ?_, ?_, fun t => ?_⟩
  · change 0 + 2 * g 0 = 0
    simp only [hg]
    rw [show μ * ((1 + 0) / 2 - 1 / 2) = 0 by ring, clampTo_of_abs_le (by simpa using hδn _)]
    simp
  · change 1 + 2 * g 1 = 1
    rw [hout 1 (by simp)]
    simp
  · refine Complex.ext ?_ ?_
    · change 1 / 2 + clampTo _ (μ * (1 / 2 - 1 / 2)) = 1 / 2
      rw [sub_self, mul_zero, clampTo_of_abs_le (by simpa using hδn _), add_zero]
    · change (1 + t) / 2 + g t = (1 + (t + 2 * g t)) / 2
      ring

/-- Spreading moves no point towards the centre, and small boxes are stretched by the factor
`1 + μ`. -/
theorem boxDist_spread (hμ : 0 ≤ μ) (hδn : ∀ z, 0 ≤ δ z) {r : ℝ} {z : ℂ}
    (hδ : boxDist squareCentre z ≤ r → μ * boxDist squareCentre z ≤ δ z)
    (hr : boxDist squareCentre (spread μ δ z) ≤ r) :
    (1 + μ) * boxDist squareCentre z ≤ boxDist squareCentre (spread μ δ z) := by
  -- every coordinate grows
  have key : ∀ u : ℝ, |u| ≤ |u + clampTo (δ z) (μ * u)| := fun u => by
    have h0 := hδn z
    rcases le_total 0 u with hu | hu
    · have : 0 ≤ clampTo (δ z) (μ * u) :=
        le_max_of_le_left (le_min (mul_nonneg hμ hu) h0)
      rw [abs_of_nonneg hu, abs_of_nonneg (by positivity)]
      linarith
    · have : clampTo (δ z) (μ * u) ≤ 0 :=
        max_le ((min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hμ hu)) (by linarith)
      rw [abs_of_nonpos hu, abs_of_nonpos (by linarith)]
      linarith
  have e : spread μ δ z = ⟨z.re + clampTo (δ z) (μ * (z.re - 1 / 2)),
      z.im + clampTo (δ z) (μ * (z.im - 1 / 2))⟩ := rfl
  have hc : (squareCentre : ℂ) = ⟨1 / 2, 1 / 2⟩ := rfl
  have hle : boxDist squareCentre z ≤ boxDist squareCentre (spread μ δ z) := by
    rw [e]
    simp only [boxDist]
    refine max_le_max ((key _).trans_eq ?_) ((key _).trans_eq ?_) <;> congr 1 <;> ring
  have h1 := hδ (hle.trans hr)
  have habs : ∀ u, |u| ≤ boxDist squareCentre z → clampTo (δ z) (μ * u) = μ * u := fun u hu =>
    clampTo_of_abs_le (by
      rw [abs_mul, abs_of_nonneg hμ]
      exact (mul_le_mul_of_nonneg_left hu hμ).trans h1)
  have hre := habs (z.re - 1 / 2) (le_max_left _ _)
  have him := habs (z.im - 1 / 2) (le_max_right _ _)
  rw [e, hre, him]
  simp only [boxDist]
  rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 + μ)]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_)
  · rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + μ), ← abs_mul]
    congr 1
    ring
  · rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + μ), ← abs_mul]
    congr 1
    ring

end Published5.StringNet
