/-
A bound of the spinor on a flat neck which asks nothing at its ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.GradientBounds

/-!
# The spinor on a flat neck

On a flat neck the square `F` of the norm of the spinor of a monopole has Laplacian at least
`F² / 4 - r F`.  Multiplied by the square of a quadratic which vanishes at the edges of a slab
of width two it has a greatest value, so at the middle it is at most `4 r + 112`, whatever
happens at the ends of the neck.

## Main results

* `SeibergWitten.Cylinder.IsNeckMonopole.alphaSq_add_betaSq_le`: the bound.
-/

open scoped Topology ContDiff Quaternion
open Set Filter

noncomputable section

namespace SeibergWitten.Cylinder

variable {r ℓ R : ℝ} {Lat : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
  {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The Laplacian of a product. -/
theorem laplacian_mul {f g : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (y : Fin 3 → ℝ) : ∑ k, axisDeriv k (axisDeriv k fun z => f z * g z) y =
      (∑ k, axisDeriv k (axisDeriv k f) y) * g y + 2 * ∑ k, axisDeriv k f y * axisDeriv k g y +
        f y * ∑ k, axisDeriv k (axisDeriv k g) y := by
  have hf1 := hf.differentiable two_ne_zero
  have hg1 := hg.differentiable two_ne_zero
  have hf2 := fun k => (contDiff_axisDeriv (m := 1) hf (by norm_num) k).differentiable one_ne_zero
  have hg2 := fun k => (contDiff_axisDeriv (m := 1) hg (by norm_num) k).differentiable one_ne_zero
  simp only [axisDeriv_mul hf1 hg1,
    axisDeriv_add ((hf2 _).fun_mul hg1) (hf1.fun_mul (hg2 _)), axisDeriv_mul (hf2 _) hg1,
    axisDeriv_mul hf1 (hg2 _), Fin.sum_univ_three]
  ring

/-- **The spinor is bounded at distance one from the ends**, by `r` alone. -/
theorem IsNeckMonopole.alphaSq_add_betaSq_le (h : IsNeckMonopole r ℓ Lat ψ a)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    (hr : 0 ≤ r) {x : Fin 3 → ℝ} (hx : |x 2| + 1 < ℓ) :
    alphaSq (ψ x) + betaSq (ψ x) ≤ 4 * r + 112 := by
  obtain ⟨ha2, hb2⟩ := h.contDiff_two_squares
  set F : (Fin 3 → ℝ) → ℝ := fun y => alphaSq (ψ y) + betaSq (ψ y)
  have hF : ContDiff ℝ 2 F := ha2.add hb2
  set χ := slabQuad (x 2) 1 0 (-1)
  have hχ : ContDiff ℝ 2 χ := contDiff_slabQuad ..
  have hχy : ∀ y : Fin 3 → ℝ, χ y = 1 - (y 2 + -x 2) * (y 2 + -x 2) := fun y => by
    simp only [χ, slabQuad]
    ring
  have hχ1 : ∀ k, axisDeriv k χ = fun y => if k = 2 then -2 * (y 2 + -x 2) else 0 := fun k => by
    have hc : Differentiable ℝ fun y : Fin 3 → ℝ => y 2 := by fun_prop
    rw [show χ = fun y => 1 + -1 * ((y 2 + -x 2) * (y 2 + -x 2)) from
        funext fun y => by rw [hχy]; ring,
      axisDeriv_add (differentiable_const _) (((hc.add_const _).fun_mul (hc.add_const _)).const_mul _),
      axisDeriv_mul (differentiable_const _) ((hc.add_const _).fun_mul (hc.add_const _)),
      axisDeriv_mul (hc.add_const _) (hc.add_const _),
      axisDeriv_add hc (differentiable_const _), axisDeriv_coord, axisDeriv_const, axisDeriv_const,
      axisDeriv_const]
    funext y
    by_cases hk : k = 2 <;> simp [hk]
    ring
  have hχ0 : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (x 2 - 1) (x 2 + 1) → 0 ≤ χ y ∧ χ y ≤ 1 := fun y hy => by
    rw [hχy]
    constructor <;> nlinarith [hy.1, hy.2]
  have hpos : ∀ y, 0 ≤ F y := fun y => by
    simp only [F, alphaSq, betaSq]
    positivity
  have hrr : 0 ≤ 4 * r + 112 := by linarith
  have key := le_of_slab_maximum hbox (F := fun y => χ y * χ y * F y)
    ((hχ.mul hχ).mul hF) (z₀ := x 2 - 1) (z₁ := x 2 + 1) (B := 4 * r + 112)
    (fun l hl hl2 y _ => by
      simp [χ, F, slabQuad, hl2, (h.periodic l hl hl2 y).1, (h.periodic l hl hl2 y).2])
    (fun y hy => by
      have h0 : χ y = 0 := by
        rw [hχy]
        rcases hy with e | e <;> rw [e] <;> ring
      simpa [h0] using hrr)
    (fun y hy hcrit hΔ => ?_) (x := x) ⟨by linarith, by linarith⟩
  · simpa [hχy, F] using key
  have hyn : |y 2| < ℓ := abs_lt.2 ⟨by linarith [hy.1, neg_abs_le (x 2)],
    by linarith [hy.2, le_abs_self (x 2)]⟩
  obtain ⟨hc0, hc1⟩ := hχ0 y ⟨hy.1.le, hy.2.le⟩
  set t := y 2 + -x 2
  have ht : t * t ≤ 1 := by
    have := hχy y
    nlinarith
  -- the test of the first derivatives
  have h2 : ∀ k, axisDeriv k (fun z => χ z * χ z * F z) y =
      2 * χ y * axisDeriv k χ y * F y + χ y * χ y * axisDeriv k F y := fun k => by
    rw [axisDeriv_mul ((hχ.mul hχ).differentiable two_ne_zero) (hF.differentiable two_ne_zero),
      axisDeriv_mul (hχ.differentiable two_ne_zero) (hχ.differentiable two_ne_zero)]
    ring
  have hcross : χ y * χ y * axisDeriv 2 F y = 4 * χ y * t * F y := by
    have := (h2 2).symm.trans (hcrit 2)
    simp only [hχ1, if_true] at this
    linarith
  have hsq : ∑ k, axisDeriv k χ y * axisDeriv k χ y = 4 * (t * t) := by
    simp only [hχ1, Fin.sum_univ_three]
    simp
    ring
  have hmix : ∑ k, axisDeriv k (fun z => χ z * χ z) y * axisDeriv k F y =
      -4 * χ y * t * axisDeriv 2 F y := by
    simp only [axisDeriv_mul (hχ.differentiable two_ne_zero) (hχ.differentiable two_ne_zero), hχ1,
      Fin.sum_univ_three]
    simp
    ring
  rw [laplacian_mul (hχ.mul hχ) hF, laplacian_mul hχ hχ, hsq, hmix,
    show ∑ k, axisDeriv k (axisDeriv k χ) y = 2 * -1 from laplacian_slabQuad _ _ _ _ y] at hΔ
  have hΔF : F y * F y / 4 - r * F y ≤ ∑ k, axisDeriv k (axisDeriv k F) y := by
    rw [show F = fun z => alphaSq (ψ z) + betaSq (ψ z) from rfl, laplacian_add ha2 hb2,
      h.laplacian_alphaSq hyn, h.laplacian_betaSq hyn]
    have hA := covSq_nonneg (A := halfForm a) (u := fun z => spinorAlpha (ψ z)) y
    have hB := covSq_nonneg (A := halfForm a) (u := fun z => spinorBeta (ψ z)) y
    have hb : 0 ≤ r * betaSq (ψ y) := mul_nonneg hr (by unfold betaSq; positivity)
    ring_nf
    linarith
  have hm := mul_le_mul_of_nonneg_left hΔF (mul_self_nonneg (χ y))
  have hcross' : -8 * χ y * t * axisDeriv 2 F y * χ y = -32 * χ y * (t * t) * F y := by
    linear_combination (-8 * t) * hcross
  by_contra hB
  rw [not_le] at hB
  have hFp : 0 < F y := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) (hpos y), mul_zero] at hB
    linarith
  have hχp : 0 < χ y := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) hc0] at hB
    simp at hB
    linarith
  -- divide by `F y > 0` after multiplying by `χ y`
  have hfin : χ y * F y * (χ y * χ y * F y / 4 - r * (χ y * χ y) - 24 * (t * t) - 4 * χ y) ≤ 0 := by
    nlinarith [hΔ, hm, hcross', mul_le_mul_of_nonneg_left hΔ hχp.le,
      mul_le_mul_of_nonneg_left hm hχp.le]
  have hneg := nonpos_of_mul_nonpos_right hfin (mul_pos hχp hFp)
  nlinarith [mul_le_mul hc1 hc1 hc0 zero_le_one]

end SeibergWitten.Cylinder
