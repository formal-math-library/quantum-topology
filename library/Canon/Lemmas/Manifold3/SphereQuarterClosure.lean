/-
The closures of the four regions of two great circles on the sphere.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircles

/-!
# Closures of the regions of two great circles

Two great circles cut the sphere into four regions with corners at the two poles.

* `Manifold3.poles_subset_closure_sphereQuarter`: the closure of each region contains the poles.
* `Manifold3.closure_sphereQuarter_inter_closure`: the closures of two opposite regions meet in the
  poles only.
-/

open Set Complex HeegaardFloer

namespace Manifold3

/-- The poles lie in the closure of each of the four regions of two great circles. -/
theorem poles_subset_closure_sphereQuarter (k : ZMod 4) :
    {polePoint 0, sphereFlip (polePoint 0)} ⊆ closure (sphereQuarter k) := by
  have h (k : ZMod 4) : polePoint 0 ∈ closure (sphereQuarter k) := by
    have hc : Continuous fun t : ℝ => polePoint (t * ((1 + I) * I ^ k.val)) :=
      continuous_polePoint.comp (by fun_prop)
    have h₀ : (0 : ℝ) ∈ closure (Ioo 0 (1 / 2)) := by
      rw [closure_Ioo (by norm_num)]
      exact left_mem_Icc.2 (by norm_num)
    have h₁ := hc.continuousWithinAt.mem_closure h₀ (t := sphereQuarter k) fun t ht => ?_
    · simpa using h₁
    have hI : I ^ k.val * (-I) ^ k.val = 1 := by
      rw [← mul_pow]
      simp
    have hz : (t * ((1 + I) * I ^ k.val)) * (-I) ^ k.val = t + t * I := by
      rw [mul_assoc, mul_assoc, hI]
      ring
    refine polePoint_mem_sphereQuarter ?_ ?_ ?_
    · have hn : ‖(1 + I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
      rw [norm_mul, norm_mul, norm_pow, norm_I, one_pow, mul_one, norm_real,
        Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.1, ht.2]
    · rw [hz]
      simpa using ht.1
    · rw [hz]
      simpa using ht.1
  rintro p (rfl | rfl)
  · exact h k
  · refine map_mem_closure continuous_sphereFlip (h (1 - k)) fun q hq => ?_
    simpa using sphereFlip_mem_sphereQuarter hq

/-- The closures of two opposite regions of two great circles meet in the poles only. -/
theorem closure_sphereQuarter_inter_closure (k : ZMod 4) :
    closure (sphereQuarter k) ∩ closure (sphereQuarter (k + 2)) =
      {polePoint 0, sphereFlip (polePoint 0)} := by
  refine Subset.antisymm (fun q ⟨h₁, h₂⟩ => (fst_eq_zero_iff q).1 ?_)
    (subset_inter (poles_subset_closure_sphereQuarter k)
      (poles_subset_closure_sphereQuarter (k + 2)))
  have hle (j : ZMod 4) (h : q ∈ closure (sphereQuarter j)) :
      0 ≤ ((q : ℂ × ℝ).1 * (-I) ^ j.val).re ∧ 0 ≤ ((q : ℂ × ℝ).1 * (-I) ^ j.val).im := by
    have hf : Continuous fun q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} =>
        (q : ℂ × ℝ).1 * (-I) ^ j.val := by fun_prop
    exact ⟨closure_lt_subset_le continuous_const (continuous_re.comp hf)
      (closure_mono (fun _ hq => hq.1) h), closure_lt_subset_le continuous_const
      (continuous_im.comp hf) (closure_mono (fun _ hq => hq.2) h)⟩
  have h₃ := hle k h₁
  have h₄ := hle (k + 2) h₂
  have hI : (-I) ^ (k + 2).val = -(-I) ^ k.val := by
    rw [pow_val_add_of_pow_four (by rw [neg_pow, I_pow_four]; norm_num),
      show (2 : ZMod 4).val = 2 from rfl]
    simp
  rw [hI, mul_neg, neg_re, neg_im] at h₄
  have h₀ : (q : ℂ × ℝ).1 * (-I) ^ k.val = 0 :=
    Complex.ext (le_antisymm (neg_nonneg.1 h₄.1) h₃.1) (le_antisymm (neg_nonneg.1 h₄.2) h₃.2)
  exact (mul_eq_zero.1 h₀).resolve_right (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero))

end Manifold3
