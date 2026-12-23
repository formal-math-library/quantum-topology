import Canon.Lemmas.Manifold.QuadrantCritical

/-!
# Restrictions to the quadrant: smoothness, critical points of quadratic polynomials

Further facts about the restriction to `ℝ^n_+` of a function on `ℝ^n`, used to test notions of
Morse function on manifolds with corners: such a restriction is smooth, the cone-critical points
of a quadratic polynomial on `ℝ²_+` are read off its two partial derivatives, and at a critical
point with non-zero derivative and a single vanishing coordinate the kernel of the derivative is
the tangent space of the boundary stratum.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.QuadrantModel

variable {n : ℕ}

/-- The restriction to `ℝ^n_+` of a smooth function on `ℝ^n` is smooth. -/
theorem contMDiff_comp_val {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanQuadrant n => F q.1) :=
  hF.contMDiff.comp (modelWithCornersEuclideanQuadrant n).contMDiff

/-- A smooth function on `ℝ^n` is differentiable, and so is its derivative. -/
theorem differentiable_fderiv_of_contDiff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F) : Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) :=
  ⟨hF.differentiable (by simp),
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)⟩

/-- The polynomial `quad a b c d e` is smooth. -/
theorem contDiff_quad (a b c d e : ℝ) : ContDiff ℝ ∞ (quad a b c d e) := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold quad
  fun_prop

/-- The derivative of `quad a b c d e` vanishes at `x` exactly when both partial derivatives
do. -/
theorem fderiv_quad_eq_zero_iff (a b c d e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (quad a b c d e) x = 0 ↔
      a + 2 * c * x 0 + d * x 1 = 0 ∧ b + d * x 0 + 2 * e * x 1 = 0 := by
  have hs := fderiv_quad_single a b c d e x
  constructor
  · intro h
    rw [h] at hs
    exact ⟨hs.1.symm, hs.2.symm⟩
  · intro h
    ext v
    rw [clm_apply_eq_sum, Fin.sum_univ_two, hs.1, hs.2, h.1, h.2]
    simp

/-- The critical points of `a x + b y + c x² + d x y + e y²` on the quadrant `ℝ²_+`, in terms of
the partial derivatives `A = a + 2c x + d y` and `B = b + d x + 2e y`: the partial along a
coordinate that does not vanish at the point is zero, and the others have one sign. -/
theorem isConeCriticalPoint_quad_iff (a b c d e : ℝ) (p : EuclideanQuadrant 2) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
        (fun q : EuclideanQuadrant 2 => quad a b c d e q.1) p ↔
      ((p.1 0 ≠ 0 → a + 2 * c * p.1 0 + d * p.1 1 = 0) ∧
          (p.1 1 ≠ 0 → b + d * p.1 0 + 2 * e * p.1 1 = 0)) ∧
        (((p.1 0 = 0 → 0 ≤ a + 2 * c * p.1 0 + d * p.1 1) ∧
            (p.1 1 = 0 → 0 ≤ b + d * p.1 0 + 2 * e * p.1 1)) ∨
          ((p.1 0 = 0 → a + 2 * c * p.1 0 + d * p.1 1 ≤ 0) ∧
            (p.1 1 = 0 → b + d * p.1 0 + 2 * e * p.1 1 ≤ 0))) := by
  have hs := fderiv_quad_single a b c d e p.1
  rw [isConeCriticalPoint_comp_val_iff p (differentiable_quad a b c d e _)]
  simp only [Fin.forall_fin_two, hs.1, hs.2]

/-- At a critical point `p` of the restriction of `F` to `ℝ^n_+` with `DF(p) ≠ 0` and at most
one vanishing coordinate, the kernel of `DF(p)` is the tangent space of the stratum through
`p`: the vectors `v` with `v_i = 0` for the `i` with `p_i = 0`. -/
theorem fderiv_apply_eq_zero_iff_of_subsingleton {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (p : EuclideanQuadrant n) (hF : DifferentiableAt ℝ F p.1)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
      (fun q : EuclideanQuadrant n => F q.1) p)
    (hne : fderiv ℝ F p.1 ≠ 0) (hs : {i | p.1 i = 0}.Subsingleton)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ F p.1 v = 0 ↔ ∀ i, p.1 i = 0 → v i = 0 := by
  have hint := ((isConeCriticalPoint_comp_val_iff p hF).1 hc).1
  obtain ⟨i, hi⟩ : ∃ i, fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hne ?_
    ext w
    rw [clm_apply_eq_sum]
    simp [hall]
  have hpi : p.1 i = 0 := by
    by_contra h
    exact hi (hint i h)
  have hsum : fderiv ℝ F p.1 v = v i * fderiv ℝ F p.1 (EuclideanSpace.single i 1) := by
    rw [clm_apply_eq_sum, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    by_cases hj : p.1 j = 0
    · exact absurd (hs hj hpi) hji
    · rw [hint j hj, mul_zero]
  rw [hsum]
  constructor
  · intro h j hj
    rw [hs hj hpi]
    exact (mul_eq_zero.1 h).resolve_right hi
  · intro h
    rw [h i hpi, zero_mul]

end Manifold.QuadrantModel
