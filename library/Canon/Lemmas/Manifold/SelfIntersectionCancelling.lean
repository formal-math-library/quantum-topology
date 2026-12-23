/-
An immersed plane in four-space with two double points of opposite sign.
-/
import Canon.Lemmas.Manifold.SelfIntersectionSign

/-!
# An immersed plane with two cancelling double points

The plane `(x, y) ↦ (x², y, x⁵ - 5x³ + 4x, x y)` of four-space has two double points, from
`x = ±1` and from `x = ±2` on the axis `y = 0`, and their signs are `1` and `-1`.
-/

open scoped Manifold
open Module Function

noncomputable section

namespace Manifold

namespace WhitneyPlane

/-- The odd polynomial `x⁵ - 5x³ + 4x`, with simple zeros at `0`, `±1` and `±2`. -/
def quintic (x : ℝ) : ℝ := x * x * x * x * x - 5 * (x * x * x) + 4 * x

/-- The immersed plane with two double points. -/
def cancellingPlane (p : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((p.1 * p.1, p.2), (quintic p.1, p.1 * p.2))

/-- The differential of `cancellingPlane`. -/
def cancellingDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (((2 * p.1) • X).prod Y).prod
    (((5 * (p.1 * p.1 * p.1 * p.1) - 15 * (p.1 * p.1) + 4) • X).prod (p.2 • X + p.1 • Y))

theorem hasFDerivAt_cancellingPlane (p : ℝ × ℝ) :
    HasFDerivAt cancellingPlane (cancellingDeriv p) p := by
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := ((hx.mul hx).prodMk hy).prodMk
    (((((((hx.mul hx).mul hx).mul hx).mul hx).sub (((hx.mul hx).mul hx).const_mul 5)).add
      (hx.const_mul 4)).prodMk (hx.mul hy))
  refine h.congr_fderiv ?_
  ext <;> simp [cancellingDeriv] <;> ring

/-- The only double points come from `x = ±1` and from `x = ±2` on the axis. -/
theorem cancellingPlane_eq {a b : ℝ × ℝ} (hne : a ≠ b)
    (h : cancellingPlane a = cancellingPlane b) :
    (a = (1, 0) ∧ b = (-1, 0)) ∨ (a = (-1, 0) ∧ b = (1, 0)) ∨
      (a = (2, 0) ∧ b = (-2, 0)) ∨ (a = (-2, 0) ∧ b = (2, 0)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  simp only [cancellingPlane, quintic, Prod.mk.injEq] at h
  obtain ⟨⟨h1, hy⟩, h3, h4⟩ := h
  subst hy
  have hx : x' = -x := by
    rcases mul_self_eq_mul_self_iff.1 h1 with h | h
    · exact absurd (by rw [h]) hne
    · linarith
  subst hx
  have hx0 : x ≠ 0 := fun h0 => hne (by simp [h0])
  have hy0 : y = 0 := by
    have : x * y = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hx0
  subst hy0
  have hroot : x * ((x - 1) * (x + 1) * ((x - 2) * (x + 2))) = 0 := by
    linear_combination h3 / 2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hroot).resolve_left hx0) with h | h <;>
    rcases mul_eq_zero.1 h with h' | h'
  · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
  · exact Or.inr (Or.inl ⟨by simp; linarith, by simp; linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simp; linarith, by simp; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp; linarith, by simp; linarith⟩))

/-- At `(a, 0)` and `(-a, 0)` the determinant of the two differentials is `-8 a² q'(a)`, with
`q` the quintic. -/
theorem det_cancellingDeriv (a : ℝ) :
    LinearMap.det (LinearMap.coprod
      (cancellingDeriv (a, 0) : ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ))
      (cancellingDeriv (-a, 0) : ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ))) =
      -8 * (a * a) * (5 * (a * a * a * a) - 15 * (a * a) + 4) := by
  rw [← LinearMap.det_toMatrix
    (((Basis.finTwoProd ℝ).prod (Basis.finTwoProd ℝ)).reindex finSumFinEquiv),
    Matrix.det_succ_row_zero]
  have e0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
  have e2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
  have e3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.coe_reindex, Function.comp_apply,
    Matrix.det_fin_zero, Fin.succ_zero_eq_one, Fin.sum_univ_zero]
  simp [Fin.succAbove, cancellingDeriv, e0, e1, e2, e3]
  ring

/-- The sign of the double point at `±1` is `1`. -/
theorem intersectionSign_cancellingPlane_one :
    intersectionSign oPlane oPlane oFour cancellingPlane cancellingPlane (1, 0) (-1, 0) = 1 := by
  unfold oPlane oFour
  rw [intersectionSign_model_prod _ _ _ _ _ _ (by norm_num [cancellingPlane, quintic]),
    sumDeriv_model (hasFDerivAt_cancellingPlane _) (hasFDerivAt_cancellingPlane _),
    det_cancellingDeriv, sign_pos (by norm_num)]
  rfl

/-- The sign of the double point at `±2` is `-1`. -/
theorem intersectionSign_cancellingPlane_two :
    intersectionSign oPlane oPlane oFour cancellingPlane cancellingPlane (2, 0) (-2, 0) = -1 := by
  unfold oPlane oFour
  rw [intersectionSign_model_prod _ _ _ _ _ _ (by norm_num [cancellingPlane, quintic]),
    sumDeriv_model (hasFDerivAt_cancellingPlane _) (hasFDerivAt_cancellingPlane _),
    det_cancellingDeriv, sign_neg (by norm_num)]
  rfl

open scoped Classical in
/-- A sum over the ordered pairs of distinct points of a function of their signs that vanishes at
`0` has only the four ordered double points as terms. -/
theorem finsum_cancellingPlane (φ : ℤ → ℤ) (hφ : φ 0 = 0) :
    (∑ᶠ p : (ℝ × ℝ) × (ℝ × ℝ), if p.1 = p.2 then 0
      else φ (intersectionSign oPlane oPlane oFour cancellingPlane cancellingPlane p.1 p.2)) =
      2 * φ 1 + 2 * φ (-1) := by
  have hA : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h1 : ((1 : ℝ), (0 : ℝ)) ≠ (-1, 0) := by norm_num
  have h2 : ((2 : ℝ), (0 : ℝ)) ≠ (-2, 0) := by norm_num
  rw [finsum_eq_sum_of_support_subset _
    (s := {(((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))), ((-1, 0), (1, 0)),
      (((2 : ℝ), (0 : ℝ)), ((-2 : ℝ), (0 : ℝ))), ((-2, 0), (2, 0))}) (fun p hp => ?_)]
  · rw [Finset.sum_insert (by norm_num [Prod.ext_iff]), Finset.sum_insert (by norm_num [Prod.ext_iff]),
      Finset.sum_pair (by norm_num [Prod.ext_iff]),
      if_neg h1, if_neg h1.symm, if_neg h2, if_neg h2.symm,
      intersectionSign_symm_of_finrank_eq_two hA oPlane oFour cancellingPlane (1, 0) (-1, 0),
      intersectionSign_symm_of_finrank_eq_two hA oPlane oFour cancellingPlane (2, 0) (-2, 0),
      intersectionSign_cancellingPlane_one, intersectionSign_cancellingPlane_two]
    ring
  · rw [Function.mem_support] at hp
    split_ifs at hp with h
    · exact absurd rfl hp
    · have hs : intersectionSign oPlane oPlane oFour cancellingPlane cancellingPlane p.1 p.2 ≠ 0 :=
        fun h0 => hp (by rw [h0, hφ])
      rcases cancellingPlane_eq h (intersectionSign_ne_zero_iff.1 hs).1 with
        ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [Prod.ext_iff, e, e']

end WhitneyPlane

end Manifold
