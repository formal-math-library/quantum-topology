/-
The functions `x³ - t x` on the line, as framed functions.
-/
import Canon.Lemmas.Published5.FramedFunction

/-!
# The fold as a family of framed functions

For `t > 0` the function `x³ - t x` has two critical points, of index `1` and `0`, which come
together in a birth-death point for `t = 0`.  The framing at the critical point of index `1` may
point in the direction in which `x` increases or in the opposite one.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FramedFunction

/-- The coordinate of the line. -/
def lineCoord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem lineCoord_apply (x : EuclideanSpace ℝ (Fin 1)) : lineCoord x = x 0 := rfl

theorem contDiff_fold (t : ℝ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 3 - t * x 0 :=
  (lineCoord.contDiff.pow 3).sub (contDiff_const.mul lineCoord.contDiff)

/-- The function `x³ - t x` on the line. -/
def foldFun (t : ℝ) : C^∞⟮𝓡 1, EuclideanSpace ℝ (Fin 1); 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => x 0 ^ 3 - t * x 0, (contDiff_fold t).contMDiff⟩

variable {t : ℝ} {x : EuclideanSpace ℝ (Fin 1)}

theorem fderiv_foldFun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (foldFun t) x = (3 * x 0 ^ 2 - t) • lineCoord := by
  have h := lineCoord.hasFDerivAt (x := x)
  refine HasFDerivAt.fderiv (f := fun x => lineCoord x ^ 3 - t * lineCoord x)
    (((h.pow 3).sub (h.const_mul t)).congr_fderiv ?_)
  ext v
  simp [lineCoord_apply]
  ring

theorem fderiv_fderiv_foldFun (t : ℝ) (x u v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (foldFun t)) x u v = 6 * x 0 * (u 0 * v 0) := by
  have h := lineCoord.hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => (3 * lineCoord x ^ 2 - t) • lineCoord)
      _ x := (((h.pow 2).const_mul 3).sub_const t).smul_const lineCoord
  rw [funext (fderiv_foldFun t), HasFDerivAt.fderiv (f := fun x : EuclideanSpace ℝ (Fin 1) =>
    (3 * x 0 ^ 2 - t) • lineCoord) h1]
  simp [lineCoord_apply]
  ring

theorem isRegularPoint_foldFun_iff :
    IsRegularPoint (𝓡 1) 𝓘(ℝ) (foldFun t) x ↔ 3 * x 0 ^ 2 ≠ t := by
  refine (isRegularPoint_iff_fderiv_ne_zero
    ((contDiff_fold t).differentiable (by simp) x)).trans (not_congr ?_)
  change fderiv ℝ (foldFun t) x = 0 ↔ _
  rw [fderiv_foldFun, smul_eq_zero, sub_eq_zero]
  refine or_iff_left fun h => ?_
  have h1 := congrArg (fun L : _ →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
  simp [lineCoord_apply] at h1

theorem morseIndex_foldFun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    morseIndex (𝓡 1) (foldFun t) x = if x 0 < 0 then 1 else 0 := by
  rw [morseIndex_eq_morseIndexB]
  split_ifs with h
  · rw [morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => ?_,
      finrank_euclideanSpace_fin]
    rw [chartHessian_eq_fderiv_fderiv, fderiv_fderiv_foldFun]
    have h1 : u 0 ≠ 0 := fun h1 => hu (by ext i; rw [Subsingleton.elim i 0, h1]; rfl)
    exact mul_neg_of_neg_of_pos (by linarith) (mul_self_pos.2 h1)
  · refine morseIndex_eq_zero_of_nonneg fun u => ?_
    rw [chartHessian_eq_fderiv_fderiv, fderiv_fderiv_foldFun]
    exact mul_nonneg (by linarith [not_lt.1 h]) (mul_self_nonneg _)

/-- A basis of the line. -/
def lineBasis : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

theorem birthDeathNormalForm_lineBasis (x : EuclideanSpace ℝ (Fin 1)) :
    birthDeathNormalForm 0 0 (lineBasis.repr x) = x 0 ^ 3 := by
  simp [birthDeathNormalForm, morseNormalForm, lineBasis]

theorem isBirthDeathPoint_foldFun_zero : IsBirthDeathPoint (𝓡 1) (foldFun 0) 0 0 := by
  refine ⟨0, lineBasis, translation 0, mem_univ _, add_zero _, le_rfl, fun y _ => ?_⟩
  rw [show translation 0 y = y from zero_add y, birthDeathNormalForm_lineBasis]
  simp [foldFun]

theorem isNondegenerateCriticalPoint_foldFun (h : 3 * x 0 ^ 2 = t) (hx : x 0 ≠ 0) :
    IsNondegenerateCriticalPoint (𝓡 1) (foldFun t) x := by
  rw [isNondegenerateCriticalPoint_iff_fderiv_ne]
  refine ⟨by rw [fderiv_foldFun, h, sub_self, zero_smul], fun u hu => ⟨u, ?_⟩⟩
  rw [fderiv_fderiv_foldFun]
  have h1 : u 0 ≠ 0 := fun h1 => hu (by ext i; rw [Subsingleton.elim i 0, h1]; rfl)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hx) (mul_self_ne_zero.2 h1)

/-- The only birth-death point of the family is the origin for `t = 0`. -/
theorem eq_zero_of_isBirthDeathPoint_foldFun {j : ℕ}
    (h : IsBirthDeathPoint (𝓡 1) (foldFun t) x j) : t = 0 ∧ x = 0 ∧ j = 0 := by
  have h1 : 3 * x 0 ^ 2 = t := by
    by_contra h1
    exact (isRegularPoint_iff_fderiv_ne_zero ((contDiff_fold t).differentiable (by simp) x)).1
      (isRegularPoint_foldFun_iff.2 h1) (fderiv_eq_zero_of_isBirthDeathPoint h)
  have h2 : x 0 = 0 := by
    by_contra h2
    exact not_isNondegenerateCriticalPoint_of_isBirthDeathPoint h
      (isNondegenerateCriticalPoint_foldFun h1 h2)
  refine ⟨by rw [← h1, h2]; ring, by ext i; rw [Subsingleton.elim i 0, h2]; rfl, ?_⟩
  obtain ⟨n, e, -, -, -, hj, -⟩ := h
  have := Module.finrank_eq_card_basis e
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  omega

/-- The framed function `x³ - t x`.  The framing at the critical point of index `1` has the sign
`σ`. -/
def fold (σ t : ℝ) (hσ : σ ^ 2 = 1) : FramedFunction (𝓡 1) (EuclideanSpace ℝ (Fin 1)) where
  toFun := foldFun t
  isGeneralizedMorse x := by
    by_cases h : 3 * x 0 ^ 2 = t
    · refine Or.inr ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
      by_cases hx : x 0 = 0
      · obtain rfl : x = 0 := by ext i; rw [Subsingleton.elim i 0, hx]; rfl
        obtain rfl : t = 0 := by rw [← h, hx]; ring
        exact Or.inr ⟨0, isBirthDeathPoint_foldFun_zero⟩
      · exact Or.inl (isNondegenerateCriticalPoint_foldFun h hx)
    · exact Or.inl (isRegularPoint_foldFun_iff.2 h)
  frame x _ _ := EuclideanSpace.single 0 (σ / √(-3 * x 0))
  hessian_frame x _ i j := by
    have hi : (i : ℕ) < if x 0 < 0 then 1 else 0 := i.2.trans_eq (morseIndex_foldFun t x)
    have hj : (j : ℕ) < if x 0 < 0 then 1 else 0 := j.2.trans_eq (morseIndex_foldFun t x)
    have hx : x 0 < 0 := by
      by_contra hx
      rw [if_neg hx] at hi
      exact absurd hi (Nat.not_lt_zero _)
    rw [if_pos hx] at hi hj
    have hij : i = j := Fin.ext (by omega)
    rw [if_pos hij, hessian_eq_fderiv, fderiv_fderiv_foldFun]
    have h1 : (0 : ℝ) < -3 * x 0 := by linarith
    have h2 : √(-3 * x 0) ^ 2 = -3 * x 0 := Real.sq_sqrt h1.le
    simp only [PiLp.single_apply, if_true]
    rw [← sq, div_pow, hσ, h2]
    have h3 : x 0 ≠ 0 := hx.ne
    field_simp
    norm_num

variable {σ : ℝ} {hσ : σ ^ 2 = 1}

/-- The framing vector of the fold at a critical point of index `1`. -/
theorem framingVector_fold (h : 3 * x 0 ^ 2 = t) (hx : x 0 < 0) :
    (fold σ t hσ).framingVector x 0 = EuclideanSpace.single 0 (σ / √(-3 * x 0)) :=
  (fold σ t hσ).framingVector_eq_frame (isRegularPoint_foldFun_iff.not.2 (not_not.2 h))
    (by rw [show morseIndex (𝓡 1) (fold σ t hσ).toFun x = _ from morseIndex_foldFun t x, if_pos hx]
        exact one_pos)

/-- The fold has a framing vector only at the critical points of index `1`. -/
theorem of_framingVector_fold_ne_zero {i : ℕ} (h : (fold σ t hσ).framingVector x i ≠ 0) :
    3 * x 0 ^ 2 = t ∧ x 0 < 0 ∧ i = 0 := by
  by_contra hc
  refine h ((fold σ t hσ).framingVector_eq_zero fun hr hi => hc ?_)
  rw [show morseIndex (𝓡 1) (fold σ t hσ).toFun x = _ from morseIndex_foldFun t x] at hi
  have hx : x 0 < 0 := by
    by_contra hx
    rw [if_neg hx] at hi
    exact absurd hi (Nat.not_lt_zero _)
  rw [if_pos hx] at hi
  exact ⟨not_not.1 (isRegularPoint_foldFun_iff.not.1 hr), hx, by omega⟩

end Manifold.FramedFunction
