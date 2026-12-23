/-
The functions `a x² + c` on the line, as framed functions.
-/
import Canon.Lemmas.Published5.FoldFunction

/-!
# Parabolas as framed functions

The function `a x² + c` has one critical point, of index `0` for `a > 0` and of index `1` for `a <
0`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FramedFunction

variable {a c : ℝ} {x : EuclideanSpace ℝ (Fin 1)}

/-- The function `a x² + c` on the line. -/
def parabolaFun (a c : ℝ) : C^∞⟮𝓡 1, EuclideanSpace ℝ (Fin 1); 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => a * x 0 ^ 2 + c,
    ((contDiff_const.mul (lineCoord.contDiff.pow 2)).add contDiff_const).contMDiff⟩

theorem fderiv_parabolaFun (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (parabolaFun a c) x = (2 * a * x 0) • lineCoord := by
  have h := lineCoord.hasFDerivAt (x := x)
  refine HasFDerivAt.fderiv (f := fun x => a * lineCoord x ^ 2 + c)
    ((((h.pow 2).const_mul a).add_const c).congr_fderiv ?_)
  ext v
  simp [lineCoord_apply]
  ring

theorem fderiv_fderiv_parabolaFun (x u v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (parabolaFun a c)) x u v = 2 * a * (u 0 * v 0) := by
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => (2 * a * lineCoord x) • lineCoord)
      _ x := ((lineCoord.hasFDerivAt (x := x)).const_mul (2 * a)).smul_const lineCoord
  rw [funext fderiv_parabolaFun, HasFDerivAt.fderiv (f := fun x : EuclideanSpace ℝ (Fin 1) =>
    (2 * a * x 0) • lineCoord) h]
  simp [lineCoord_apply]
  ring

theorem isRegularPoint_parabolaFun_iff (ha : a ≠ 0) :
    IsRegularPoint (𝓡 1) 𝓘(ℝ) (parabolaFun a c) x ↔ x 0 ≠ 0 := by
  refine (isRegularPoint_iff_fderiv_ne_zero
    ((parabolaFun a c).contMDiff.contDiff.differentiable (by simp) x)).trans (not_congr ?_)
  rw [fderiv_parabolaFun, smul_eq_zero, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero ha)]
  refine or_iff_left fun h => ?_
  have h1 := congrArg (fun L : _ →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
  simp [lineCoord_apply] at h1

theorem morseIndex_parabolaFun (x : EuclideanSpace ℝ (Fin 1)) :
    morseIndex (𝓡 1) (parabolaFun a c) x = if a < 0 then 1 else 0 := by
  rw [morseIndex_eq_morseIndexB]
  split_ifs with h
  · rw [morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => ?_,
      finrank_euclideanSpace_fin]
    rw [chartHessian_eq_fderiv_fderiv, fderiv_fderiv_parabolaFun]
    have h1 : u 0 ≠ 0 := fun h1 => hu (by ext i; rw [Subsingleton.elim i 0, h1]; rfl)
    exact mul_neg_of_neg_of_pos (by linarith) (mul_self_pos.2 h1)
  · refine morseIndex_eq_zero_of_nonneg fun u => ?_
    rw [chartHessian_eq_fderiv_fderiv, fderiv_fderiv_parabolaFun]
    exact mul_nonneg (by linarith [not_lt.1 h]) (mul_self_nonneg _)

theorem isNondegenerateCriticalPoint_parabolaFun (ha : a ≠ 0) (hx : x 0 = 0) :
    IsNondegenerateCriticalPoint (𝓡 1) (parabolaFun a c) x := by
  rw [isNondegenerateCriticalPoint_iff_fderiv_ne]
  refine ⟨by rw [fderiv_parabolaFun, hx, mul_zero, zero_smul], fun u hu => ⟨u, ?_⟩⟩
  rw [fderiv_fderiv_parabolaFun]
  have h1 : u 0 ≠ 0 := fun h1 => hu (by ext i; rw [Subsingleton.elim i 0, h1]; rfl)
  exact mul_ne_zero (mul_ne_zero two_ne_zero ha) (mul_self_ne_zero.2 h1)

/-- The framed function `a x² + c`.  The framing at a maximum has the sign `σ`. -/
def parabola (σ a c : ℝ) (hσ : σ ^ 2 = 1) (ha : a ≠ 0) :
    FramedFunction (𝓡 1) (EuclideanSpace ℝ (Fin 1)) where
  toFun := parabolaFun a c
  isGeneralizedMorse x := by
    by_cases hx : x 0 = 0
    · exact Or.inr ⟨BoundarylessManifold.isInteriorPoint,
        Or.inl (isNondegenerateCriticalPoint_parabolaFun ha hx)⟩
    · exact Or.inl ((isRegularPoint_parabolaFun_iff ha).2 hx)
  frame _ _ _ := EuclideanSpace.single 0 (σ / √(-a))
  hessian_frame x _ i j := by
    have hi : (i : ℕ) < if a < 0 then 1 else 0 := i.2.trans_eq (morseIndex_parabolaFun x)
    have hj : (j : ℕ) < if a < 0 then 1 else 0 := j.2.trans_eq (morseIndex_parabolaFun x)
    have ha' : a < 0 := by
      by_contra ha'
      rw [if_neg ha'] at hi
      exact absurd hi (Nat.not_lt_zero _)
    rw [if_pos ha'] at hi hj
    rw [if_pos (Fin.ext (by omega)), hessian_eq_fderiv, fderiv_fderiv_parabolaFun]
    have h2 : √(-a) ^ 2 = -a := Real.sq_sqrt (by linarith)
    simp only [PiLp.single_apply, if_true]
    rw [← sq, div_pow, h2, hσ]
    field_simp

variable {σ : ℝ} {hσ : σ ^ 2 = 1}

/-- At its critical point a parabola is `k`-typical if and only if `k` is at least the index. -/
theorem isKTypicalAt_parabola_iff (ha : a ≠ 0) (hx : x 0 = 0) {k : ℤ} :
    (parabola σ a c hσ ha).IsKTypicalAt k x ↔ (if a < 0 then 1 else 0 : ℤ) ≤ k := by
  have h1 : (morseIndex (𝓡 1) (parabolaFun a c) x : ℤ) = if a < 0 then 1 else 0 := by
    rw [morseIndex_parabolaFun]
    split_ifs <;> rfl
  have h2 := isNondegenerateCriticalPoint_parabolaFun (c := c) ha hx
  refine ⟨fun h => ?_, fun h _ => Or.inl ⟨h2, h1.trans_le h⟩⟩
  rcases h ((isRegularPoint_parabolaFun_iff ha).not.2 (not_not.2 hx)) with ⟨-, h3⟩ | ⟨j, -, h3⟩
  · exact h1.symm.trans_le h3
  · exact (not_isNondegenerateCriticalPoint_of_isBirthDeathPoint h3 h2).elim

/-- A parabola is `k`-typical if and only if `k` is at least the index of its critical point. -/
theorem isKTypical_parabola_iff (ha : a ≠ 0) {k : ℤ} :
    (parabola σ a c hσ ha).IsKTypical k ↔ (if a < 0 then 1 else 0 : ℤ) ≤ k :=
  ⟨fun h => (isKTypicalAt_parabola_iff ha (x := 0) rfl).1 (h 0), fun h _ hx =>
    (isKTypicalAt_parabola_iff ha
      (not_not.1 ((isRegularPoint_parabolaFun_iff ha).not.1 hx))).2 h hx⟩

/-- The framing vector of a parabola at a maximum. -/
theorem framingVector_parabola_zero (ha : a ≠ 0) (h : a < 0) :
    (parabola σ a c hσ ha).framingVector 0 0 = EuclideanSpace.single 0 (σ / √(-a)) :=
  (parabola σ a c hσ ha).framingVector_eq_frame
    ((isRegularPoint_parabolaFun_iff ha).not.2 (not_not.2 rfl))
    (by rw [show morseIndex (𝓡 1) (parabola σ a c hσ ha).toFun 0 = _ from morseIndex_parabolaFun 0,
          if_pos h]
        exact one_pos)

section Arc

/-- The point of the parabola `t = a v² + c` in the plane over `v`. -/
def arcPoint (a c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) :=
  lineCoord y • EuclideanSpace.single (Sum.inl 0) 1 +
    parabolaFun a c y • EuclideanSpace.single (Sum.inr 0) 1

/-- The projection of the plane to the line of the coordinate `v`. -/
def arcProj : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj (Sum.inl 0)).smulRight (EuclideanSpace.single 0 1)

theorem contDiff_arcPoint : ContDiff ℝ ∞ (arcPoint a c) :=
  (lineCoord.contDiff.smul contDiff_const).add
    ((parabolaFun a c).contMDiff.contDiff.smul contDiff_const)

theorem arcPoint_inl : arcPoint a c x (Sum.inl 0) = x 0 := by
  simp [arcPoint, lineCoord_apply]

theorem arcPoint_inr : arcPoint a c x (Sum.inr 0) = parabolaFun a c x := by
  simp [arcPoint]

theorem fderiv_arcPoint (u : EuclideanSpace ℝ (Fin 1)) : fderiv ℝ (arcPoint a c) x u =
    u 0 • EuclideanSpace.single (Sum.inl 0) 1 +
      fderiv ℝ (parabolaFun a c) x u • EuclideanSpace.single (Sum.inr 0) 1 := by
  have h := (parabolaFun a c).contMDiff.contDiff.differentiable (by simp) x
  exact congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => L u)
    ((lineCoord.hasFDerivAt.smul_const _).add (h.hasFDerivAt.smul_const _)).fderiv

theorem arcProj_arcPoint : arcProj (arcPoint a c x) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [arcProj, arcPoint_inl]

/-- The points of the parabola are those that the projection and the section fix. -/
theorem arcPoint_arcProj_iff {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))} :
    arcPoint a c (arcProj v) = v ↔ v (Sum.inr 0) = a * v (Sum.inl 0) ^ 2 + c := by
  have h : parabolaFun a c (arcProj v) = a * v (Sum.inl 0) ^ 2 + c := by
    change a * arcProj v 0 ^ 2 + c = _
    simp [arcProj]
  refine ⟨fun h1 => by rw [← h, ← arcPoint_inr, h1], fun h1 => ?_⟩
  ext i
  rcases i with i | i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [arcPoint_inl]
    simp [arcProj]
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [arcPoint_inr, h, h1]

end Arc

end Manifold.FramedFunction
