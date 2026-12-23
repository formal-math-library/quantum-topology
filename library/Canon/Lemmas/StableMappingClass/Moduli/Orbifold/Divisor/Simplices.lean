/-
Positive simplices of a product of the line with a complex vector space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.BallSimplex
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Line

/-!
# Positive simplices in a product

A positive simplex round `0` can be given an arbitrarily large weight at its first vertex, and
its barycentric coordinates are unique.  The staircase of a positive triangle and a positive
simplex whose first weight exceeds the first two of the triangle is a positive simplex.

## Main results

* `StableMappingClass.Moduli.exists_isPositiveSimplexAtZero_weights`: prescribed weights;
* `StableMappingClass.Moduli.eq_of_affine_eq`: uniqueness of the coordinates;
* `StableMappingClass.Moduli.isPositiveSimplexAtZero_stair`: the staircase.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- The matrix of the edge vectors of a simplex, in real coordinates. -/
def edgeMatrix (p : Fin (2 * d + 1) → (Fin d → ℂ)) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.of fun a c : Fin (2 * d) =>
    if c.val % 2 = 0 then (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).re
    else (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).im

/-- A positive simplex has a positive matrix of edges. -/
theorem det_edgeMatrix_pos {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : IsPositiveSimplexAtZero p) :
    0 < (edgeMatrix p).det :=
  hp.2.2

/-- **Any weights occur**: some positive simplex has `0` at the given coordinates. -/
theorem exists_isPositiveSimplexAtZero_weights (w : stdSimplex ℝ (Fin (2 * d + 1)))
    (hw : ∀ j, 0 < w j) :
    ∃ p : Fin (2 * d + 1) → (Fin d → ℂ), IsPositiveSimplexAtZero p ∧
      ∑ j, (w j : ℂ) • p j = 0 := by
  obtain ⟨q, hq, -, hdet⟩ := exists_isPositiveSimplexAtZero d
  set v := ∑ j, (w j : ℂ) • q j
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ ∀ j, (c : ℂ) • (q j - v) ∈ Metric.ball 0 1 := by
    have h : ∀ j, ∀ᶠ c : ℝ in nhds 0, (c : ℂ) • (q j - v) ∈ Metric.ball (0 : Fin d → ℂ) 1 :=
      fun j => ((Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)).eventually
        (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨c, hc, hcb⟩ := ((Filter.eventually_all.2 h).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
    exact ⟨c, hcb, hc⟩
  have hsum : ∑ j, (w j : ℂ) • ((c : ℂ) • (q j - v)) = 0 := by
    simp only [smul_comm _ (c : ℂ), ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ← Complex.ofReal_sum, stdSimplex.sum_eq_one, Complex.ofReal_one, one_smul]
    simp [v]
  refine ⟨fun j => (c : ℂ) • (q j - v), ⟨hcb, ⟨w, hw, stdSimplex.sum_eq_one w, hsum⟩, ?_⟩, hsum⟩
  change 0 < (edgeMatrix fun j => (c : ℂ) • (q j - v)).det
  have : (edgeMatrix fun j => (c : ℂ) • (q j - v)) = c • edgeMatrix q := by
    ext a b
    simp only [edgeMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, mul_ite]
  rw [this, Matrix.det_smul]
  exact mul_pos (pow_pos hc _) hdet

/-- **Barycentric coordinates in a positive simplex are unique.** -/
theorem eq_of_affine_eq {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {x y : stdSimplex ℝ (Fin (2 * d + 1))}
    (h : SingularSimplex.affine p x = SingularSimplex.affine p y) : x = y := by
  set z : Fin (2 * d + 1) → ℝ := fun j => x j - y j with hz
  have hsum : z 0 + ∑ a : Fin (2 * d), z a.succ = 0 := by
    rw [← Fin.sum_univ_succ (f := z)]
    simp [hz, Finset.sum_sub_distrib, stdSimplex.sum_eq_one]
  have hzp : ∀ i, ∑ a : Fin (2 * d), (z a.succ : ℂ) * (p a.succ i - p 0 i) = 0 := fun i => by
    have h1 : ∑ j, (z j : ℂ) * p j i = 0 := by
      have h2 := congrFun h i
      simp only [SingularSimplex.affine_apply, Finset.sum_apply, Pi.smul_apply,
        Complex.real_smul] at h2
      simp [hz, sub_mul, Finset.sum_sub_distrib, h2]
    rw [Fin.sum_univ_succ] at h1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [eq_neg_of_add_eq_zero_right hsum, Complex.ofReal_neg]
    linear_combination h1
  have hvec : Matrix.vecMul (fun a => z a.succ) (edgeMatrix p) = 0 := by
    funext c
    have hre := congrArg Complex.re (hzp ⟨c.val / 2, by omega⟩)
    have him := congrArg Complex.im (hzp ⟨c.val / 2, by omega⟩)
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.zero_re, Complex.zero_im] at hre him
    simp only [Matrix.vecMul, dotProduct, edgeMatrix, Matrix.of_apply, Pi.zero_apply]
    split_ifs
    · exact hre
    · exact him
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero (det_edgeMatrix_pos hp).ne' hvec
  have hsucc : ∀ a : Fin (2 * d), z a.succ = 0 := congrFun h0
  refine Subtype.ext (funext fun j => sub_eq_zero.1 (?_ : z j = 0))
  refine Fin.cases ?_ hsucc j
  simpa [hsucc] using hsum

/-- The vertices of the line seen as vectors of length one. -/
theorem isPositiveSimplexAtZero_triangle {a : Fin 3 → ℂ} (ha : IsPositiveTriangle a)
    (hb : ∀ i, ‖a i‖ < 1) : IsPositiveSimplexAtZero (d := 1) fun i _ => a i := by
  obtain ⟨⟨w, hw, hw1, hw0⟩, hdet⟩ := ha
  refine ⟨fun i => ?_, ⟨w, hw, hw1, funext fun _ => ?_⟩, ?_⟩
  · simpa [pi_norm_lt_iff] using hb i
  · simpa using hw0
  · refine hdet.trans_eq ?_
    rw [Matrix.det_fin_two]
    simp

variable {e : ℕ}

/-- The pairs of vertices along the staircase of a triangle and a simplex. -/
def stairVertex (n : ℕ) (k : Fin (n + 3)) : Fin 3 × Fin (n + 1) :=
  (⟨min k.val 2, by omega⟩, ⟨k.val - 2, by omega⟩)

/-- The vertices of the staircase of a triangle in the line and a simplex. -/
def stairPoint (a : Fin 3 → ℂ) (p : Fin (2 * e + 1) → (Fin e → ℂ))
    (k : Fin (2 * (e + 1) + 1)) : Fin (e + 1) → ℂ :=
  Fin.cons (a (stairVertex (2 * e) k).1) (p (stairVertex (2 * e) k).2)

/-- The matrix of edges of the staircase is triangular in blocks. -/
theorem det_edgeMatrix_stairPoint (a : Fin 3 → ℂ) (p : Fin (2 * e + 1) → (Fin e → ℂ)) :
    (edgeMatrix (stairPoint a p)).det =
      (edgeMatrix (d := 1) fun i _ => a i).det * (edgeMatrix p).det := by
  let E : Fin 2 ⊕ Fin (2 * e) ≃ Fin (2 * (e + 1)) := finSumFinEquiv.trans (finCongr (by omega))
  have hEl : ∀ i, (E (Sum.inl i)).val = i.val := fun i => rfl
  have hEr : ∀ i, (E (Sum.inr i)).val = 2 + i.val := fun i => rfl
  set C : Matrix (Fin (2 * e)) (Fin 2) ℝ :=
    ((edgeMatrix (stairPoint a p)).submatrix E E).toBlocks₂₁
  have hblock : (edgeMatrix (stairPoint a p)).submatrix E E =
      Matrix.fromBlocks (edgeMatrix (d := 1) fun i _ => a i) 0 C (edgeMatrix p) := by
    ext (i | i) (j | j)
    · have hv : stairVertex (2 * e) (E (Sum.inl i)).succ = (i.succ, 0) := by
        have := i.isLt
        exact Prod.ext (Fin.ext (by simp [stairVertex, hEl]; omega))
          (Fin.ext (by simp [stairVertex, hEl]; omega))
      have hj : (⟨(E (Sum.inl j)).val / 2, by omega⟩ : Fin (e + 1)) = 0 :=
        Fin.ext (by have := j.isLt; simp [hEl]; omega)
      have hs : stairVertex (2 * e) 0 = (0, 0) := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      simp only [Matrix.submatrix_apply, edgeMatrix, stairPoint, Matrix.of_apply, hv,
        hs, hj, Fin.cons_zero]
      simp [hEl]
    · have hv : stairVertex (2 * e) (E (Sum.inl i)).succ = (i.succ, 0) := by
        have := i.isLt
        exact Prod.ext (Fin.ext (by simp [stairVertex, hEl]; omega))
          (Fin.ext (by simp [stairVertex, hEl]; omega))
      have hj : (⟨(E (Sum.inr j)).val / 2, by omega⟩ : Fin (e + 1)) =
          Fin.succ ⟨j.val / 2, by omega⟩ :=
        Fin.ext (by simp [hEr])
      have hs : stairVertex (2 * e) 0 = (0, 0) := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      simp only [Matrix.submatrix_apply, edgeMatrix, stairPoint, Matrix.of_apply, hv,
        hs, hj, Fin.cons_succ]
      simp [hEr]
    · rfl
    · have hv : stairVertex (2 * e) (E (Sum.inr i)).succ = (2, i.succ) :=
        Prod.ext (Fin.ext (by simp [stairVertex, hEr]; omega))
          (Fin.ext (by simp [stairVertex, hEr]; omega))
      have hj : (⟨(E (Sum.inr j)).val / 2, by omega⟩ : Fin (e + 1)) =
          Fin.succ ⟨j.val / 2, by omega⟩ :=
        Fin.ext (by simp [hEr])
      have hs : stairVertex (2 * e) 0 = (0, 0) := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      simp only [Matrix.submatrix_apply, edgeMatrix, stairPoint, Matrix.of_apply, hv,
        hs, hj, Fin.cons_succ]
      simp [hEr]
  rw [← Matrix.det_submatrix_equiv_self E, hblock, Matrix.det_fromBlocks_zero₁₂]

/-- **The staircase is a positive simplex** when the first weight of the simplex exceeds the first
two of the triangle. -/
theorem isPositiveSimplexAtZero_stair {a : Fin 3 → ℂ}
    (ha : IsPositiveSimplexAtZero (d := 1) fun i _ => a i) {p : Fin (2 * e + 1) → (Fin e → ℂ)}
    (hp : IsPositiveSimplexAtZero p) {A : stdSimplex ℝ (Fin 3)}
    {B : stdSimplex ℝ (Fin (2 * e + 1))} (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hA0 : ∑ i, (A i : ℂ) * a i = 0) (hB0 : ∑ j, (B j : ℂ) • p j = 0)
    (hAB : A 0 + A 1 < B 0) : IsPositiveSimplexAtZero (stairPoint a p) := by
  have hball : ∀ k, stairPoint a p k ∈ Metric.ball (0 : Fin (e + 1) → ℂ) 1 := fun k => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    refine fun i => Fin.cases ?_ (fun i => ?_) i
    · simpa [stairPoint, pi_norm_lt_iff] using ha.1 (stairVertex (2 * e) k).1
    · have := (pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 (hp.1 (stairVertex (2 * e) k).2)) i
      simpa [stairPoint] using this
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Fin (2 * (e + 1) + 1) → M), ∑ k, f k =
      f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ +
        ∑ j : Fin (2 * e), f ⟨j.val + 3, by omega⟩)) := fun f =>
    (Fin.sum_univ_succ (n := 2 * e + 2) f).trans (congrArg (f ⟨0, _⟩ + ·)
      ((Fin.sum_univ_succ (n := 2 * e + 1) _).trans (congrArg (f ⟨1, _⟩ + ·)
        (Fin.sum_univ_succ (n := 2 * e) _))))
  refine ⟨hball, ⟨fun k => if k.val = 0 then A 0 else if k.val = 1 then A 1
    else if k.val = 2 then B 0 - A 0 - A 1 else B (stairVertex (2 * e) k).2, fun k => ?_, ?_, ?_⟩,
    ?_⟩
  · dsimp only
    split_ifs
    exacts [hA 0, hA 1, by linarith, hB _]
  · rw [hsum]
    have h := stdSimplex.sum_eq_one B
    rw [Fin.sum_univ_succ] at h
    simp [stairVertex]
    simp only [Fin.succ] at h
    linarith
  · have hB' := stdSimplex.sum_eq_one B
    rw [Fin.sum_univ_succ] at hB'
    have hA' := stdSimplex.sum_eq_one A
    rw [Fin.sum_univ_three] at hA' hA0
    rw [Fin.sum_univ_succ] at hB0
    rw [hsum]
    refine funext fun i => Fin.cases ?_ (fun i => ?_) i
    · simp [stairPoint, stairVertex, ← Finset.sum_mul, ← Complex.ofReal_sum]
      simp only [Fin.succ] at hB'
      rw [show ∑ j : Fin (2 * e), B ⟨j.val + 1, by omega⟩ = 1 - B 0 by linarith]
      push_cast
      have hA2 : (A 2 : ℂ) = 1 - A 0 - A 1 := by
        rw [show A 2 = 1 - A 0 - A 1 by linarith]; push_cast; ring
      rw [hA2] at hA0
      linear_combination hA0
    · have h := congrFun hB0 i
      simp [Finset.sum_apply] at h
      simp [stairPoint, stairVertex, Finset.sum_apply]
      simp only [Fin.succ] at h
      linear_combination h
  · change 0 < (edgeMatrix (stairPoint a p)).det
    rw [det_edgeMatrix_stairPoint]
    exact mul_pos (det_edgeMatrix_pos ha) (det_edgeMatrix_pos hp)

end StableMappingClass.Moduli
