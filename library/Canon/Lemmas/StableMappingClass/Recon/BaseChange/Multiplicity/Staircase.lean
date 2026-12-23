/-
The staircase of two simplices.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Simplices
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Staircase
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# The staircase of two simplices

In the shuffle product of two simplices the staircase which runs along the first one first is the
only list with the last vertex of the first over the first vertex of the second.  For positive
simplices with large weights at these two vertices it is a positive simplex of the product of the
two complex spaces.

## Main definitions

* `StableMappingClass.Moduli.productVertex`: the vertices of the staircase.

## Main results

* `StableMappingClass.Moduli.VertexList.shuffle_eq_staircase_add`: the staircase and the others.
* `StableMappingClass.Moduli.isPositiveSimplexAtZero_productVertex`: it is positive.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

namespace VertexList

open Finsupp

variable {A B : Type*}

/-- **The staircase.**  The other lists of the shuffle product avoid the pair of the last vertex
of the first list and the first of the second. -/
theorem shuffle_eq_staircase_add (a : List A) (x : A) (hx : x ∉ a) {b : B} {b' : List B}
    (hb : b ∉ b') :
    ∃ R, shuffle (a ++ [x]) (b :: b') =
        single (a.map (·, b) ++ (b :: b').map (x, ·)) 1 + R ∧ ∀ l ∈ R.support, (x, b) ∉ l := by
  classical
  induction a with
  | nil => exact ⟨0, by simp [shuffle_singleton_left], by simp⟩
  | cons y a ih =>
    rw [List.mem_cons, not_or] at hx
    obtain ⟨R, hR, hRmem⟩ := ih hx.2
    have hpoint : pointTerm (y :: (a ++ [x])) (b :: b') = 0 := by
      cases a <;> simp [pointTerm]
    refine ⟨consChain ℤ (y, b) (R + (-1 : ℤ) ^ (a ++ [x]).length •
      shuffle (y :: (a ++ [x])) b'), ?_, fun l hl => ?_⟩
    · rw [List.cons_append, shuffle, hpoint, zero_add, hR]
      simp [map_add, consChain_single, add_assoc]
    rw [consChain, lmapDomain_apply] at hl
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (mapDomain_support hl)
    rw [List.mem_cons, not_or]
    refine ⟨fun h => hx.1 (congrArg Prod.fst h), ?_⟩
    rcases Finset.mem_union.1 (support_add hl') with h | h
    · exact hRmem l' h
    · exact fun hm => hb (mem_of_mem_support_shuffle (support_smul h) hm).2

end VertexList

/-- The vertices of the staircase along two simplices of dimensions `m` and `n`. -/
def productVertex {m n N : ℕ} (h : m + n = N) (k : Fin (N + 1)) : Fin (m + 1) × Fin (n + 1) :=
  (⟨min k.val m, by omega⟩, ⟨k.val - m, by omega⟩)

variable {a b : ℕ} (h : 2 * a + 2 * b = 2 * (a + b))

/-- The edges of the staircase: a triangular matrix in blocks. -/
theorem det_edgeMatrix_productVertex (p : Fin (2 * a + 1) → (Fin a → ℂ))
    (q : Fin (2 * b + 1) → (Fin b → ℂ)) :
    (edgeMatrix fun k => (splitCoord a b).symm
      (p (productVertex h k).1, q (productVertex h k).2)).det =
      (edgeMatrix p).det * (edgeMatrix q).det := by
  let E : Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * (a + b)) := finSumFinEquiv.trans (finCongr h)
  have hEl : ∀ i, (E (Sum.inl i)).val = i.val := fun i => rfl
  have hEr : ∀ i, (E (Sum.inr i)).val = 2 * a + i.val := fun i => rfl
  set P : Fin (2 * (a + b) + 1) → (Fin (a + b) → ℂ) := fun k =>
    (splitCoord a b).symm (p (productVertex h k).1, q (productVertex h k).2)
  have hPl : ∀ k i, P k (Fin.castAdd b i) = p (productVertex h k).1 i := fun k i =>
    congrFun (congrArg Prod.fst ((splitCoord a b).apply_symm_apply
      (p (productVertex h k).1, q (productVertex h k).2))) i
  have hPr : ∀ k j, P k (Fin.natAdd a j) = q (productVertex h k).2 j := fun k j =>
    congrFun (congrArg Prod.snd ((splitCoord a b).apply_symm_apply
      (p (productVertex h k).1, q (productVertex h k).2))) j
  have h0 : productVertex h 0 = (0, 0) :=
    Prod.ext (Fin.ext (Nat.zero_min _)) (Fin.ext (Nat.zero_sub _))
  have hl : ∀ i, productVertex h (E (Sum.inl i)).succ = (i.succ, 0) := fun i => by
    have := i.isLt
    exact Prod.ext (Fin.ext (by simp [productVertex, hEl]))
      (Fin.ext (by simp [productVertex, hEl]))
  have hr : ∀ i, productVertex h (E (Sum.inr i)).succ = (Fin.last _, i.succ) := fun i =>
    Prod.ext (Fin.ext (by simp [productVertex, hEr]; omega))
      (Fin.ext (by simp [productVertex, hEr]; omega))
  have hcl : ∀ j : Fin (2 * a), (⟨(E (Sum.inl j)).val / 2, by omega⟩ : Fin (a + b)) =
      Fin.castAdd b ⟨j.val / 2, by omega⟩ := fun j => Fin.ext (by simp [hEl])
  have hcr : ∀ j : Fin (2 * b), (⟨(E (Sum.inr j)).val / 2, by omega⟩ : Fin (a + b)) =
      Fin.natAdd a ⟨j.val / 2, by omega⟩ := fun j => Fin.ext (by simp [hEr]; omega)
  have hblock : (edgeMatrix P).submatrix E E = Matrix.fromBlocks (edgeMatrix p) 0
      ((edgeMatrix P).submatrix E E).toBlocks₂₁ (edgeMatrix q) := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, edgeMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        hcl, hPl, hl, h0]
      simp only [hEl]
    · simp only [Matrix.submatrix_apply, edgeMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        hcr, hPr, hl, h0, sub_self]
      simp
    · rfl
    · simp only [Matrix.submatrix_apply, edgeMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
        hcr, hPr, hr, h0]
      simp only [hEr, show ∀ x, (2 * a + x) % 2 = x % 2 from fun x => by omega]
  rw [← Matrix.det_submatrix_equiv_self E, hblock, Matrix.det_fromBlocks_zero₁₂]

/-- The coordinates of two vectors of the balls lie in the ball. -/
theorem splitCoord_symm_mem_ball {v : Fin a → ℂ} {w : Fin b → ℂ}
    (hv : v ∈ Metric.ball (0 : Fin a → ℂ) 1) (hw : w ∈ Metric.ball (0 : Fin b → ℂ) 1) :
    (splitCoord a b).symm (v, w) ∈ Metric.ball (0 : Fin (a + b) → ℂ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hv hw ⊢
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [show (splitCoord a b).symm (v, w) (Fin.castAdd b i) = v i from
      congrFun (congrArg Prod.fst ((splitCoord a b).apply_symm_apply (v, w))) i]
    exact hv i
  | right j =>
    rw [show (splitCoord a b).symm (v, w) (Fin.natAdd a j) = w j from
      congrFun (congrArg Prod.snd ((splitCoord a b).apply_symm_apply (v, w))) j]
    exact hw j

/-- **The staircase is a positive simplex** when the weights at the last vertex of the first and
at the first vertex of the second add up to more than one. -/
theorem isPositiveSimplexAtZero_productVertex {p : Fin (2 * a + 1) → (Fin a → ℂ)}
    {q : Fin (2 * b + 1) → (Fin b → ℂ)} (hp : IsPositiveSimplexAtZero p)
    (hq : IsPositiveSimplexAtZero q) {A : stdSimplex ℝ (Fin (2 * a + 1))}
    {B : stdSimplex ℝ (Fin (2 * b + 1))} (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hA0 : ∑ i, (A i : ℂ) • p i = 0) (hB0 : ∑ j, (B j : ℂ) • q j = 0)
    (hAB : 1 < A (Fin.last _) + B 0) :
    IsPositiveSimplexAtZero fun k =>
      (splitCoord a b).symm (p (productVertex h k).1, q (productVertex h k).2) := by
  classical
  let E : Fin (2 * a) ⊕ Fin (2 * b + 1) ≃ Fin (2 * (a + b) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hl : ∀ i, productVertex h (E (Sum.inl i)) = (i.castSucc, 0) := fun i => by
    have := i.isLt
    exact Prod.ext (Fin.ext (by simp [E, productVertex])) (Fin.ext (by simp [E, productVertex]))
  have hr : ∀ j, productVertex h (E (Sum.inr j)) = (Fin.last _, j) := fun j =>
    Prod.ext (Fin.ext (by simp [E, productVertex])) (Fin.ext (by simp [E, productVertex]))
  let c : Fin (2 * b + 1) → ℝ := fun j => if j = 0 then A (Fin.last _) + B 0 - 1 else B j
  let C : Fin (2 * (a + b) + 1) → ℝ := fun k => Sum.elim (fun i => A i.castSucc) c (E.symm k)
  have hc : ∑ j, c j = A (Fin.last _) := by
    have := stdSimplex.sum_eq_one B
    rw [Fin.sum_univ_succ] at this ⊢
    simp [c, Fin.succ_ne_zero]
    linarith
  refine ⟨fun k => splitCoord_symm_mem_ball (hp.1 _) (hq.1 _), ⟨C, fun k => ?_, ?_, ?_⟩, ?_⟩
  · rcases hk : E.symm k with i | j <;> simp only [C, hk, Sum.elim_inl, Sum.elim_inr]
    · exact hA _
    · simp only [c]
      split_ifs
      exacts [by linarith, hB _]
  · rw [← Equiv.sum_comp E, Fintype.sum_sum_type]
    have := stdSimplex.sum_eq_one A
    rw [Fin.sum_univ_castSucc] at this
    simp only [C, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hc]
    exact this
  · refine (splitCoord a b).injective ?_
    simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply, map_zero]
    rw [← Equiv.sum_comp E, Fintype.sum_sum_type]
    simp only [C, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hl, hr]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, ← Finset.sum_smul,
        ← Complex.ofReal_sum, hc]
      rw [Fin.sum_univ_castSucc] at hA0
      exact hA0
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
      rw [Fin.sum_univ_succ] at hB0 ⊢
      have hA1 := stdSimplex.sum_eq_one A
      rw [Fin.sum_univ_castSucc] at hA1
      simp only [c, if_pos, Fin.succ_ne_zero, if_false, ← Finset.sum_smul, ← Complex.ofReal_sum]
      rw [← add_assoc, ← add_smul, ← Complex.ofReal_add,
        show (∑ i : Fin (2 * a), A i.castSucc) + (A (Fin.last _) + B 0 - 1) = B 0 by linarith]
      exact hB0
  · change 0 < (edgeMatrix fun k => (splitCoord a b).symm
      (p (productVertex h k).1, q (productVertex h k).2)).det
    rw [det_edgeMatrix_productVertex]
    exact mul_pos (det_edgeMatrix_pos hp) (det_edgeMatrix_pos hq)

end StableMappingClass.Moduli
