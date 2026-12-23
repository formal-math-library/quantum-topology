import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Trace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightMap

/-!
# The closure trace through a snake pair

In the representation of the Temperley–Lieb category by a snake pair whose contraction of one end
is diagonal, the closure trace is the trace of the matrix weighted by that diagonal.

## Main results

* `Canon.PlanarMatching.weightMatrix_nestedCup_apply`
* `Canon.TL.closureTrace_eq_sum_weightMap`
-/

noncomputable section

namespace Canon

open Function Sum Finset CategoryTheory

variable {n : ℕ} {R : Type*} [CommRing R] {L : Type*} [Fintype L] [DecidableEq L]
  {c d : L → L → R}

namespace PlanarMatching

omit [Fintype L] in
variable (c d) in
/-- The matrix of nested cups: the form on each pair of mirror points. -/
theorem weightMatrix_nestedCup_apply (e : Fin 0 → L) (s u : Fin n → L) :
    weightMatrix c d (nestedCup n) e (Fin.append s u) = ∏ i, c (s i) (u i.rev) := by
  rw [weightMatrix_apply, Fintype.prod_sum_type, Fintype.prod_empty, one_mul, Fin.prod_univ_add]
  have hl : ∀ i : Fin n, pointFactor c d (Sum.elim e (Fin.append s u)) (inr (Fin.castAdd n i))
      ((nestedCup n).partner (inr (Fin.castAdd n i))) = 1 := fun i => by
    simp [pointFactor, rev_castAdd_self]
    omega
  have hr : ∀ i : Fin n, pointFactor c d (Sum.elim e (Fin.append s u)) (inr (Fin.natAdd n i))
      ((nestedCup n).partner (inr (Fin.natAdd n i))) = c (s i.rev) (u i) := fun i => by
    rw [nestedCup_partner, rev_natAdd_self, pointFactor, if_pos (by
      simp only [boundaryPosition_inr, Fin.val_castAdd, Fin.val_natAdd]
      omega)]
    simp only [arcWeight, Sum.elim_inr, Fin.append_left, Fin.append_right]
  simp only [hl, hr, prod_const_one, one_mul]
  refine (Equiv.prod_comp Fin.revPerm _).symm.trans (prod_congr rfl fun i _ => ?_)
  simp

omit [Fintype L] in
variable (c d) in
/-- The matrix of nested caps: the form on each pair of mirror points. -/
theorem weightMatrix_nestedCap_apply (e : Fin 0 → L) (s u : Fin n → L) :
    weightMatrix c d (nestedCap n) (Fin.append s u) e = ∏ i, d (s i) (u i.rev) := by
  rw [nestedCap, weightMatrix_reflect, Matrix.transpose_apply, weightMatrix_nestedCup_apply]

omit [DecidableEq L] in
/-- A sum over colourings of two lines side by side. -/
theorem sum_append {M : Type*} [AddCommMonoid M] {m : ℕ} (F : (Fin (n + m) → L) → M) :
    ∑ p, F p = ∑ s : Fin n → L, ∑ u : Fin m → L, F (Fin.append s u) := by
  classical
  let e : (Fin n → L) × (Fin m → L) ≃ (Fin (n + m) → L) := Fin.appendEquiv n m
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Closed up by nested cups and caps, the matrix of a matching is weighted by the contraction of
one end and traced. -/
theorem sum_weightMatrix_mul_prod (h : IsSnakePair c d) {w : L → R}
    (hw : ∀ x y, ∑ a, c x a * d y a = if x = y then w x else 0) (D : PlanarMatching n n) :
    ∑ s, weightMatrix c d D s s * ∏ i, w (s i) = loopValue c d ^ D.closureCount := by
  classical
  have hclose := congrFun (congrFun (weightMatrix_comp h (nestedCup n) D.bend) Fin.elim0) Fin.elim0
  rw [loopCount_nestedCup_bend, nestedCup_comp_bend, weightMatrix_id, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hclose
  have hbend : weightMatrix c d (D.tensor (PlanarMatching.id n)) * weightMatrix c d (nestedCap n) =
      weightMatrix c d D.bend := by
    rw [weightMatrix_comp h, loopCount_tensor_id_nestedCap, pow_zero, one_smul]
    rfl
  have hpair : ∀ s t : Fin n → L,
      ∑ u : Fin n → L, (∏ i, c (s i) (u i.rev)) * ∏ i, d (t i) (u i.rev) =
        if s = t then ∏ i, w (s i) else 0 := fun s t => by
    calc ∑ u : Fin n → L, (∏ i, c (s i) (u i.rev)) * ∏ i, d (t i) (u i.rev)
        = ∑ u : Fin n → L, ∏ i, c (s i) (u i) * d (t i) (u i) := by
          refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl L)) _ _ fun u => ?_
          rw [prod_mul_distrib]
          rfl
      _ = ∏ i, ∑ a, c (s i) a * d (t i) a :=
          (Fintype.prod_sum fun i a => c (s i) a * d (t i) a).symm
      _ = _ := by
          simp only [hw]
          split_ifs with hst
          · simp [hst]
          · obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := Function.ne_iff.1 hst
            exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [← hclose, ← hbend, Matrix.mul_apply, sum_append]
  refine sum_congr rfl fun s _ => ?_
  simp only [Matrix.mul_apply, weightMatrix_nestedCup_apply, sum_append (n := n) (m := n),
    weightMatrix_tensor, weightMatrix_id, Matrix.one_apply, weightMatrix_nestedCap_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  rw [sum_comm]
  calc weightMatrix c d D s s * ∏ i, w (s i)
      = ∑ t, weightMatrix c d D s t * if s = t then ∏ i, w (s i) else 0 := by simp
    _ = _ := sum_congr rfl fun t _ => by
        rw [← hpair, mul_sum]
        exact sum_congr rfl fun u _ => by ring

end PlanarMatching

namespace TL

open PlanarMatching

/-- The closure trace is the weighted trace of the matrix. -/
theorem closureTrace_eq_sum_weightMap (h : IsSnakePair c d) {w : L → R}
    (hw : ∀ x y, ∑ a, c x a * d y a = if x = y then w x else 0)
    (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) n) :
    closureTrace f = ∑ s, weightMap c d f s s * ∏ i, w (s i) := by
  induction f using hom_induction with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg, add_mul, sum_add_distrib]
  | hsingle D a =>
    rw [map_smul, map_smul, closureTrace_diagram, ← sum_weightMatrix_mul_prod h hw D]
    simp [mul_sum, mul_assoc]

end TL

end Canon

end
