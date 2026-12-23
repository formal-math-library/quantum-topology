/-
The principal cofactors of a coloured Burau matrix at inverse colours.
-/
import Canon.Lemmas.Burau.ColouredTrivialStrand
import Canon.Lemmas.RingTheory.AdjugateOrder
import Canon.Lemmas.StandardForms.Torres.Unitary
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The cofactors of a coloured Burau matrix at inverse colours

Let `B` be the coloured Burau matrix of a braid word, the colours being invariant under the
permutation of the strands, and `B'` the one for the inverse colours.  The invariant form turns
the adjugate of `1 - B'` into the transposed adjugate of `1 - B`
(`StandardForms.Torres.det_smul_adjugate_inv_mul_colForm`), and so relates the principal cofactors
of the two (`StandardForms.Torres.det_mul_adjugate_inv_eq`).  The determinant of `B` is a sign
times the product of the `Burau.passProd` (`StandardForms.Torres.det_colBurau`).
-/

namespace StandardForms.Torres

open Matrix Burau Braid

variable {R : Type*} [CommRing R] {m : ℕ} (w : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ)

/-- The determinant of a coloured Burau matrix: a sign times the product over the strands of the
products of the colours that they pass. -/
theorem det_colBurau :
    (colBurau w c).det = (-1) ^ w.length * ((∏ k, passProd w c k : Rˣ) : R) := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    have hstep : (∏ k, passProd (l :: w) c k) =
        (bif l.2 then c (hi l.1) else (c (lo l.1))⁻¹) *
          ∏ k, passProd w (c ∘ BraidGroup.adjSwap m l.1) k := by
      simp only [passProd_cons, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp (BraidGroup.adjSwap m l.1) fun k =>
        passProd w (c ∘ BraidGroup.adjSwap m l.1) k]
      congr 1
      cases l.2 <;> simp [Finset.prod_ite_eq']
    rw [colBurau_cons, Matrix.det_mul, det_blockMat, ih, hstep, Units.val_mul, List.length_cons,
      pow_succ, Matrix.det_fin_two]
    cases l.2 <;> simp [colBlock] <;> ring

/-- The inverse colours are invariant when the colours are. -/
theorem inv_comp_strandPerm_inv (hc : c ∘ ⇑(strandPerm w)⁻¹ = c) :
    (fun k => (c k)⁻¹) ∘ ⇑(strandPerm w)⁻¹ = fun k => (c k)⁻¹ :=
  funext fun k => congrArg Inv.inv (congrFun hc k)

/-- For invariant colours `1 - B` kills the vector of the `c k - 1`. -/
theorem one_sub_colBurau_mulVec (hc : c ∘ ⇑(strandPerm w)⁻¹ = c) :
    (1 - colBurau w c) *ᵥ (fun k => (c k : R) - 1) = 0 := by
  have h := colBurau_mulVec_sub_one w c
  have h' : (fun k => (c ((strandPerm w)⁻¹ k) : R) - 1) = fun k => (c k : R) - 1 :=
    funext fun k => congrArg (fun u : Rˣ => (u : R) - 1) (congrFun hc k)
  rw [h'] at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]

/-- For invariant colours `1 - B` is killed from the left by the products of the colours. -/
theorem colFixedVec_vecMul_one_sub_colBurau (hc : c ∘ ⇑(strandPerm w)⁻¹ = c) :
    colFixedVec c ᵥ* (1 - colBurau w c) = 0 := by
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, colFixedVec_vecMul_colBurau, hc, sub_self]

variable [IsDomain R]

/-- For invariant colours the matrix `1 - B` has determinant zero. -/
theorem det_one_sub_colBurau (hm : 0 < m) (hc : c ∘ ⇑(strandPerm w)⁻¹ = c) :
    (1 - colBurau w c).det = 0 := by
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨colFixedVec c, fun h => ?_,
    colFixedVec_vecMul_one_sub_colBurau w c hc⟩
  have h1 := congrFun h ⟨0, hm⟩
  exact Finset.prod_ne_zero_iff.2 (fun b _ => (c b).ne_zero) h1

/-- **The adjugates at inverse colours.**  The form turns the adjugate at the inverse colours into
the transposed adjugate at the colours. -/
theorem det_smul_adjugate_inv_mul_colForm (hm : 0 < m) (hc : c ∘ ⇑(strandPerm w)⁻¹ = c)
    (hne : ∀ k, (((c k)⁻¹ : Rˣ) : R) ≠ 1) :
    (colBurau w c).det • ((1 - colBurau w fun k => (c k)⁻¹).adjugate * colForm c) =
      (-1 : R) ^ (m - 1) • (colForm c * (1 - colBurau w c).adjugate.transpose) := by
  set B := colBurau w c
  set B' := colBurau w fun k => (c k)⁻¹
  set J := colForm c
  have hJ : J.det ≠ 0 := by
    rw [det_colForm]
    exact Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 (hne k).symm
  have hU : B' * J * B.transpose = J := by
    have h := colBurau_inv_mul_colForm_mul_transpose w c
    rwa [hc] at h
  have h1 : (1 - B') * (J * B.transpose) = -J * (1 - B).transpose := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hU, Matrix.transpose_sub,
      Matrix.transpose_one, neg_mul, Matrix.mul_sub, Matrix.mul_one, neg_sub]
  have h2 : (1 - B).adjugate * B = (1 - B).adjugate := by
    have h := Matrix.adjugate_mul (1 - B)
    rw [det_one_sub_colBurau w c hm hc, zero_smul, Matrix.mul_sub, Matrix.mul_one,
      sub_eq_zero] at h
    exact h.symm
  have hneg : (-J).adjugate = (-1 : R) ^ (m - 1) • J.adjugate := by
    rw [← neg_one_smul R J, Matrix.adjugate_smul, Fintype.card_fin]
  have h3 : B.transpose.adjugate * J.adjugate * (1 - B').adjugate =
      (1 - B).transpose.adjugate * ((-1 : R) ^ (m - 1) • J.adjugate) := by
    rw [← Matrix.adjugate_mul_distrib J, ← Matrix.adjugate_mul_distrib, h1,
      Matrix.adjugate_mul_distrib, hneg]
  have h4 : B.det • (J.adjugate * (1 - B').adjugate) =
      (-1 : R) ^ (m - 1) • ((1 - B).adjugate.transpose * J.adjugate) := by
    have h := congrArg (fun X => B.transpose * X) h3
    simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mul,
      Matrix.one_mul] at h
    rw [h, ← Matrix.adjugate_transpose, ← Matrix.transpose_mul, h2, Matrix.mul_smul]
  have h5 := congrArg (fun X => J * X * J) h4
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.one_mul] at h5
  simp only [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one] at h5
  rw [smul_comm (B.det) J.det, smul_comm ((-1 : R) ^ (m - 1)) J.det] at h5
  exact smul_right_injective _ hJ h5

omit [IsDomain R] in
/-- The adjugate of `1 - B` is of rank one, in the principal cofactor at `q`. -/
theorem adjugate_one_sub_colBurau_mul (hc : c ∘ ⇑(strandPerm w)⁻¹ = c) (q j k : Fin m) :
    (1 - colBurau w c).adjugate j k * ((c q : R) - 1) * colFixedVec c q =
      (1 - colBurau w c).adjugate q q * ((c j : R) - 1) * colFixedVec c k := by
  set A := 1 - colBurau w c with hA
  have hcol := adjugate_mul_eq_adjugate_mul_of_mulVec_eq_zero A _
    (one_sub_colBurau_mulVec w c hc) q j q
  have hrow := adjugate_mul_eq_adjugate_mul_of_mulVec_eq_zero A.transpose (colFixedVec c)
    (by rw [Matrix.mulVec_transpose]; exact colFixedVec_vecMul_one_sub_colBurau w c hc) j k q
  rw [← Matrix.adjugate_transpose, Matrix.transpose_apply, Matrix.transpose_apply] at hrow
  linear_combination ((c q : R) - 1) * hrow + colFixedVec c k * hcol

/-- **The principal cofactors at inverse colours.**  With `a`, `a'` the principal cofactors at `q`
for the colours and for their inverses, `det B * p q * (c q - 1) * a'` times the product of all
inverse colours is `(-1) ^ m * p' q * (c q⁻¹ - 1) * a`, where `p`, `p'` are the products of the
colours below a position and of their inverses. -/
theorem det_mul_adjugate_inv_eq (hc : c ∘ ⇑(strandPerm w)⁻¹ = c)
    (hne : ∀ k, (((c k)⁻¹ : Rˣ) : R) ≠ 1) (q : Fin m) :
    (colBurau w c).det * colFixedVec c q * ((c q : R) - 1) *
        (1 - colBurau w fun k => (c k)⁻¹).adjugate q q * (∏ k, (((c k)⁻¹ : Rˣ) : R)) =
      (-1) ^ m * colFixedVec (fun k => (c k)⁻¹) q * ((((c q)⁻¹ : Rˣ) : R) - 1) *
        (1 - colBurau w c).adjugate q q := by
  have hm : 0 < m := q.pos
  set B := colBurau w c
  set a := (1 - B).adjugate q q
  set a' := (1 - colBurau w fun k => (c k)⁻¹).adjugate q q
  set P := colFixedVec c
  set P' := colFixedVec fun k => (c k)⁻¹
  set u := (c q : R) - 1 with hu
  set u' := (((c q)⁻¹ : Rˣ) : R) - 1 with hu'
  have hu0 : u ≠ 0 := fun h => hne q (by
    have h1 := Units.inv_mul (c q)
    rwa [sub_eq_zero.1 h, mul_one] at h1)
  have hu'0 : u' ≠ 0 := sub_ne_zero.2 (hne q)
  have hentry := congrFun (congrFun (det_smul_adjugate_inv_mul_colForm w c hm hc hne) q) q
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at hentry
  have hL : ((1 - colBurau w fun k => (c k)⁻¹).adjugate * colForm c) q q * (u' * P' q) =
      a' * u' * ((∏ k, (((c k)⁻¹ : Rˣ) : R)) * u) := by
    rw [hu, ← congrFun (colFixedVec_inv_vecMul_colForm c) q, Matrix.vecMul, dotProduct,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination colForm c l q *
      adjugate_one_sub_colBurau_mul w (fun k => (c k)⁻¹) (inv_comp_strandPerm_inv w c hc) q q l
  have hR : (colForm c * (1 - B).adjugate.transpose) q q * (u * P q) =
      a * u * (1 - (((c q)⁻¹ : Rˣ) : R)) := by
    rw [← congrFun (colForm_mulVec_colFixedVec c) q, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.transpose_apply]
    linear_combination colForm c q l * adjugate_one_sub_colBurau_mul w c hc q q l
  have hpow : (-1 : R) ^ m = -(-1) ^ (m - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ, Nat.add_sub_cancel, mul_neg_one]
  apply mul_left_cancel₀ (mul_ne_zero hu0 hu'0)
  rw [hpow]
  linear_combination (u' * P' q) * (u * P q) * hentry - B.det * (u * P q) * hL +
    (-1 : R) ^ (m - 1) * (u' * P' q) * hR

end StandardForms.Torres
