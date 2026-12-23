/-
Weighted exchange relations of the matrices of one arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgePowers
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PlaneOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.ShortProofs.QuiverFinite.Straightening
import Mathlib.Algebra.Algebra.Tower

/-!
# Exchange relations of one matrix up to heavier terms

* `ShortProofs.QuiverFinite.edgeWeight`, `loopWeight`: the weights of the entries.
* `ShortProofs.QuiverFinite.exists_exchange_exch`: the entries of a matrix of an edge.
* `ShortProofs.QuiverFinite.exists_exchange_reflection`: those of a reflection matrix.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

namespace ShortProofs.QuiverFinite

/-- The weight of an entry of a matrix of an edge. -/
def edgeWeight {N M : ℕ} (u : Fin N × Fin M) : ℕ := u.1 * u.2

/-- The weight of an entry of a reflection matrix. -/
def loopWeight {N : ℕ} (u : Fin N × Fin N) : ℕ := N * N * (u.1 + u.2) + u.1 * u.2

/-- A larger sum of the indices outweighs the products. -/
theorem lt_weight_of_index_lt {K i j k' l a b c e : ℕ} (h₁ : i * j + 1 ≤ K) (h₂ : k' * l + 1 ≤ K)
    (h : i + j + k' + l + 2 ≤ a + b + c + e) :
    K * (i + j) + i * j + (K * (k' + l) + k' * l) <
      K * (a + b) + a * b + (K * (c + e) + c * e) := by
  have := Nat.mul_le_mul_left K h
  simp only [mul_add] at this ⊢
  omega

variable {k : Type*} [Field k] {q : kˣ} {C : Type*} [CommRing C] {B : Type*} [Ring B]
  [Algebra k B] [Algebra C B] [Algebra k C] [IsScalarTower k C B] {N M : ℕ}

/-- The span of the higher words is closed under the scalars of the field. -/
theorem smul_mem_higher {ι : Type*} {x : ι → B} {g : ι → ℕ} {n W : ℕ} {z : B} (c : k)
    (hz : z ∈ higher C x g n W) : c • z ∈ higher C x g n W := by
  rw [← algebraMap_smul C c z]
  exact Submodule.smul_mem _ _ hz

/-- An exchange whose leading scalar is not zero can be solved for the product. -/
theorem exists_of_smul_sub_mem {ι : Type*} {x : ι → B} {g : ι → ℕ} {n W : ℕ} {a b : B} {α β : k}
    (hα : α ≠ 0) (h : α • a - β • b ∈ higher C x g n W) :
    ∃ c : C, a - c • b ∈ higher C x g n W := by
  refine ⟨algebraMap k C (α⁻¹ * β), ?_⟩
  rw [algebraMap_smul, show a - (α⁻¹ * β) • b = α⁻¹ • (α • a - β • b) by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]]
  exact smul_mem_higher _ h

variable (C) in
/-- **The entries of a matrix of an edge** exchange up to heavier terms. -/
theorem exists_exchange_exch {X : Matrix (Fin N) (Fin M) B}
    (h : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
    (u v : Fin N × Fin M) :
    ∃ c : C, X u.1 u.2 * X v.1 v.2 - c • (X v.1 v.2 * X u.1 u.2) ∈
      higher C (fun w => X w.1 w.2) edgeWeight 2 (edgeWeight u + edgeWeight v) := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  have of_smul : ∀ (r : k) {y z : B}, y = r • z → ∀ W,
      ∃ c : C, y - c • z ∈ higher C (fun w => X w.1 w.2) edgeWeight 2 W := fun r y z e W =>
    ⟨algebraMap k C r, by rw [algebraMap_smul, e, sub_self]; exact zero_mem _⟩
  have heavy : ∀ {i j : Fin N} {a b : Fin M}, i < j → a < b →
      X j b * X i a ∈ higher C (fun w => X w.1 w.2) edgeWeight 2
        (edgeWeight (j, a) + edgeWeight (i, b)) := fun {i j a b} hij hab => by
    have hw : edgeWeight (j, a) + edgeWeight (i, b) < edgeWeight (j, b) + edgeWeight (i, a) := by
      simp only [edgeWeight]
      linarith [mul_add_mul_lt_mul_add_mul (Fin.lt_def.1 hij) (Fin.lt_def.1 hab)]
    exact mul_mem_higher (C := C) (x := fun w : Fin N × Fin M => X w.1 w.2) hw
  rcases lt_trichotomy i j with hij | rfl | hij <;> rcases lt_trichotomy a b with hab | rfl | hab
  · exact of_smul 1 (by rw [one_smul, (exch_commute h hij hab).eq]) _
  · exact of_smul _ (smul_exchange (exch_same_col h hij a)) _
  · refine ⟨1, ?_⟩
    rw [one_smul, exch_anti h hij hab, sub_add_cancel_left, ← neg_smul]
    rw [add_comm]
    exact smul_mem_higher _ (heavy hij hab)
  · exact of_smul _ (exch_same_row h i hab) _
  · exact of_smul 1 (one_smul k _).symm _
  · exact of_smul _ (smul_exchange (exch_same_row h i hab)) _
  · refine ⟨1, ?_⟩
    rw [one_smul, exch_anti h hij hab, add_sub_cancel_left]
    exact smul_mem_higher _ (heavy hij hab)
  · exact of_smul _ (exch_same_col h hij a) _
  · exact of_smul 1 (by rw [one_smul, (exch_commute h hij hab).eq]) _

variable {A : Matrix (Fin N) (Fin N) B}

/-- The reflection equation on entries. -/
theorem reflection_apply (h : IsReflection q A) (i j k' l : Fin N) :
    glRDiag q i k' • (glRDiag q j k' • (A i j * A k' l) +
          if j = k' then ∑ e, glROff q e j • (A i e * A e l) else 0) +
        glROff q k' i • (glRDiag q j i • (A k' j * A i l) +
          if j = i then ∑ e, glROff q e j • (A k' e * A e l) else 0) =
      glRDiag q j l • (glRDiag q l i • (A k' l * A i j) +
          if l = i then ∑ e, glROff q e l • (A k' e * A e j) else 0) +
        glROff q l j • (glRDiag q j i • (A k' j * A i l) +
          if j = i then ∑ e, glROff q e j • (A k' e * A e l) else 0) := by
  have hG : legTwo N A * rMat21 q N * legOne A N =
      (legOne A N * rMat q N * legTwo N A).submatrix Prod.swap Prod.swap := by
    simp only [← Equiv.coe_prodComm, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _]
    simp only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
  have e := congrFun (congrFun h (i, k')) (j, l)
  rw [hG, mul_rMat_apply, Matrix.mul_assoc (rMat21 q N), Matrix.mul_assoc (rMat21 q N),
    rMat21_mul_apply] at e
  simpa only [Matrix.submatrix_apply, Prod.swap_prod_mk, xd_apply] using e

variable (C) in
/-- **The entries of a reflection matrix** exchange up to heavier terms. -/
theorem exists_exchange_reflection (h : IsReflection q A) (u v : Fin N × Fin N) :
    ∃ c : C, A u.1 u.2 * A v.1 v.2 - c • (A v.1 v.2 * A u.1 u.2) ∈
      higher C (fun w => A w.1 w.2) loopWeight 2 (loopWeight u + loopWeight v) := by
  obtain ⟨i, j⟩ := u
  obtain ⟨k', l⟩ := v
  set H := higher C (fun w => A w.1 w.2) loopWeight 2 (loopWeight (i, j) + loopWeight (k', l))
  have hK : ∀ {r c : ℕ}, r < N → c < N → r * c + 1 ≤ N * N := fun hr hc =>
    Nat.mul_lt_mul'' hr hc
  -- a product with a larger index sum is heavier
  have heavy : ∀ a b c e : Fin N,
      (i : ℕ) + j + k' + l + 2 ≤ a + b + c + e → A a b * A c e ∈ H := fun a b c e hlt => by
    have hw : loopWeight (i, j) + loopWeight (k', l) < loopWeight (a, b) + loopWeight (c, e) :=
      lt_weight_of_index_lt (hK i.isLt j.isLt) (hK k'.isLt l.isLt) hlt
    exact mul_mem_higher (C := C) (x := fun w : Fin N × Fin N => A w.1 w.2) hw
  have hS : ∀ (p a b : Fin N), (∀ e : Fin N, p < e → (i : ℕ) + j + k' + l + 2 ≤ a + e + e + b) →
      ∑ e, glROff q e p • (A a e * A e b) ∈ H := fun p a b hb =>
    Submodule.sum_mem _ fun e _ => by
      by_cases he : p < e
      · exact smul_mem_higher _ (heavy a e e b (hb e he))
      · simp [glROff, he]
  have t₁ : (if j = k' then ∑ e, glROff q e j • (A i e * A e l) else 0) ∈ H := by
    split_ifs with hj
    · subst hj; exact hS _ _ _ fun e he => by have : (j : ℕ) < e := he; omega
    · exact zero_mem _
  have t₂ : (if j = i then ∑ e, glROff q e j • (A k' e * A e l) else 0) ∈ H := by
    split_ifs with hj
    · subst hj; exact hS _ _ _ fun e he => by have : (j : ℕ) < e := he; omega
    · exact zero_mem _
  have t₃ : (if l = i then ∑ e, glROff q e l • (A k' e * A e j) else 0) ∈ H := by
    split_ifs with hj
    · subst hj; exact hS _ _ _ fun e he => by have : (l : ℕ) < e := he; omega
    · exact zero_mem _
  have hne : ∀ a b : Fin N, glRDiag q a b ≠ 0 := fun a b => by
    unfold glRDiag; split_ifs <;> simp
  have key : (glRDiag q i k' * glRDiag q j k') • (A i j * A k' l) +
      ((glROff q k' i - glROff q l j) * glRDiag q j i) • (A k' j * A i l) -
      (glRDiag q j l * glRDiag q l i) • (A k' l * A i j) ∈ H := by
    have e := reflection_apply h i j k' l
    generalize hS₁ : (if j = k' then ∑ e, glROff q e j • (A i e * A e l) else 0) = S₁ at e t₁
    generalize hS₂ : (if j = i then ∑ e, glROff q e j • (A k' e * A e l) else 0) = S₂ at e t₂
    generalize hS₃ : (if l = i then ∑ e, glROff q e l • (A k' e * A e j) else 0) = S₃ at e t₃
    have : (glRDiag q i k' * glRDiag q j k') • (A i j * A k' l) +
        ((glROff q k' i - glROff q l j) * glRDiag q j i) • (A k' j * A i l) -
        (glRDiag q j l * glRDiag q l i) • (A k' l * A i j) =
        glRDiag q j l • S₃ - glRDiag q i k' • S₁ + (glROff q l j - glROff q k' i) • S₂ := by
      linear_combination (norm := module) e
    rw [this]
    exact add_mem (sub_mem (smul_mem_higher _ t₃) (smul_mem_higher _ t₁)) (smul_mem_higher _ t₂)
  by_cases hik : i = k'
  · subst hik
    have hα : (glRDiag q i i * glRDiag q j i +
        (glROff q i i - glROff q l j) * glRDiag q j i) ≠ 0 := by
      rw [← add_mul]
      refine mul_ne_zero ?_ (hne _ _)
      unfold glROff glRDiag
      split_ifs <;> simp_all
    refine exists_of_smul_sub_mem (β := glRDiag q j l * glRDiag q l i) hα ?_
    rwa [add_smul]
  by_cases hjl : j = l
  · subst hjl
    refine exists_of_smul_sub_mem (α := glRDiag q i k' * glRDiag q j k')
      (β := glRDiag q j j * glRDiag q j i - (glROff q k' i - glROff q j j) * glRDiag q j i)
      (mul_ne_zero (hne _ _) (hne _ _)) ?_
    rwa [sub_smul, sub_sub_eq_add_sub]
  refine exists_of_smul_sub_mem (β := glRDiag q j l * glRDiag q l i)
    (mul_ne_zero (hne i k') (hne j k')) ?_
  by_cases hzero : glROff q k' i - glROff q l j = 0
  · simpa [hzero] using key
  have hheavy : A k' j * A i l ∈ H := by
    suffices loopWeight (i, j) + loopWeight (k', l) < loopWeight (k', j) + loopWeight (i, l) from
      mul_mem_higher (C := C) (x := fun w : Fin N × Fin N => A w.1 w.2) this
    simp only [loopWeight]
    have h2 : ((i : ℕ) < k' ∧ (l : ℕ) < j) ∨ ((k' : ℕ) < i ∧ (j : ℕ) < l) := by
      unfold glROff at hzero
      rcases Ne.lt_or_gt hik with h1 | h1 <;> rcases Ne.lt_or_gt hjl with h2 | h2 <;>
        simp [h1, h2, h1.not_gt, h2.not_gt] at hzero ⊢
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [mul_add_mul_lt_mul_add_mul h1 h2]
    · linarith [mul_add_mul_lt_mul_add_mul h1 h2]
  have := sub_mem key (smul_mem_higher ((glROff q k' i - glROff q l j) * glRDiag q j i) hheavy)
  rwa [add_sub_right_comm, add_sub_cancel_right] at this

end ShortProofs.QuiverFinite

end
