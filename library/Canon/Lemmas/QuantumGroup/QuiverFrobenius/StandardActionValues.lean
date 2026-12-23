/-
The values of the standard action on matrices of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVertex
import Canon.QuantumGroup.QuantumQuiver.Action

/-!
# Change of basis of a matrix by the generators

`actSum w M h` is the action of `h` on the entries of a matrix `M` from `r` to `c` through the
tensor product of the space at `r` and the dual of that at `c`.

* `QuantumGroup.QuiverFrobenius.actSum_K`, `actSum_E_one`, `actSum_F_one`, `actSum_E_two`,
  `actSum_F_two`, `actSum_E_high`, `actSum_F_high`: its values on the generators.
* `QuantumGroup.QuiverFrobenius.act_gen_eq`: a standard action is given by it.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A] {r c : Q.I₀} (w : Q.I₀) (M : Matrix (Fin (d r)) (Fin (d c)) A)
  (i : Fin (d r)) (j : Fin (d c))

/-- The action of `h` on the `(i, j)` entry of `M`. -/
def actSum (h : VertexUq d q w) : A :=
  ∑ x : Fin (d r) × Fin (d c),
    kronRep (vertexRep d q w r) (dualVertexRep d q w c) h x (i, j) • M x.1 x.2

theorem actSum_K (μ : (Fin (d w) → ℤ) →+ ℤ) :
    actSum w M i j (RestrictedUq.K (gl (d w)).latticeDatum ℂ q μ) =
      ((q ^ (vertexWeight w r μ i - vertexWeight w c μ j) : ℂˣ) : ℂ) • M i j := by
  rw [actSum, Fintype.sum_eq_single (i, j)]
  · congr 1
    rw [kronRep_K, vertexRep_K, dualVertexRep_K]
    simp only [kroneckerMap_apply, diagonal_apply_eq, vertexWeight]
    split_ifs <;> simp [sub_eq_add_neg, zpow_add]
  · intro x hx
    rw [kronRep_K, vertexRep_K, dualVertexRep_K]
    simp only [kroneckerMap_apply, diagonal_apply]
    obtain ⟨a, b⟩ := x
    rcases eq_or_ne a i with rfl | ha
    · rw [if_neg (fun e : b = j => hx (by rw [e])), mul_zero, zero_smul]
    · rw [if_neg ha, zero_mul, zero_smul]

theorem dualVertexRep_K_coroot (p : Fin (d w - 1)) (b j : Fin (d c)) :
    dualVertexRep d q w c (RestrictedUq.K _ ℂ q ((gl (d w)).coroot p)) b j =
      if b = j then ((q ^ (-vertexWeight w c ((gl (d w)).coroot p) j) : ℂˣ) : ℂ) else 0 := by
  rw [dualVertexRep_K, diagonal_apply]
  rcases eq_or_ne b j with rfl | h
  · simp only [if_true, vertexWeight]
    split_ifs <;> simp
  · simp [h]

theorem vertexRep_K_neg_coroot (p : Fin (d w - 1)) (a i : Fin (d r)) :
    vertexRep d q w r (RestrictedUq.K _ ℂ q (-(gl (d w)).coroot p)) a i =
      if a = i then ((q ^ (-vertexWeight w r ((gl (d w)).coroot p) i) : ℂˣ) : ℂ) else 0 := by
  rw [vertexRep_K, diagonal_apply]
  rcases eq_or_ne a i with rfl | h
  · simp only [if_true, vertexWeight]
    split_ifs <;> simp
  · simp [h]

theorem actSum_E_one (p : Fin (d w - 1)) :
    actSum w M i j (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p 1) =
      (if h : r = w ∧ (i : ℕ) = p + 1 then
        ((q ^ (-vertexWeight w c ((gl (d w)).coroot p) j) : ℂˣ) : ℂ) •
          M ⟨p, by have := i.isLt; omega⟩ j
      else 0) +
      if h : c = w ∧ (j : ℕ) = p then
        (-(↑q⁻¹ : ℂ)) • M i ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩
      else 0 := by
  rw [actSum, kronRep_E q _ _ p (vertexRep_E_two w r p) (dualVertexRep_E_two w c p)]
  simp only [Matrix.add_apply, kroneckerMap_apply, vertexRep_E_one, dualVertexRep_E_one,
    dualVertexRep_K_coroot, Matrix.one_apply, add_smul, Finset.sum_add_distrib,
    Fintype.sum_prod_type, mul_ite, ite_mul, one_mul, mul_zero, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨p, by have := i.isLt; omega⟩]
      · simp [h]
      · intro a _ ha
        simp [Fin.ext_iff] at ha
        simp [ha]
      · simp
    · exact Finset.sum_eq_zero fun a _ => if_neg fun e => h ⟨e.1, e.2.2⟩
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ,
      if_true]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩]
      · simp [h]
      · intro a _ ha
        simp [Fin.ext_iff] at ha
        simp [ha]
      · simp
    · exact Finset.sum_eq_zero fun a _ => if_neg fun e => h ⟨e.1, e.2.2⟩

theorem actSum_F_one (p : Fin (d w - 1)) :
    actSum w M i j (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p 1) =
      (if h : r = w ∧ (i : ℕ) = p then
        M ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩ j
      else 0) +
      if h : c = w ∧ (j : ℕ) = p + 1 then
        (-(q : ℂ) * ((q ^ (-vertexWeight w r ((gl (d w)).coroot p) i) : ℂˣ) : ℂ)) •
          M i ⟨p, by have := j.isLt; omega⟩
      else 0 := by
  rw [actSum, kronRep_F q _ _ p (vertexRep_F_two w r p) (dualVertexRep_F_two w c p)]
  simp only [Matrix.add_apply, kroneckerMap_apply, vertexRep_F_one, dualVertexRep_F_one,
    vertexRep_K_neg_coroot, Matrix.one_apply, add_smul, Finset.sum_add_distrib,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩]
      · simp [h]
      · intro a _ ha
        simp [Fin.ext_iff] at ha
        simp [ha]
      · simp
    · exact Finset.sum_eq_zero fun a _ => if_neg fun e => h ⟨e.1, e.2.2⟩
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ,
      if_true]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨p, by have := j.isLt; omega⟩]
      · simp [h, mul_comm]
      · intro a _ ha
        simp [Fin.ext_iff] at ha
        simp [ha]
      · simp
    · exact Finset.sum_eq_zero fun a _ => if_neg fun e => h ⟨e.1, e.2.2⟩

theorem dualVertexRep_K_mul_E (p : Fin (d w - 1)) (b j : Fin (d c)) :
    (dualVertexRep d q w c (RestrictedUq.K _ ℂ q ((gl (d w)).coroot p)) *
        dualVertexRep d q w c (RestrictedUq.E _ ℂ q p 1)) b j =
      if c = w ∧ (b : ℕ) = p + 1 ∧ (j : ℕ) = p then -1 else 0 := by
  rw [dualVertexRep_K, diagonal_mul, dualVertexRep_E_one]
  split_ifs with hc h
  · subst hc
    simp [coroot_single, lowIdx, highIdx, Fin.ext_iff, h.2.1]
  all_goals simp_all

theorem vertexRep_F_mul_K (p : Fin (d w - 1)) (a i : Fin (d r)) :
    (vertexRep d q w r (RestrictedUq.F _ ℂ q p 1) *
        vertexRep d q w r (RestrictedUq.K _ ℂ q (-(gl (d w)).coroot p))) a i =
      if r = w ∧ (a : ℕ) = p + 1 ∧ (i : ℕ) = p then (↑q⁻¹ : ℂ) else 0 := by
  rw [vertexRep_K, mul_diagonal, vertexRep_F_one]
  split_ifs with h hr
  · subst hr
    simp [coroot_single, lowIdx, highIdx, Fin.ext_iff, h.2.2]
  all_goals simp_all

theorem actSum_E_two (p : Fin (d w - 1)) :
    actSum w M i j (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p 2) =
      if h : r = w ∧ c = w ∧ (i : ℕ) = p + 1 ∧ (j : ℕ) = p then
        (-(↑q⁻¹ : ℂ)) •
          M ⟨p, by have := i.isLt; omega⟩ ⟨p + 1, by have := p.isLt; rw [h.2.1]; omega⟩
      else 0 := by
  rw [actSum, kronRep_E q _ _ p (vertexRep_E_two w r p) (dualVertexRep_E_two w c p)]
  simp only [Matrix.smul_apply, kroneckerMap_apply, vertexRep_E_one, dualVertexRep_K_mul_E,
    Fintype.sum_prod_type, smul_eq_mul, mul_ite, mul_zero, mul_neg, mul_one, ite_smul,
    zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨p, by have := i.isLt; omega⟩,
      Finset.sum_eq_single ⟨p + 1, by have := p.isLt; rw [h.2.1]; omega⟩]
    · simp [h]
    · exact fun b _ hb => by simp [Fin.ext_iff] at hb; simp [hb]
    · simp
    · exact fun a _ ha => by simp [Fin.ext_iff] at ha; simp [ha]
    · simp
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by grind [neg_zero, zero_smul]

theorem actSum_F_two (p : Fin (d w - 1)) :
    actSum w M i j (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p 2) =
      if h : r = w ∧ c = w ∧ (i : ℕ) = p ∧ (j : ℕ) = p + 1 then
        (-(q : ℂ)) •
          M ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩ ⟨p, by have := j.isLt; omega⟩
      else 0 := by
  rw [actSum, kronRep_F q _ _ p (vertexRep_F_two w r p) (dualVertexRep_F_two w c p)]
  simp only [Matrix.smul_apply, kroneckerMap_apply, vertexRep_F_mul_K, dualVertexRep_F_one,
    Fintype.sum_prod_type, smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_neg, ite_smul,
    zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩,
      Finset.sum_eq_single ⟨p, by have := j.isLt; omega⟩]
    · simp [h]
    · exact fun b _ hb => by simp [Fin.ext_iff] at hb; simp [hb]
    · simp
    · exact fun a _ ha => by simp [Fin.ext_iff] at ha; simp [ha]
    · simp
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by grind [neg_zero, zero_smul]

theorem actSum_E_high (p : Fin (d w - 1)) (m : ℕ) :
    actSum w M i j (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p (m + 3)) = 0 := by
  rw [actSum, kronRep_E q _ _ p (vertexRep_E_two w r p) (dualVertexRep_E_two w c p)]
  simp

theorem actSum_F_high (p : Fin (d w - 1)) (m : ℕ) :
    actSum w M i j (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p (m + 3)) = 0 := by
  rw [actSum, kronRep_F q _ _ p (vertexRep_F_two w r p) (dualVertexRep_F_two w c p)]
  simp

theorem actSum_one : actSum w M i j (1 : VertexUq d q w) = M i j := by
  rw [actSum, map_one, Fintype.sum_eq_single (i, j)]
  · simp
  · intro x hx
    simp [hx]

theorem actSum_mul (g h : VertexUq d q w) :
    actSum w M i j (g * h) =
      ∑ x : Fin (d r) × Fin (d c),
        kronRep (vertexRep d q w r) (dualVertexRep d q w c) h x (i, j) •
          actSum w M x.1 x.2 g := by
  simp only [actSum, map_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

variable {G : Q.MatrixFamily d A} {ρ : QuantumGlModuleAlgebra q d A}

/-- A standard action is given by the representations at the two ends. -/
theorem act_gen_eq (hρ : IsStandardAction G ρ) (x : Q.I₁ ⊕ Q.I₁)
    (i : Fin (d (Q.doubledSource x))) (j : Fin (d (Q.doubledTarget x))) (h : VertexUq d q w) :
    (ρ.atVertex w).act h (G x i j) = actSum w (G x) i j h := by
  revert i j h
  suffices H : ∀ (h : VertexUq d q w) i j,
      (ρ.atVertex w).act h (G x i j) = actSum w (G x) i j h from fun i j h => H h i j
  refine gl_induction q (fun a i j => ?_) (fun μ i j => ?_) (fun p m i j => ?_)
    (fun p m i j => ?_) (fun g g' hg hg' i j => ?_) (fun g g' hg hg' i j => ?_)
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have e : actSum w (G x) i j (a • (1 : VertexUq d q w)) = a • actSum w (G x) i j (1 : VertexUq d q w) := by
      simp only [actSum, map_smul, Matrix.smul_apply, Finset.smul_sum, smul_eq_mul, mul_smul]
    rw [e, actSum_one]
    rfl
  · rw [hρ.act_K, actSum_K]
  · match m with
    | 0 => rw [RestrictedUq.E_zero, map_one, actSum_one]; rfl
    | 1 => rw [hρ.act_E, actSum_E_one]
    | 2 => rw [hρ.act_E_two, actSum_E_two]
    | m + 3 => rw [(hρ.act_high w x i j p (m + 3) (by omega)).1, actSum_E_high]
  · match m with
    | 0 => rw [RestrictedUq.F_zero, map_one, actSum_one]; rfl
    | 1 => rw [hρ.act_F, actSum_F_one]
    | 2 => rw [hρ.act_F_two, actSum_F_two]
    | m + 3 => rw [(hρ.act_high w x i j p (m + 3) (by omega)).2, actSum_F_high]
  · simp [actSum, hg, hg', add_smul, Finset.sum_add_distrib]
  · rw [actSum_mul, map_mul, Module.End.mul_apply, hg', actSum, map_sum]
    simp only [map_smul, hg]

end QuantumGroup.QuiverFrobenius

end
