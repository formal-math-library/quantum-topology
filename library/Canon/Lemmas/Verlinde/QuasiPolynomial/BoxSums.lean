/-
Sums over boxes.
-/
import Canon.Lemmas.Verlinde.QuasiPolynomial.ConeFunctions

/-!
# Sums over boxes

The sum of a piecewise quasi-polynomial over the integral points of a box is a quasi-polynomial of
the length of its sides, from the length one on, if all pieces are cones.

## Main results

* `Verlinde.exists_polynomial_sum_piFinset`: sums over boxes.
* `Verlinde.exists_polynomial_sum_box`: solutions of linear congruences in a box.
* `Verlinde.exists_polynomial_card_simplex`: positive solutions of a linear inequality.
-/

open Polynomial hiding funext

namespace Verlinde

/-- Sums over boxes of the algebra of `V × ℤⁿ` belong to that of `V`. -/
theorem exists_sum_piFinset {n : ℕ} : ∀ {V : Type} [AddCommGroup V] (L : V →+ ℤ)
    {f : V × (Fin n → ℤ) → ℚ}, f ∈ coneFunctions (V × (Fin n → ℤ)) → ∃ g ∈ coneFunctions V, ∀ v,
      0 ≤ L v → ∑ a ∈ Fintype.piFinset fun _ : Fin n => Finset.range (L v).toNat,
        f (v, fun j => a j) = g v := by
  induction n with
  | zero =>
    intro V _ L f hf
    refine ⟨_, comp_mem_coneFunctions hf (AddMonoidHom.inl V (Fin 0 → ℤ)), fun v _ => ?_⟩
    rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
    exact congrArg (fun b => f (v, b)) (Subsingleton.elim _ _)
  | succ n ih =>
    intro V _ L f hf
    let M : (V × ℤ) × (Fin n → ℤ) →+ V × (Fin (n + 1) → ℤ) :=
      AddMonoidHom.mk' (fun w => (w.1.1, Fin.cons w.1.2 w.2)) fun w w' =>
        Prod.ext rfl (funext fun j => by cases j using Fin.cases <;> simp)
    obtain ⟨g, hg, h⟩ := ih (L.comp (AddMonoidHom.fst V ℤ)) (comp_mem_coneFunctions hf M)
    obtain ⟨g', hg', h'⟩ := exists_sum_range L hg
    refine ⟨g', hg', fun v hv => ?_⟩
    rw [← h' v hv]
    refine .trans ?_ ((Finset.sum_product' (Finset.range (L v).toNat)
      (Fintype.piFinset fun _ : Fin n => Finset.range (L v).toNat)
        fun a b => f (M ((v, (a : ℤ)), fun j => (b j : ℤ)))).trans
          (Finset.sum_congr rfl fun a _ => h (v, a) hv))
    refine Finset.sum_equiv (Fin.consEquiv fun _ => ℕ).symm (fun a => ?_) fun a _ => ?_
    · simp [Fin.forall_fin_succ, Fin.tail]
    · refine congrArg (fun b => f (v, b)) (funext fun j => ?_)
      cases j using Fin.cases <;> rfl

/-- On the positive integers the functions in the algebra are quasi-polynomials. -/
theorem exists_isQuasiPolynomial {f : ℤ → ℚ} (hf : f ∈ coneFunctions ℤ) :
    ∃ g, IsQuasiPolynomial g ∧ ∀ x, 0 < x → f x = g x := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨L, hf⟩ := hf
    have hL (x : ℤ) : L x = L 1 * x := by
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_zsmul, smul_eq_mul, mul_comm]
    obtain rfl | rfl | ⟨D, hD, r, rfl⟩ := hf
    · exact ⟨_, isQuasiPolynomial_linear (L 1) 0, fun x _ => by simp [hL x]⟩
    · refine ⟨_, isQuasiPolynomial_const (if 0 ≤ L 1 then 1 else 0), fun x hx => ?_⟩
      simp [hL x, hx]
    · exact ⟨_, isQuasiPolynomial_dvd hD (L 1) r, fun x _ => by simp only [hL x]⟩
  | algebraMap r => exact ⟨_, isQuasiPolynomial_const r, fun _ _ => rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨g', hg', h'⟩ := h'
    exact ⟨_, hg.add hg', fun x hx => congrArg₂ (· + ·) (h x hx) (h' x hx)⟩
  | mul f f' _ _ h h' =>
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨g', hg', h'⟩ := h'
    exact ⟨_, hg.mul hg', fun x hx => congrArg₂ (· * ·) (h x hx) (h' x hx)⟩

/-- Sums over boxes are quasi-polynomials of the length of their sides. -/
theorem exists_polynomial_sum_piFinset {J : Type*} [Fintype J] [DecidableEq J]
    {f : ℤ × (J → ℤ) → ℚ} (hf : f ∈ coneFunctions (ℤ × (J → ℤ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ p : ℚ[X], ∀ l : ℕ, 0 < l → l % D = r % D →
      ∑ a ∈ Fintype.piFinset fun _ : J => Finset.range l, f (l, fun j => a j) =
        p.eval (l : ℚ) := by
  let e := Fintype.equivFin J
  let M : ℤ × (Fin (Fintype.card J) → ℤ) →+ ℤ × (J → ℤ) :=
    AddMonoidHom.mk' (fun w => (w.1, w.2 ∘ e)) fun _ _ => rfl
  obtain ⟨g, hg, h⟩ := exists_sum_piFinset (AddMonoidHom.id ℤ) (comp_mem_coneFunctions hf M)
  obtain ⟨g', ⟨D, hD, hg'⟩, h'⟩ := exists_isQuasiPolynomial hg
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨p, hp⟩ := hg' r
  refine ⟨p.comp (C (D : ℚ)⁻¹ * (X - C (r : ℚ))), fun l hl hlr => ?_⟩
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  obtain ⟨y, hy⟩ := Nat.modEq_iff_dvd.1 hlr.symm
  have hy' : (D : ℚ)⁻¹ * ((l : ℚ) - r) = y := by
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
    exact_mod_cast hy
  rw [eval_comp, eval_mul, eval_sub, eval_C, eval_C, eval_X, hy', ← hp, ← eq_add_of_sub_eq' hy,
    ← h' l hl', ← h l hl'.le]
  refine Finset.sum_equiv (Equiv.arrowCongr e (Equiv.refl ℕ)) (fun a => ?_) fun a _ => ?_
  · simp [← e.symm.forall_congr_right (q := fun j => a j < l)]
  · exact congrArg (fun b => f (l, b)) (funext fun j => by simp)

/-- A number that is not too large is divisible by `l` if it is one of some multiples of `l`. -/
theorem sum_multiples {l s N : ℤ} (hl : 0 < l) (hs : |s| ≤ N * l) :
    ∑ m ∈ Finset.Icc (-N) N, (if s - m * l = 0 then 1 else 0) = if l ∣ s then (1 : ℚ) else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have hq : q ∈ Finset.Icc (-N) N := by
      rw [Finset.mem_Icc, ← abs_le]
      rw [abs_mul, abs_of_pos hl, mul_comm] at hs
      exact le_of_mul_le_mul_right hs hl
    rw [Finset.sum_eq_single_of_mem q hq fun m _ hm => if_neg fun h => hm ?_,
      if_pos (by ring)]
    exact mul_right_cancel₀ hl.ne' (by linarith)
  · exact Finset.sum_eq_zero fun m _ => if_neg fun h' => h ⟨m, by linarith⟩

/-- The numbers of solutions of linear congruences in a box, weighted by the distance from its
centre, are quasi-polynomials. -/
theorem exists_polynomial_sum_box {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) : ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ p : ℚ[X], ∀ l : ℕ, 0 < l → l % D = r % D →
      ∑ a ∈ Fintype.piFinset fun _ : J => Finset.range l,
        (if ∀ i, (l : ℤ) ∣ ∑ j, A i j * (a j : ℤ) then ∏ j, (2 * (a j : ℚ) + 1 - l) else 0) =
          p.eval (l : ℚ) := by
  let x (j : J) : ℤ × (J → ℤ) →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ => ℤ) j).comp (AddMonoidHom.snd ℤ (J → ℤ))
  let S (i : I) : ℤ × (J → ℤ) →+ ℤ := ∑ j, A i j • x j
  let N (i : I) : ℤ := ∑ j, |A i j|
  have hf : (∏ i, ∑ m ∈ Finset.Icc (-N i) (N i), fun w : ℤ × (J → ℤ) =>
      if (S i - m • AddMonoidHom.fst ℤ (J → ℤ)) w = 0 then 1 else 0) *
        ∏ j, ((2 : ℚ) • (fun w => (x j w : ℚ)) + 1 -
          fun w => (AddMonoidHom.fst ℤ (J → ℤ) w : ℚ)) ∈ coneFunctions (ℤ × (J → ℤ)) :=
    mul_mem (prod_mem fun i _ => sum_mem fun m _ => eq_zero_mem_coneFunctions _)
      (prod_mem fun j _ => sub_mem (add_mem (Subalgebra.smul_mem _ (hom_mem_coneFunctions _) _)
        (one_mem _)) (hom_mem_coneFunctions _))
  obtain ⟨D, hD, h⟩ := exists_polynomial_sum_piFinset hf
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨p, hp⟩ := h r
  refine ⟨p, fun l hl hlr => ?_⟩
  rw [← hp l hl hlr]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hS (i : I) : S i (l, fun j => a j) = ∑ j, A i j * (a j : ℤ) := by
    simp [S, x, AddMonoidHom.finsetSum_apply]
  have hs (i : I) : |∑ j, A i j * (a j : ℤ)| ≤ N i * l := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Finset.mem_range.1 (Fintype.mem_piFinset.1 ha j)).le) (abs_nonneg _)
  have h' (i : I) : (∑ m ∈ Finset.Icc (-N i) (N i), fun w : ℤ × (J → ℤ) =>
      if (S i - m • AddMonoidHom.fst ℤ (J → ℤ)) w = 0 then (1 : ℚ) else 0) (l, fun j => a j) =
        if (l : ℤ) ∣ ∑ j, A i j * (a j : ℤ) then 1 else 0 := by
    rw [← sum_multiples (by exact_mod_cast hl) (hs i), Finset.sum_apply, ← hS]
    rfl
  rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply, Finset.prod_congr rfl fun i _ => h' i,
    Finset.prod_ite_zero, Finset.prod_const_one, ite_mul, one_mul, zero_mul]
  simp [x]

/-- The number of solutions of a linear inequality in positive integers is a quasi-polynomial. -/
theorem exists_polynomial_card_simplex {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ p : ℚ[X], ∀ K : ℕ, 0 < K → K % D = r % D →
      (((Fintype.piFinset fun _ : I => Finset.range K).filter fun a =>
        (∀ i, 0 < a i) ∧ ∑ i, c i * a i < K).card : ℚ) = p.eval (K : ℚ) := by
  let x (i : I) : ℤ × (I → ℤ) →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ => ℤ) i).comp (AddMonoidHom.snd ℤ (I → ℤ))
  have hf : (∏ i, fun w => if 1 ≤ x i w then 1 else 0) * (fun w =>
      if 1 ≤ (AddMonoidHom.fst ℤ (I → ℤ) - ∑ i, (c i : ℤ) • x i) w then 1 else 0) ∈
        coneFunctions (ℤ × (I → ℤ)) :=
    mul_mem (prod_mem fun i _ => pos_mem_coneFunctions _) (pos_mem_coneFunctions _)
  obtain ⟨D, hD, h⟩ := exists_polynomial_sum_piFinset hf
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨p, hp⟩ := h r
  refine ⟨p, fun K hK hKr => ?_⟩
  rw [← hp K hK hKr, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ (i : I) : 0 < a i ↔ 1 ≤ x i (K, fun i => a i) := Int.natCast_pos.symm
  have h₂ : ∑ i, c i * a i < K ↔
      1 ≤ (AddMonoidHom.fst ℤ (I → ℤ) - ∑ i, (c i : ℤ) • x i) (K, fun i => a i) := by
    have : (∑ i, (c i : ℤ) • x i) (K, fun i => a i) = (∑ i, c i * a i : ℕ) := by
      simp [x, AddMonoidHom.finsetSum_apply]
    rw [AddMonoidHom.sub_apply, this, AddMonoidHom.coe_fst]
    omega
  rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_ite_zero, Finset.prod_const_one, ite_mul,
    one_mul, zero_mul, ← ite_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [h₁, h₂, Finset.mem_univ, true_imp_iff]

end Verlinde
