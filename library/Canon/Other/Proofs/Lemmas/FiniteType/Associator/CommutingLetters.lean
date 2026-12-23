import Canon.Other.Proofs.FiniteType.FreeSeries
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Group-like series at commuting letters

A group-like series without linear terms has constant value at any commuting values of its
letters: its parts of positive degree lie in every two-sided ideal that contains the commutators
of the letters, in particular in every submodule that is stable under the letters from the left
and under everything from the right.
-/

noncomputable section

namespace Canon.FreeSeries

open GradedCompletion TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {X : Type*} [Fintype X] {B : Type*} [Ring B]
  [Algebra R B] {Φ : FreeSeries R X}

/-- At commuting values of the letters the parts of positive degree of a group-like series
without linear terms vanish. -/
theorem map_component_eq_zero_of_commute (h : IsGroupLike Φ) (h1 : ∀ i, coeff [i] Φ = 0)
    (ψ : FreeAlgebra R X →ₐ[R] B) (hψ : ∀ x y, Commute (ψ x) (ψ y)) :
    ∀ k, k ≠ 0 → ψ (component k Φ) = 0 := by
  have rel : ∀ k, (2 : R) ^ k • ψ (component k Φ) =
      ∑ p ∈ Finset.antidiagonal k, ψ (component p.1 Φ) * ψ (component p.2 Φ) := fun k => by
    have e := congrArg (Algebra.TensorProduct.lift ψ ψ hψ) (h.2 k)
    simp only [map_sum, Algebra.TensorProduct.lift_tmul] at e
    rw [← e, component_eq_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [map_smul, smul_comm ((2 : R) ^ k)]
    refine congrArg _ ?_
    suffices ∀ w : List X, Algebra.TensorProduct.lift ψ ψ hψ (freeCoproduct (wordProd w)) =
        (2 : R) ^ w.length • ψ (wordProd w) by simpa using (this (List.ofFn f)).symm
    intro w
    induction w with
    | nil => simp [wordProd]
    | cons a w ih =>
      simp only [wordProd, List.map_cons, List.prod_cons, map_mul, List.length_cons] at ih ⊢
      rw [ih, show Algebra.TensorProduct.lift ψ ψ hψ (freeCoproduct (FreeAlgebra.ι R a)) =
        (2 : R) • ψ (FreeAlgebra.ι R a) by
          simp [freeCoproduct, two_smul], smul_mul_smul_comm, pow_succ']
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k, hk with
    | 1, _ =>
      rw [component_eq_sum, map_sum]
      exact Finset.sum_eq_zero fun f _ => by simp [List.ofFn_succ, h1]
    | k + 2, _ =>
      have e := rel (k + 2)
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', h.1, map_one,
        one_mul, mul_one, Finset.sum_eq_zero fun p hp => ?_] at e
      swap
      · rw [Finset.mem_antidiagonal] at hp
        rw [ih (p.1 + 1) (by omega) (by omega), zero_mul]
      have hu : IsUnit ((2 : R) ^ (k + 2) - 2) := by
        have hq : (2 : ℚ) ^ (k + 2) - 2 ≠ 0 := by
          have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          rw [pow_add]; linarith
        simpa [map_sub, map_pow, map_ofNat] using
          (isUnit_iff_ne_zero.2 hq).map (algebraMap ℚ R)
      refine (IsUnit.smul_eq_zero hu).1 ?_
      rw [sub_smul, e, two_smul]
      abel

/-- A right ideal, stable from the left under the values of the letters, that contains their
commutators contains the parts of positive degree of a group-like series without linear terms. -/
theorem map_component_mem_of_commutators (h : IsGroupLike Φ) (h1 : ∀ i, coeff [i] Φ = 0)
    (φ : FreeAlgebra R X →ₐ[R] B) (M : Submodule R B)
    (hl : ∀ i, ∀ q ∈ M, φ (FreeAlgebra.ι R i) * q ∈ M) (hr : ∀ q ∈ M, ∀ x, q * φ x ∈ M)
    (hc : ∀ i j, φ (FreeAlgebra.ι R i) * φ (FreeAlgebra.ι R j) -
      φ (FreeAlgebra.ι R j) * φ (FreeAlgebra.ι R i) ∈ M) :
    ∀ k, k ≠ 0 → φ (component k Φ) ∈ M := by
  have hl' : ∀ x, ∀ q ∈ M, φ x * q ∈ M := fun x => by
    induction x using FreeAlgebra.induction with
    | grade0 r => intro q hq; rw [AlgHom.commutes, ← Algebra.smul_def]; exact M.smul_mem r hq
    | grade1 i => exact hl i
    | mul a b ha hb => intro q hq; rw [map_mul, mul_assoc]; exact ha _ (hb q hq)
    | add a b ha hb =>
      intro q hq; rw [map_add, add_mul]; exact M.add_mem (ha q hq) (hb q hq)
  let I : Ideal (FreeAlgebra R X) :=
    { carrier := φ ⁻¹' M
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_preimage, map_add]; exact M.add_mem ha hb
      smul_mem' := fun c {x} hx => by
        simp only [Set.mem_preimage, smul_eq_mul, map_mul]; exact hl' c _ hx }
  have hI : I.IsTwoSided := ⟨fun {a} b ha => by
    show φ (a * b) ∈ M
    rw [map_mul]; exact hr _ ha b⟩
  have hgen : ∀ i j, Commute (Ideal.Quotient.mkₐ R I (FreeAlgebra.ι R i))
      (Ideal.Quotient.mkₐ R I (FreeAlgebra.ι R j)) := fun i j => by
    refine (map_mul _ _ _).symm.trans ((Ideal.Quotient.eq.2 ?_).trans (map_mul _ _ _))
    show φ _ ∈ M
    simpa using hc i j
  have hψ : ∀ x y, Commute (Ideal.Quotient.mkₐ R I x) (Ideal.Quotient.mkₐ R I y) := fun x y => by
    induction y using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
    | grade1 j =>
      induction x using FreeAlgebra.induction with
      | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
      | grade1 i => exact hgen i j
      | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
      | add a b ha hb => rw [map_add]; exact ha.add_left hb
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  intro k hk
  have := map_component_eq_zero_of_commute h h1 _ hψ k hk
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end Canon.FreeSeries

end
