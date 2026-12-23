import Canon.Lemmas.Soergel.Rasmussen.Complex
import Canon.Soergel.Rouquier

/-!
# Rouquier complexes are balanced

A complex of bimodules over the polynomial ring is balanced for the exponent `N + 1` when the
power sum `∑ i, x_i^(N+1)` acts on it alike from the left and from the right. The regular
bimodule is balanced, so is the bimodule `B_i = R ⊗_{R^s} R`, because the power sum is a
symmetric polynomial, and the property passes to grading shifts, cones and tensor products over
the polynomial ring. Hence the Rouquier complex of every braid word is balanced.

* `Soergel.isBalanced_rouquierEH`: the Rouquier complex of a braid word is balanced for every
  exponent.
-/

noncomputable section

open TensorProduct

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A complex of bimodules is balanced exactly when the left and the right multiplication by the
power sum of the variables agree on every element. -/
theorem isBalanced_iff (M : BimoduleComplex k n) (N : ℕ) :
    M.IsBalanced N ↔
      ∀ m : M.carrier, ∑ i, (M.xl i ^ (N + 1)) m = ∑ i, (M.xr i ^ (N + 1)) m := by
  rw [IsBalanced, LinearMap.ext_iff]
  refine forall_congr' fun m => ?_
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  simp only [LinearMap.sub_apply, Finset.sum_sub_distrib, sub_eq_zero]

/-- A grading shift of a balanced complex is balanced. -/
theorem IsBalanced.shift {M : BimoduleComplex k n} {N : ℕ} (h : M.IsBalanced N) (a b : ℤ) :
    (M.shift a b).IsBalanced N :=
  h

/-- The cone of a map between balanced complexes is balanced. -/
theorem IsBalanced.cone {A B : BimoduleComplex k n} {N : ℕ} (hA : A.IsBalanced N)
    (hB : B.IsBalanced N) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) : (BimoduleComplex.cone A B f hf hd).IsBalanced N := by
  rw [isBalanced_iff] at hA hB ⊢
  have hl : ∀ (i : Fin n) (j : ℕ) (m : (BimoduleComplex.cone A B f hf hd).carrier),
      (((BimoduleComplex.cone A B f hf hd).xl i) ^ j) m = ((A.xl i ^ j) m.1, (B.xl i ^ j) m.2) := by
    intro i j
    induction j with
    | zero => intro m; rfl
    | succ j ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ, Module.End.mul_apply,
        Module.End.mul_apply]
      rfl
  have hr : ∀ (i : Fin n) (j : ℕ) (m : (BimoduleComplex.cone A B f hf hd).carrier),
      (((BimoduleComplex.cone A B f hf hd).xr i) ^ j) m = ((A.xr i ^ j) m.1, (B.xr i ^ j) m.2) := by
    intro i j
    induction j with
    | zero => intro m; rfl
    | succ j ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ, Module.End.mul_apply,
        Module.End.mul_apply]
      rfl
  intro m
  rw [Finset.sum_congr rfl fun i _ => hl i (N + 1) m,
    Finset.sum_congr rfl fun i _ => hr i (N + 1) m]
  refine Prod.ext ?_ ?_
  · have h1 : (∑ i, ((A.xl i ^ (N + 1)) m.1, (B.xl i ^ (N + 1)) m.2)).1 =
        ∑ i, (A.xl i ^ (N + 1)) m.1 := Prod.fst_sum
    have h2 : (∑ i, ((A.xr i ^ (N + 1)) m.1, (B.xr i ^ (N + 1)) m.2)).1 =
        ∑ i, (A.xr i ^ (N + 1)) m.1 := Prod.fst_sum
    exact h1.trans ((hA m.1).trans h2.symm)
  · have h1 : (∑ i, ((A.xl i ^ (N + 1)) m.1, (B.xl i ^ (N + 1)) m.2)).2 =
        ∑ i, (B.xl i ^ (N + 1)) m.2 := Prod.snd_sum
    have h2 : (∑ i, ((A.xr i ^ (N + 1)) m.1, (B.xr i ^ (N + 1)) m.2)).2 =
        ∑ i, (B.xr i ^ (N + 1)) m.2 := Prod.snd_sum
    exact h1.trans ((hB m.2).trans h2.symm)

/-- The tensor product over the polynomial ring of two balanced complexes is balanced. -/
theorem IsBalanced.tensor {M M' : BimoduleComplex k n} {N : ℕ} (hM : M.IsBalanced N)
    (hM' : M'.IsBalanced N) : (BimoduleComplex.tensor M M').IsBalanced N := by
  rw [isBalanced_iff] at hM hM' ⊢
  let q : M.carrier ⊗[k] M'.carrier →ₗ[k] (BimoduleComplex.tensor M M').carrier :=
    (tensorKer M M').mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hl : ∀ (i : Fin n) (j : ℕ) (m : M.carrier) (m' : M'.carrier),
      (((BimoduleComplex.tensor M M').xl i) ^ j) (q (m ⊗ₜ[k] m')) =
        q ((M.xl i ^ j) m ⊗ₜ[k] m') := by
    intro i j
    induction j with
    | zero => intro m m'; rfl
    | succ j ih =>
      intro m m'
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      rfl
  have hr : ∀ (i : Fin n) (j : ℕ) (m : M.carrier) (m' : M'.carrier),
      (((BimoduleComplex.tensor M M').xr i) ^ j) (q (m ⊗ₜ[k] m')) =
        q (m ⊗ₜ[k] (M'.xr i ^ j) m') := by
    intro i j
    induction j with
    | zero => intro m m'; rfl
    | succ j ih =>
      intro m m'
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      rfl
  have hrel : ∀ (i : Fin n) (j : ℕ) (m : M.carrier) (m' : M'.carrier),
      q ((M.xr i ^ j) m ⊗ₜ[k] m') = q (m ⊗ₜ[k] (M'.xl i ^ j) m') := by
    intro i j
    induction j with
    | zero => intro m m'; rfl
    | succ j ih =>
      intro m m'
      have h1 : q (M.xr i ((M.xr i ^ j) m) ⊗ₜ[k] m') = q ((M.xr i ^ j) m ⊗ₜ[k] M'.xl i m') := by
        rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, _, _, rfl⟩)
      rw [pow_succ', Module.End.mul_apply, h1, ih, pow_succ, Module.End.mul_apply]
  have key : ∀ t : M.carrier ⊗[k] M'.carrier,
      ∑ i, (((BimoduleComplex.tensor M M').xl i) ^ (N + 1)) (q t) =
        ∑ i, (((BimoduleComplex.tensor M M').xr i) ^ (N + 1)) (q t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m m' =>
      rw [Finset.sum_congr rfl fun i _ => hl i (N + 1) m m',
        Finset.sum_congr rfl fun i _ => hr i (N + 1) m m', ← map_sum, ← map_sum,
        ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum, hM m, ← hM' m',
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => hrel i (N + 1) m m'
    | add t t' ht ht' =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [ht, ht']
  intro x
  obtain ⟨t, rfl⟩ := hq x
  exact key t

end BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- The regular bimodule is balanced. -/
theorem isBalanced_regular (N : ℕ) : (regular k n).IsBalanced N :=
  Finset.sum_eq_zero fun _ _ => sub_self _

/-- The power sums of the variables are invariant under the transposition of two variables. -/
theorem psum_mem_invariants (i : Fin (n - 1)) (N : ℕ) :
    (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (N + 1)) ∈ invariants k n i := by
  rw [mem_invariants, swapVar, map_sum]
  simp only [map_pow, MvPolynomial.rename_X]
  exact Equiv.sum_comp (Equiv.swap (lo n i) (hi n i))
    (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (N + 1))

/-- The bimodule `B_i` is balanced. -/
theorem isBalanced_soergel (i : Fin (n - 1)) (N : ℕ) : (soergel k n i).IsBalanced N := by
  rw [BimoduleComplex.isBalanced_iff]
  have hpow : ∀ (a : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) (j : ℕ)
      (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      ((LinearMap.mulLeft k a) ^ j) t = a ^ j * t := by
    intro a j
    induction j with
    | zero => intro t; simp
    | succ j ih =>
      intro t
      rw [pow_succ, Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ, mul_assoc]
  have key : ∀ t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k,
      ∑ j : Fin n, ((LinearMap.mulLeft k
          ((MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
            (1 : MvPolynomial (Fin n) k))) ^ (N + 1)) t =
        ∑ j : Fin n, ((LinearMap.mulLeft k
          ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
            (MvPolynomial.X j : MvPolynomial (Fin n) k))) ^ (N + 1)) t := by
    intro t
    simp only [hpow, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum,
      tmul_one_eq_one_tmul k n i _ (psum_mem_invariants k n i N)]
  exact key

/-- The complex of a positive crossing is balanced. -/
theorem isBalanced_positiveEH (i : Fin (n - 1)) (N : ℕ) : (positiveEH k n i).IsBalanced N :=
  BimoduleComplex.IsBalanced.cone (isBalanced_soergel k n i N)
    ((isBalanced_regular k n N).shift (-1) 1) _ _ _

/-- The complex of a negative crossing is balanced. -/
theorem isBalanced_negativeEH (i : Fin (n - 1)) (N : ℕ) : (negativeEH k n i).IsBalanced N :=
  BimoduleComplex.IsBalanced.cone ((isBalanced_regular k n N).shift 1 (-1))
    (isBalanced_soergel k n i N) _ _ _

/-- The Rouquier complex of a braid word is balanced for every exponent: the power sums of the
variables act on it alike from the left and from the right. -/
theorem isBalanced_rouquierEH (w : List (Fin (n - 1) × Bool)) (N : ℕ) :
    (rouquierEH k n w).IsBalanced N := by
  induction w with
  | nil => exact isBalanced_regular k n N
  | cons x w ih =>
    change (BimoduleComplex.tensor (if x.2 then positiveEH k n x.1 else negativeEH k n x.1)
      (rouquierEH k n w)).IsBalanced N
    refine BimoduleComplex.IsBalanced.tensor ?_ ih
    split_ifs
    · exact isBalanced_positiveEH k n x.1 N
    · exact isBalanced_negativeEH k n x.1 N

end Soergel
