import Canon.QHolonomic.QWeylAlgebra
import Mathlib

/-!
# Relations and normal forms in the `q`-Weyl algebra

The generators of the `q`-Weyl algebra satisfy its defining relations, and families in an
algebra that satisfy these relations give values of the letters to which the universal property
applies. The generators of one variable satisfy
`E ^ b * Q ^ a = q ^ (a * b) • (Q ^ a * E ^ b)`, so that every element of the algebra of one
variable is a linear combination of the normally ordered monomials `Q ^ a * E ^ b`. These
monomials are linearly independent over every commutative ring and for every `q`: the algebra
acts on the free module on `ℕ × ℕ` as it would act on them by left multiplication.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

namespace QWeylAlgebra

variable {R : Type*} [CommRing R] {q : R} {ι : Type*}

/-- The `q`-commutation relation `E i * Q i = q • (Q i * E i)`. -/
theorem E_mul_Q (i : ι) : E q i * Q q i = q • (Q q i * E q i) := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inl ⟨i, rfl, rfl⟩)
  rw [map_mul, map_smul, map_mul] at h
  exact h

/-- `Q i` commutes with `E j` for `i ≠ j`. -/
theorem Q_mul_E {i j : ι} (hij : i ≠ j) : Q q i * E q j = E q j * Q q i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩))
  rw [map_mul, map_mul] at h
  exact h

/-- The generators `Q i` commute with each other. -/
theorem Q_mul_Q (i j : ι) : Q q i * Q q j = Q q j * Q q i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)))
  rw [map_mul, map_mul] at h
  exact h

/-- The generators `E i` commute with each other. -/
theorem E_mul_E (i j : ι) : E q i * E q j = E q j * E q i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl⟩)))
  rw [map_mul, map_mul] at h
  exact h

/-- Two families `fQ`, `fE` in an `R`-algebra `B` that satisfy the defining relations of the
`q`-Weyl algebra give values of the letters for which the two sides of every defining relation
agree: the hypothesis of the universal property `QWeylAlgebra.lift`. -/
theorem lift_eq_of_rel {B : Type*} [Semiring B] [Algebra R B] (fQ fE : ι → B)
    (hEQ : ∀ i, fE i * fQ i = q • (fQ i * fE i))
    (hQE : ∀ i j, i ≠ j → fQ i * fE j = fE j * fQ i)
    (hQQ : ∀ i j, fQ i * fQ j = fQ j * fQ i) (hEE : ∀ i j, fE i * fE j = fE j * fE i)
    ⦃x y : FreeAlgebra R (ι ⊕ ι)⦄ (h : Rel q ι x y) :
    FreeAlgebra.lift R (Sum.elim fQ fE) x = FreeAlgebra.lift R (Sum.elim fQ fE) y := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
  · simp [hEQ]
  · simp [hQE i j hij]
  · simp [hQQ]
  · simp [hEE]

/-- Induction on the elements of the `q`-Weyl algebra: a property that holds for the scalars
and the generators and is preserved by sums and products holds for every element. -/
theorem induction {C : QWeylAlgebra R q ι → Prop}
    (h_alg : ∀ r : R, C (algebraMap R (QWeylAlgebra R q ι) r)) (hQ : ∀ i, C (Q q i))
    (hE : ∀ i, C (E q i)) (h_add : ∀ x y, C x → C y → C (x + y))
    (h_mul : ∀ x y, C x → C y → C (x * y)) (P : QWeylAlgebra R q ι) : C P := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel q ι) P
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact h_alg r
  | grade1 x =>
    rcases x with i | i
    · exact hQ i
    · exact hE i
  | add x y hx hy =>
    rw [map_add]
    exact h_add _ _ hx hy
  | mul x y hx hy =>
    rw [map_mul]
    exact h_mul _ _ hx hy

/-- Moving `E i` to the right of a power of `Q i` costs the factor `q ^ a`. -/
theorem E_mul_Q_pow (i : ι) (a : ℕ) : E q i * Q q i ^ a = q ^ a • (Q q i ^ a * E q i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, E_mul_Q, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

/-- Moving a power of `E i` to the right of a power of `Q i` costs the factor `q ^ (a * b)`. -/
theorem E_pow_mul_Q_pow (i : ι) (a b : ℕ) :
    E q i ^ b * Q q i ^ a = q ^ (a * b) • (Q q i ^ a * E q i ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_assoc, E_mul_Q_pow, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    ring

/-- The product of two normally ordered monomials of one variable. -/
theorem monomial_mul_monomial (i : ι) (a b c d : ℕ) :
    (Q q i ^ a * E q i ^ b) * (Q q i ^ c * E q i ^ d) =
      q ^ (c * b) • (Q q i ^ (a + c) * E q i ^ (b + d)) := by
  rw [mul_assoc, ← mul_assoc (E q i ^ b), E_pow_mul_Q_pow, smul_mul_assoc, mul_smul_comm,
    mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]

/-- In one variable the normally ordered monomials `Q ^ a * E ^ b` span the `q`-Weyl algebra. -/
theorem span_Q_pow_mul_E_pow [Unique ι] :
    Submodule.span R (Set.range fun p : ℕ × ℕ =>
      Q q (default : ι) ^ p.1 * E q (default : ι) ^ p.2) = ⊤ := by
  set S := Submodule.span R (Set.range fun p : ℕ × ℕ =>
    Q q (default : ι) ^ p.1 * E q (default : ι) ^ p.2) with hS
  have hQ : ∀ x ∈ S, Q q (default : ι) * x ∈ S := by
    intro x hx
    have hle : S ≤ Submodule.comap (LinearMap.mulLeft R (Q q (default : ι))) S := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ']
      exact Submodule.subset_span ⟨(p.1 + 1, p.2), rfl⟩
    exact hle hx
  have hE : ∀ x ∈ S, E q (default : ι) * x ∈ S := by
    intro x hx
    have hle : S ≤ Submodule.comap (LinearMap.mulLeft R (E q (default : ι))) S := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [← mul_assoc, E_mul_Q_pow, smul_mul_assoc, mul_assoc, ← pow_succ']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p.1, p.2 + 1), rfl⟩)
    exact hle hx
  have key : ∀ (P : QWeylAlgebra R q ι), ∀ x ∈ S, P * x ∈ S := by
    intro P
    induction P using QWeylAlgebra.induction with
    | h_alg r =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hx
    | hQ i =>
      rw [Unique.eq_default i]
      exact hQ
    | hE i =>
      rw [Unique.eq_default i]
      exact hE
    | h_add x y hx hy =>
      intro z hz
      rw [add_mul]
      exact Submodule.add_mem _ (hx z hz) (hy z hz)
    | h_mul x y hx hy =>
      intro z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  rw [eq_top_iff]
  intro P _
  have h1 : (1 : QWeylAlgebra R q ι) ∈ S :=
    Submodule.subset_span ⟨(0, 0), by simp⟩
  have := key P 1 h1
  rwa [mul_one] at this

/-- The operator on the free module on `ℕ × ℕ` that raises the first index by one: the action
of `Q` on the monomials `Q ^ a * E ^ b` by left multiplication. -/
def monomialQ (R : Type*) [CommRing R] : Module.End R (ℕ × ℕ →₀ R) :=
  Finsupp.lmapDomain R R fun p : ℕ × ℕ => (p.1 + 1, p.2)

/-- The operator on the free module on `ℕ × ℕ` that raises the second index by one and
multiplies by `q ^ a`, with `a` the first index: the action of `E` on the monomials
`Q ^ a * E ^ b` by left multiplication. -/
def monomialE (q : R) : Module.End R (ℕ × ℕ →₀ R) :=
  Finsupp.linearCombination R fun p : ℕ × ℕ => Finsupp.single (p.1, p.2 + 1) (q ^ p.1)

theorem monomialQ_single (p : ℕ × ℕ) (c : R) :
    monomialQ R (Finsupp.single p c) = Finsupp.single (p.1 + 1, p.2) c := by
  simp [monomialQ]

theorem monomialE_single (p : ℕ × ℕ) (c : R) :
    monomialE q (Finsupp.single p c) = Finsupp.single (p.1, p.2 + 1) (c * q ^ p.1) := by
  simp [monomialE, Finsupp.linearCombination_single]

theorem monomialE_mul_monomialQ : monomialE q * monomialQ R = q • (monomialQ R * monomialE q) := by
  refine Finsupp.lhom_ext fun p c => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, monomialQ_single, monomialE_single,
    Finsupp.smul_single, smul_eq_mul]
  congr 1
  ring

open Classical in
/-- The representation of the `q`-Weyl algebra on the free module on `ℕ × ℕ` in which the
generators of the variable `i` act as on the monomials `Q i ^ a * E i ^ b` and the generators
of the other variables act by zero. -/
def monomialRep (q : R) (i : ι) : QWeylAlgebra R q ι →ₐ[R] Module.End R (ℕ × ℕ →₀ R) :=
  lift (Sum.elim (fun j => if j = i then monomialQ R else 0)
      fun j => if j = i then monomialE q else 0)
    (lift_eq_of_rel _ _
      (fun j => by
        by_cases hj : j = i
        · simp only [hj, if_true]
          exact monomialE_mul_monomialQ
        · simp [hj])
      (fun j k hjk => by
        by_cases hj : j = i
        · have hk : k ≠ i := fun hk => hjk (hj.trans hk.symm)
          simp [hk]
        · simp [hj])
      (fun j k => by
        by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk])
      (fun j k => by
        by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]))

theorem monomialRep_Q (i : ι) : monomialRep q i (Q q i) = monomialQ R := by
  rw [monomialRep, lift_Q]
  simp

theorem monomialRep_E (i : ι) : monomialRep q i (E q i) = monomialE q := by
  rw [monomialRep, lift_E]
  simp

theorem monomialQ_pow_single (a : ℕ) (p : ℕ × ℕ) (c : R) :
    (monomialQ R ^ a) (Finsupp.single p c) = Finsupp.single (p.1 + a, p.2) c := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, monomialQ_single, ih]
    congr 2
    ring

theorem monomialE_pow_single_zero (b : ℕ) (k : ℕ) (c : R) :
    (monomialE q ^ b) (Finsupp.single (0, k) c) = Finsupp.single (0, k + b) c := by
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Module.End.mul_apply, monomialE_single]
    simp only [pow_zero, mul_one]
    rw [ih]
    congr 2
    ring

/-- The monomial `Q i ^ a * E i ^ b` sends the basis vector of index `(0, 0)` to the basis
vector of index `(a, b)`. -/
theorem monomialRep_monomial_apply (i : ι) (a b : ℕ) :
    monomialRep q i (Q q i ^ a * E q i ^ b) (Finsupp.single (0, 0) 1) =
      Finsupp.single (a, b) 1 := by
  rw [map_mul, map_pow, map_pow, monomialRep_Q, monomialRep_E, Module.End.mul_apply,
    monomialE_pow_single_zero, monomialQ_pow_single]
  simp

/-- The normally ordered monomials `Q i ^ a * E i ^ b` of one variable are linearly independent,
over every commutative ring and for every `q`. -/
theorem linearIndependent_Q_pow_mul_E_pow (q : R) (i : ι) :
    LinearIndependent R fun p : ℕ × ℕ => Q q i ^ p.1 * E q i ^ p.2 := by
  have h : LinearIndependent R fun p : ℕ × ℕ => (Finsupp.single p 1 : ℕ × ℕ →₀ R) := by
    have h0 := (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).linearIndependent
    rwa [Finsupp.coe_basisSingleOne] at h0
  refine LinearIndependent.of_comp
    ((LinearMap.applyₗ (Finsupp.single ((0, 0) : ℕ × ℕ) (1 : R))).comp
      (monomialRep q i).toLinearMap) ?_
  convert h using 1
  funext p
  exact monomialRep_monomial_apply i p.1 p.2

end QWeylAlgebra

end QHolonomic

end
