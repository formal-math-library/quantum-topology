import Canon.Lemmas.MainEquivalence.Coefficients.LineOperators
import Canon.Lemmas.MainEquivalence.Coefficients.PolynomialOperators
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Fin

/-!
# Rings of polynomials as rings of polynomials in one variable

A ring of polynomials in `n + 1` variables over `S` is a ring of polynomials in the first variable
over the ring of polynomials in the others.

## Main results

* `DerivedGeometry.IsMonomialBasis.exists_basis_nat`: the powers of the first variable are a basis.
-/

universe u

noncomputable section

open MvPolynomial (aeval monomial pderiv)
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

theorem Finsupp.cons_add_cons {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    (s + t).cons (i + j) = s.cons i + t.cons j := by
  ext l
  induction l using Fin.cases <;> simp

namespace DerivedGeometry.IsMonomialBasis

section Basis

variable {S B : Type*} [CommRing S] [CommRing B] [Algebra S B] {n : ℕ}

/-- The polynomials in all variables but the first. -/
def otherVariables (b : Module.Basis (Fin (n + 1) →₀ ℕ) S B) : MvPolynomial (Fin n) S →ₐ[S] B :=
  aeval fun j => b (.single j.succ 1)

variable {b : Module.Basis (Fin (n + 1) →₀ ℕ) S B} (hb : IsMonomialBasis b)
include hb

/-- Their monomials are those without the first variable. -/
theorem otherVariables_monomial (m : Fin n →₀ ℕ) :
    otherVariables b (monomial m 1) = b (m.cons 0) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [hb.zero_eq_one]
  | add m m' h h' =>
    rw [← one_mul (1 : S), ← MvPolynomial.monomial_mul, map_mul, h, h', ← hb.add_eq_mul,
      ← Finsupp.cons_add_cons, add_zero]
  | single i e =>
    rw [Finsupp.cons_zero_single_eq_single_succ, hb.basis_single, ← MvPolynomial.X_pow_eq_monomial,
      map_pow, otherVariables, MvPolynomial.aeval_X]

/-- Monomials as multiples of powers of the first variable. -/
theorem basis_cons (i : ℕ) (m : Fin n →₀ ℕ) :
    b (m.cons i) = otherVariables b (monomial m 1) * b (.single 0 i) := by
  rw [hb.otherVariables_monomial, ← hb.add_eq_mul, ← Finsupp.cons_zero_eq_single_zero,
    ← Finsupp.cons_add_cons, zero_add, add_zero]

variable [Algebra (MvPolynomial (Fin n) S) B]
  (hA : ∀ p : MvPolynomial (Fin n) S, algebraMap _ B p = otherVariables b p)
include hA

/-- **The powers of the first variable are a basis** over the polynomials in the others. -/
theorem exists_basis_nat : ∃ b₀ : Module.Basis ℕ (MvPolynomial (Fin n) S) B,
    IsMonomialBasis b₀ ∧ ∀ i, b₀ i = b (.single 0 i) := by
  have : IsScalarTower S (MvPolynomial (Fin n) S) B :=
    .of_algebraMap_eq fun s => ((hA _).trans ((otherVariables b).commutes s)).symm
  let L : (ℕ →₀ MvPolynomial (Fin n) S) →ₗ[MvPolynomial (Fin n) S] B :=
    Finsupp.linearCombination _ fun i => b (.single 0 i)
  let c := Finsupp.basis fun _ : ℕ => MvPolynomial.basisMonomials (Fin n) S
  let e : (Σ _ : ℕ, Fin n →₀ ℕ) ≃ (Fin (n + 1) →₀ ℕ) :=
    { toFun := fun p => p.2.cons p.1
      invFun := fun m => ⟨m 0, m.tail⟩
      left_inv := fun p => by simp
      right_inv := fun m => m.cons_tail }
  have hL : L.restrictScalars S = (c.equiv b e).toLinearMap := c.ext fun p => by
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Finsupp.coe_basis]
    refine (Finsupp.linearCombination_single _ _ _).trans ?_
    rw [MvPolynomial.coe_basisMonomials, Algebra.smul_def, hA]
    exact (hb.basis_cons p.1 p.2).symm
  have hL' : Function.Bijective L := by
    show Function.Bijective (L.restrictScalars S)
    rw [hL]
    exact (c.equiv b e).bijective
  let b₀ : Module.Basis ℕ (MvPolynomial (Fin n) S) B := .ofRepr (LinearEquiv.ofBijective L hL').symm
  have hb₀ (i : ℕ) : b₀ i = b (.single 0 i) :=
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  refine ⟨b₀, ⟨?_, fun i j => ?_⟩, hb₀⟩
  · rw [hb₀, Finsupp.single_zero, hb.zero_eq_one]
  · rw [hb₀, hb₀, hb₀, Finsupp.single_add, hb.add_eq_mul]

omit hb in
/-- The derivative along the first variable is a derivation over the polynomials in the others. -/
theorem exists_derivation_eq {D : Derivation S B B}
    (hD : ∀ j : Fin n, D (b (.single j.succ 1)) = 0) :
    ∃ D₀ : Derivation (MvPolynomial (Fin n) S) B B, ∀ x, D₀ x = D x := by
  have : IsScalarTower S (MvPolynomial (Fin n) S) B :=
    .of_algebraMap_eq fun s => ((hA _).trans ((otherVariables b).commutes s)).symm
  have h (p : MvPolynomial (Fin n) S) : D (algebraMap _ B p) = 0 :=
    Derivation.congr_fun (MvPolynomial.derivation_ext
      (D₁ := D.compAlgebraMap (MvPolynomial (Fin n) S)) (D₂ := 0) fun i => by
        simpa [hA, otherVariables] using hD i) p
  exact ⟨Derivation.mk' { D with
    map_smul' := fun p x => by
      simp [Algebra.smul_def, h] } fun x y => D.leibniz x y, fun _ => rfl⟩

end Basis

section Operators

variable {k S B : Type u} [CommRing k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {n : ℕ} {b : Module.Basis (Fin (n + 1) →₀ ℕ) S B}
  (hb : IsMonomialBasis b) [Algebra (MvPolynomial (Fin n) S) B]
  [IsScalarTower k (MvPolynomial (Fin n) S) B]
  (hA : ∀ p : MvPolynomial (Fin n) S, algebraMap _ B p = otherVariables b p)
  {b₀ : Module.Basis ℕ (MvPolynomial (Fin n) S) B} (hb₀ : IsMonomialBasis b₀)
  (h₀ : ∀ i, b₀ i = b (.single 0 i))
include hA h₀

/-- Operators on coefficients act in two steps. -/
theorem operatorMap_operatorMap (P : differentialOperators k S) :
    hb₀.operatorMap k ((isMonomialBasis_mvPolynomial (Fin n) S).operatorMap k P) =
      hb.operatorMap k P :=
  Subtype.ext (hom_ext_basis b fun s m => by
    have h (s : S) : s • b m = (s • MvPolynomial.basisMonomials (Fin n) S m.tail) • b₀ (m 0) := by
      rw [h₀, Algebra.smul_def (s • _), hA, map_smul, smul_mul_assoc]
      exact congrArg (s • ·) ((congrArg b m.cons_tail.symm).trans (hb.basis_cons _ _))
    rw [operatorMap_smul, h, h, operatorMap_smul, operatorMap_smul])

variable {D : Fin (n + 1) → Derivation S B B}
  (hD : ∀ i j, D i (b (.single j 1)) = if i = j then 1 else 0)
include hD

/-- The derivatives along the other variables act on coefficients. -/
theorem operatorMap_pderiv (i : Fin n) :
    hb₀.operatorMap k (relativeOperator k S (MvPolynomial (Fin n) S) (pderiv i)) =
      relativeOperator k S B (D i.succ) :=
  Subtype.ext (hom_ext_basis b₀ fun p j => by
    have : IsScalarTower S (MvPolynomial (Fin n) S) B :=
      .of_algebraMap_eq fun s => ((hA _).trans ((otherVariables b).commutes s)).symm
    have h : D i.succ (algebraMap _ B p) = algebraMap _ B (pderiv i p) :=
      Derivation.congr_fun (MvPolynomial.derivation_ext
        (D₁ := (D i.succ).compAlgebraMap (MvPolynomial (Fin n) S))
        (D₂ := (Algebra.linearMap (MvPolynomial (Fin n) S) B).compDer (pderiv i)) fun l => by
          simp [hA, otherVariables, hD, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]) p
    have h' : D i.succ (b₀ j) = 0 := by
      rw [hb₀.basis_eq_pow, h₀, Derivation.leibniz_pow, hD, if_neg i.succ_ne_zero, smul_zero,
        smul_zero]
    rw [operatorMap_smul]
    show pderiv i p • b₀ j = D i.succ (p • b₀ j)
    rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, h, h', smul_zero, zero_add,
      smul_eq_mul, mul_comm])

end Operators

end DerivedGeometry.IsMonomialBasis

end
