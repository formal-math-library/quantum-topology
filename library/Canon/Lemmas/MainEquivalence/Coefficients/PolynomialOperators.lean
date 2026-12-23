import Canon.Lemmas.MainEquivalence.Coefficients.CoefficientOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeAction

/-!
# Derivatives along affine spaces

Let `B` be a ring of polynomials over a `k`-algebra `S`. A derivation over `S` is known by its
values on the variables. If these have coefficients in `k`, it commutes with the operators of `S`,
which act on coefficients.

## Main results

* `DerivedGeometry.IsMonomialBasis.derivation_ext`: derivations over `S`.
* `DerivedGeometry.IsMonomialBasis.operatorMap_commute_of_mem`: operators on coefficients commute
  with derivatives.
-/

universe u

noncomputable section

open SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry.IsMonomialBasis

section Derivation

variable {σ S B N : Type*} [CommRing S] [CommRing B] [Algebra S B] {b : Module.Basis (σ →₀ ℕ) S B}
  (hb : IsMonomialBasis b) [AddCommGroup N] [Module S N] [Module B N]
include hb

/-- A set of elements that contains the variables and is closed under multiplication contains all
monomials. -/
theorem monomial_induction {p : B → Prop} (h₁ : p 1) (hX : ∀ i, p (b (.single i 1)))
    (hmul : ∀ x y, p x → p y → p (x * y)) (m : σ →₀ ℕ) : p (b m) := by
  induction m using Finsupp.induction_linear with
  | zero => rwa [hb.zero_eq_one]
  | add m n hm hn => rw [hb.add_eq_mul]; exact hmul _ _ hm hn
  | single i e =>
    induction e with
    | zero => rwa [Finsupp.single_zero, hb.zero_eq_one]
    | succ e ih => rw [Finsupp.single_add, hb.add_eq_mul]; exact hmul _ _ ih (hX i)

/-- Derivations over the constants agree if they agree on the variables. -/
theorem derivation_ext {D D' : Derivation S B N}
    (h : ∀ i, D (b (.single i 1)) = D' (b (.single i 1))) : D = D' :=
  Derivation.ext fun x => induction_on_basis b (fun x => D x = D' x) x (by simp)
    (fun s m => by
      rw [D.map_smul, D'.map_smul]
      exact congrArg (s • ·) (hb.monomial_induction (p := fun x => D x = D' x) (by simp) h
        (fun x y hx hy => by rw [D.leibniz, D'.leibniz, hx, hy]) m))
    fun x y hx hy => by rw [map_add, map_add, hx, hy]

end Derivation

section Equivalence

variable {σ S B : Type*} [CommRing S] [CommRing B] [Algebra S B] {b : Module.Basis (σ →₀ ℕ) S B}
  (hb : IsMonomialBasis b)

include hb

theorem basis_single (i : σ) (e : ℕ) : b (.single i e) = b (.single i 1) ^ e := by
  induction e with
  | zero => rw [Finsupp.single_zero, hb.zero_eq_one, pow_zero]
  | succ e ih => rw [Finsupp.single_add, hb.add_eq_mul, ih, pow_succ]

theorem aeval_monomial (m : σ →₀ ℕ) :
    MvPolynomial.aeval (fun i => b (.single i 1)) (MvPolynomial.monomial m (1 : S)) = b m := by
  induction m using Finsupp.induction_linear with
  | zero => simp [hb.zero_eq_one]
  | add m m' h h' =>
    rw [← one_mul (1 : S), ← MvPolynomial.monomial_mul, map_mul, h, h', hb.add_eq_mul]
  | single i e =>
    rw [hb.basis_single, ← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.aeval_X]

/-- A ring with a basis of monomials in finitely many variables is smooth. -/
theorem smooth [Finite σ] : Algebra.Smooth S B := by
  have h : (MvPolynomial.aeval fun i => b (.single i 1)).toLinearMap =
      ((MvPolynomial.basisMonomials σ S).equiv b (Equiv.refl _)).toLinearMap :=
    (MvPolynomial.basisMonomials σ S).ext fun m => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
      exact hb.aeval_monomial m
  have : Algebra.Smooth S (MvPolynomial σ S) := ⟨inferInstance, inferInstance⟩
  refine .of_equiv (AlgEquiv.ofBijective (MvPolynomial.aeval fun i => b (.single i 1)) ?_)
  show Function.Bijective (MvPolynomial.aeval fun i => b (.single i 1)).toLinearMap
  rw [h]
  exact LinearEquiv.bijective _

end Equivalence

section Operators

variable {σ : Type*} {k S B : Type u} [CommRing k] [CommRing S] [CommRing B] [Algebra k S]
  [Algebra k B] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis (σ →₀ ℕ) S B}
  (hb : IsMonomialBasis b)

omit [Algebra k S] [IsScalarTower k S B] in
include hb in
/-- The polynomials with coefficients in `k` are closed under multiplication. -/
theorem mul_mem_span {x y : B} (hx : x ∈ Submodule.span k (Set.range b))
    (hy : y ∈ Submodule.span k (Set.range b)) : x * y ∈ Submodule.span k (Set.range b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono (Set.mul_subset_iff.2 ?_) h
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨m + n, hb.add_eq_mul m n⟩

/-- The values of operators on coefficients at multiples of polynomials over `k`. -/
theorem operatorMap_smul_of_mem (P : differentialOperators k S) (s : S) {x : B}
    (hx : x ∈ Submodule.span k (Set.range b)) :
    (hb.operatorMap k P : Module.End k B) (s • x) = (P : Module.End k S) s • x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact hb.operatorMap_smul P s m
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [smul_comm, map_smul, hx, smul_comm]

/-- **Operators on coefficients commute with derivatives** whose values on the variables have
coefficients in `k`. -/
theorem operatorMap_commute_of_mem {D : Derivation S B B}
    (hD : ∀ i, D (b (.single i 1)) ∈ Submodule.span k (Set.range b))
    (P : differentialOperators k S) :
    Commute (hb.operatorMap k P) (relativeOperator k S B D) :=
  Subtype.ext (hom_ext_basis b fun s m => by
    show (hb.operatorMap k P).1 (D (s • b m)) = D ((hb.operatorMap k P).1 (s • b m))
    have h₁ : (1 : B) ∈ Submodule.span k (Set.range b) :=
      Submodule.subset_span ⟨0, hb.zero_eq_one⟩
    have h := hb.monomial_induction (p := fun x => x ∈ Submodule.span k (Set.range b) ∧
      D x ∈ Submodule.span k (Set.range b)) ⟨h₁, by simp⟩
      (fun i => ⟨Submodule.subset_span ⟨_, rfl⟩, hD i⟩) (fun x y hx hy =>
        ⟨hb.mul_mem_span hx.1 hy.1, by
          rw [D.leibniz]
          exact add_mem (hb.mul_mem_span hx.1 hy.2) (hb.mul_mem_span hy.1 hx.2)⟩) m
    rw [operatorMap_smul, D.map_smul, D.map_smul, hb.operatorMap_smul_of_mem P s h.2])

end Operators

section Derivatives

variable {σ : Type*} [DecidableEq σ] {k S B : Type u} [CommRing k] [CommRing S] [CommRing B]
  [Algebra k S] [Algebra k B] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis (σ →₀ ℕ) S B}
  (hb : IsMonomialBasis b) {D : σ → Derivation S B B}
  (hD : ∀ i j, D i (b (.single j 1)) = if i = j then 1 else 0)
include hD

/-- The operators of the constants commute with the derivatives along the variables. -/
theorem operatorMap_commute_derivative (i : σ) (P : differentialOperators k S) :
    Commute (hb.operatorMap k P) (relativeOperator k S B (D i)) :=
  hb.operatorMap_commute_of_mem (fun j => by
    rw [hD, ← hb.zero_eq_one]
    split_ifs
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact zero_mem _) P

include hb in
/-- The derivatives along the variables commute. -/
theorem derivative_commute (i j : σ) :
    Commute (relativeOperator k S B (D i)) (relativeOperator k S B (D j)) := by
  have h : ⁅D i, D j⁆ = 0 := hb.derivation_ext fun l => by
    rw [Derivation.commutator_apply, hD, hD]
    split_ifs <;> simp
  exact Subtype.ext (LinearMap.ext fun x => sub_eq_zero.1
    ((Derivation.commutator_apply x).symm.trans (Derivation.congr_fun h x)))

end Derivatives

end DerivedGeometry.IsMonomialBasis

end
