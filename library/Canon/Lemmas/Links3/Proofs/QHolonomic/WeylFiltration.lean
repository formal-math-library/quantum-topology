import Canon.Lemmas.Links3.QHolonomic.WeylFiltration
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomic

/-!
# The `q`-Weyl algebra as a skew monoid algebra

`Canon.QWeylAlgebra` is the `q`-Weyl algebra in `r` variables, built as a skew monoid algebra of
polynomials, and `QHolonomic.QWeylAlgebra` is the same algebra, given by generators and relations.
The isomorphism between them matches the monomials, the operators with a polynomial coefficient
and the filtrations by total degree.

## Main definitions and results

* `Published3.Links.WeylFiltration.weylEquiv`: the isomorphism of the two algebras.
* `Published3.Links.WeylFiltration.weylEquiv_monomial`, `weylEquiv_term`, `map_weylEquiv_filtration`
* `Published3.Links.WeylFiltration.mulOperator_eq`: the polynomials in the `Q i` act in the same
  way on discrete functions.
* `Published3.Links.WeylFiltration.hilbertFunction_eq`: the dimensions that measure how far a
  discrete function is determined by its recursion relations are the same.
-/

noncomputable section

open LaurentPolynomial

namespace Published3.Links.WeylFiltration

variable {R : Type*} [CommRing R] (q : Rˣ) {r : ℕ}

/-- The homomorphism from the algebra given by generators and relations. -/
def weylHom (r : ℕ) : QHolonomic.QWeylAlgebra R (q : R) (Fin r) →ₐ[R] Canon.QWeylAlgebra R q r :=
  QHolonomic.QWeylAlgebra.lift (Sum.elim (Canon.QWeylAlgebra.Q q) (Canon.QWeylAlgebra.E q))
    (QHolonomic.QWeylAlgebra.lift_eq_of_rel _ _ (Canon.QWeylAlgebra.E_mul_Q q)
      (fun i j h => (Canon.QWeylAlgebra.E_mul_Q_of_ne q h.symm).symm)
      (fun i j => by
        simp [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.term_mul_term, Canon.mvPolynomialScale_one,
          mul_comm])
      (fun i j => by simp [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.term_mul_term, add_comm]))

/-- The generators are monomials. -/
theorem Q_eq_monomial (i : Fin r) : (Canon.QWeylAlgebra.Q q i : Canon.QWeylAlgebra R q r) =
    Canon.QWeylAlgebra.monomial q (Pi.single i 1) 0 := by
  rw [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.monomial, Finsupp.equivFunOnFinite_symm_single]
  rfl

/-- The generators are monomials. -/
theorem E_eq_monomial (i : Fin r) : (Canon.QWeylAlgebra.E q i : Canon.QWeylAlgebra R q r) =
    Canon.QWeylAlgebra.monomial q 0 (Pi.single i 1) := by
  rw [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.monomial,
    show Finsupp.equivFunOnFinite.symm (0 : Fin r → ℕ) = 0 from Finsupp.ext fun _ => rfl]
  rfl

/-- The homomorphism matches the monomials. -/
theorem weylHom_monomial (a b : Fin r → ℕ) :
    weylHom q r (QWeyl.monomial (q : R) a b) = Canon.QWeylAlgebra.monomial q a b := by
  have hpow : ∀ (x : (Fin r → ℕ) → Canon.QWeylAlgebra R q r), x 0 = 1 →
      (∀ a b, x (a + b) = x a * x b) → ∀ i k, x (Pi.single i 1) ^ k = x (Pi.single i k) := by
    intro x h0 hadd i k
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [Pi.single_add, hadd, ← ih, pow_succ]
  have hQ : weylHom q r (QWeyl.powQ (q : R) a) = Canon.QWeylAlgebra.monomial q a 0 := by
    have hadd : ∀ a b : Fin r → ℕ, (Canon.QWeylAlgebra.monomial q (a + b) 0 :
        Canon.QWeylAlgebra R q r) = Canon.QWeylAlgebra.monomial q a 0 *
          Canon.QWeylAlgebra.monomial q b 0 := fun a b => by
      simp [Canon.QWeylAlgebra.monomial_mul_monomial]
    induction a using Pi.single_induction with
    | zero => rw [QWeyl.powQ_zero, map_one, Canon.QWeylAlgebra.monomial_zero_zero]
    | add a b ha hb => rw [QWeyl.powQ_add, map_mul, ha, hb, hadd]
    | single i k =>
      rw [QWeyl.powQ_single, map_pow, weylHom, QHolonomic.QWeylAlgebra.lift_Q, Sum.elim_inl,
        Q_eq_monomial]
      exact hpow (fun a => Canon.QWeylAlgebra.monomial q a 0)
        (Canon.QWeylAlgebra.monomial_zero_zero q) hadd i k
  have hE : weylHom q r (QWeyl.powE (q : R) b) = Canon.QWeylAlgebra.monomial q 0 b := by
    have hadd : ∀ a b : Fin r → ℕ, (Canon.QWeylAlgebra.monomial q 0 (a + b) :
        Canon.QWeylAlgebra R q r) = Canon.QWeylAlgebra.monomial q 0 a *
          Canon.QWeylAlgebra.monomial q 0 b := fun a b => by
      simp [Canon.QWeylAlgebra.monomial_mul_monomial]
    induction b using Pi.single_induction with
    | zero => rw [QWeyl.powE_zero, map_one, Canon.QWeylAlgebra.monomial_zero_zero]
    | add a b ha hb => rw [QWeyl.powE_add, map_mul, ha, hb, hadd]
    | single i k =>
      rw [QWeyl.powE_single, map_pow, weylHom, QHolonomic.QWeylAlgebra.lift_E, Sum.elim_inr,
        E_eq_monomial]
      exact hpow (fun a => Canon.QWeylAlgebra.monomial q 0 a)
        (Canon.QWeylAlgebra.monomial_zero_zero q) hadd i k
  rw [QWeyl.monomial, map_mul, hQ, hE, Canon.QWeylAlgebra.monomial_mul_monomial]
  simp

/-- The isomorphism from the `q`-Weyl algebra given by generators and relations to the skew monoid
algebra of polynomials. -/
def weylEquiv (r : ℕ) : QHolonomic.QWeylAlgebra R (q : R) (Fin r) ≃ₐ[R] Canon.QWeylAlgebra R q r :=
  AlgEquiv.ofBijective (weylHom q r) (by
    let b := Module.Basis.mk (QWeyl.linearIndependent_monomial (q : R) (ι := Fin r))
      (QWeyl.span_range_monomial (q : R)).ge
    have h : ∀ x, weylHom q r x = b.equiv (Canon.QWeylAlgebra.monomialBasis q) (Equiv.refl _) x :=
      LinearMap.congr_fun (f := (weylHom q r).toLinearMap)
        (g := (b.equiv (Canon.QWeylAlgebra.monomialBasis q) (Equiv.refl _)).toLinearMap)
        (b.ext fun p => by
          rw [LinearEquiv.coe_coe, b.equiv_apply, Module.Basis.mk_apply]
          exact (weylHom_monomial q p.1 p.2).trans
            (Canon.QWeylAlgebra.monomialBasis_apply q p.1 p.2).symm)
    rw [show ⇑(weylHom q r) = _ from funext h]
    exact (b.equiv (Canon.QWeylAlgebra.monomialBasis q) (Equiv.refl _)).bijective)

/-- **Monomials.**  The isomorphism matches the monomials with the same exponents. -/
theorem weylEquiv_monomial (a b : Fin r → ℕ) :
    weylEquiv q r (QWeyl.monomial (q : R) a b) = Canon.QWeylAlgebra.monomial q a b :=
  weylHom_monomial q a b

/-- **Operators with a polynomial coefficient.**  The isomorphism matches the elements
`p(Q) * E ^ b` of the two algebras. -/
theorem weylEquiv_term (p : MvPolynomial (Fin r) R) (b : Fin r → ℕ) :
    weylEquiv q r (QWeyl.term (q : R) p b) = Canon.QWeylAlgebra.term q p b := by
  have hsum : ∀ (t : Finset (Fin r →₀ ℕ)) (f : (Fin r →₀ ℕ) → MvPolynomial (Fin r) R),
      Canon.QWeylAlgebra.term q (∑ a ∈ t, f a) b = ∑ a ∈ t, Canon.QWeylAlgebra.term q (f a) b :=
    fun t f => map_sum (SkewMonoidAlgebra.singleAddHom (Canon.QShift.of q b)) f t
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff p, hsum]
  rw [QWeyl.term, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, weylEquiv_monomial, Canon.QWeylAlgebra.monomial, Canon.QWeylAlgebra.term,
    Canon.QWeylAlgebra.term, SkewMonoidAlgebra.smul_single, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_one, Finsupp.equivFunOnFinite_symm_coe]

/-- **Filtrations by total degree.**  The isomorphism matches the operators of total degree at most
`m` of the two algebras. -/
theorem map_weylEquiv_filtration (m : ℕ) :
    (QWeyl.filtration (q : R) (Fin r) m).map (weylEquiv q r).toLinearMap =
      Canon.QWeylAlgebra.filtration q r m := by
  rw [QWeyl.filtration_eq_span_monomial, Submodule.map_span, Canon.QWeylAlgebra.filtration]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
    exact ⟨a, b, h, weylEquiv_monomial q a b⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨_, ⟨a, b, h, rfl⟩, weylEquiv_monomial q a b⟩

/-- **Actions of polynomials on discrete functions.**  The polynomials in the `Q i` multiply a
discrete function by the same values. -/
theorem mulOperator_eq (V : Type*) [AddCommGroup V] [Module R V] :
    (Canon.QWeylAlgebra.mulOperator q : MvPolynomial (Fin r) R →+* Module.End R ((Fin r → ℕ) → V)) =
      (QWeyl.mulOperator (q : R) V : MvPolynomial (Fin r) R →ₐ[R] _) :=
  rfl

/-- The isomorphism respects the actions on discrete functions. -/
theorem act_weylEquiv {V : Type*} [AddCommGroup V] [Module R V]
    (P : QHolonomic.QWeylAlgebra R (q : R) (Fin r)) (f : (Fin r → ℕ) → V) :
    Canon.QWeylAlgebra.act q (weylEquiv q r P) f =
      QHolonomic.QWeylAlgebra.toEnd V (q : R) P f := by
  suffices H : ∀ x, Canon.QWeylAlgebra.act q x f =
      QHolonomic.QWeylAlgebra.toEnd V (q : R) ((weylEquiv q r).symm x) f by
    rw [H, AlgEquiv.symm_apply_apply]
  intro x
  induction x using SkewMonoidAlgebra.induction_on' with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single g p =>
    rw [show SkewMonoidAlgebra.single g p = Canon.QWeylAlgebra.term q p g.exp from rfl,
      ← weylEquiv_term, AlgEquiv.symm_apply_apply, weylEquiv_term]
    funext n
    rw [Canon.QWeylAlgebra.act_term, QWeyl.toEnd_term_apply]

/-- **Dimensions modulo the recursion relations.**  For a discrete function with values in a module
over the Laurent polynomials, the operators of total degree at most `m` have the same dimension
modulo the recursion ideal. -/
theorem hilbertFunction_eq {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]
    (f : (Fin r → ℕ) → V) (m : ℕ) :
    Canon.holonomicDimension f m = QWeyl.hilbertFunction (T 1 : ℤ[T;T⁻¹]) f m := by
  let q := Canon.laurentVariable
  suffices H : Canon.holonomicDimension f m = QWeyl.hilbertFunction (q : ℤ[T;T⁻¹]) f m from H
  let e := (weylEquiv (R := ℤ[T;T⁻¹]) q r).toLinearEquiv
  have he : ((QHolonomic.recursionIdeal (q : ℤ[T;T⁻¹]) f).restrictScalars ℤ[T;T⁻¹]).map
      e.toLinearMap = (Canon.recursionIdeal q f).restrictScalars ℤ[T;T⁻¹] := by
    ext x
    rw [Submodule.mem_map_equiv]
    change QHolonomic.QWeylAlgebra.toEnd V (q : ℤ[T;T⁻¹]) (e.symm x) f = 0 ↔
      Canon.QWeylAlgebra.act q x f = 0
    rw [← act_weylEquiv, show weylEquiv q r (e.symm x) = x from e.apply_symm_apply x]
  rw [Canon.holonomicDimension, QWeyl.hilbertFunction,
    ← (Submodule.Quotient.equiv _ _ e he).finrank_map_eq, ← Submodule.map_comp,
    ← map_weylEquiv_filtration, ← Submodule.map_comp]
  rfl

end Published3.Links.WeylFiltration
