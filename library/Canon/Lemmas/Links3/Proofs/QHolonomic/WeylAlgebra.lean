import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomic
import Canon.Published3.QHolonomic.MonomialBasis

/-!
# The `q`-Weyl algebra as a skew monoid algebra

The official `q`-Weyl algebra is given by generators and relations, the proofs' by its terms
`p(Q) E^k`.  The map that sends generators to generators is an isomorphism, and it takes the basis
of the monomials to the basis of the monomials.

## Main results

* `Published3.Links.QWeyl.algEquiv`: the isomorphism.
* `Published3.Links.QWeyl.map_monomialBasis`: the bases agree.
-/

noncomputable section

namespace Published3.Links.QWeyl

open Canon.QWeylAlgebra (monomial_mul_monomial)
open Published3.QWeyl (powQ powE powQ_zero powE_zero powQ_add powE_add powQ_single powE_single
  monomialBasis)

variable {R : Type*} [CommRing R] (q : Rˣ) {r : ℕ}

private theorem equivFunOnFinite_symm_zero :
    Finsupp.equivFunOnFinite.symm (0 : Fin r → ℕ) = 0 := by
  ext
  rfl

private theorem canon_Q (i : Fin r) :
    Canon.QWeylAlgebra.Q q i = (Canon.QWeylAlgebra.monomial q (Pi.single i 1) 0 :
      Canon.QWeylAlgebra R q r) := by
  simp [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.monomial, MvPolynomial.X]

private theorem canon_E (i : Fin r) :
    Canon.QWeylAlgebra.E q i = (Canon.QWeylAlgebra.monomial q 0 (Pi.single i 1) :
      Canon.QWeylAlgebra R q r) := by
  simp [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.monomial, equivFunOnFinite_symm_zero]

/-- The map of `q`-Weyl algebras that sends generators to generators. -/
private def algHom : QHolonomic.QWeylAlgebra R (q : R) (Fin r) →ₐ[R] Canon.QWeylAlgebra R q r :=
  QHolonomic.QWeylAlgebra.lift (Sum.elim (Canon.QWeylAlgebra.Q q) (Canon.QWeylAlgebra.E q)) <| by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · simpa using Canon.QWeylAlgebra.E_mul_Q q i
    · simpa using (Canon.QWeylAlgebra.E_mul_Q_of_ne q hij.symm).symm
    · simp [canon_Q, monomial_mul_monomial, add_comm]
    · simp [canon_E, monomial_mul_monomial, add_comm]

private theorem algHom_Q (i : Fin r) :
    algHom (R := R) q (QHolonomic.QWeylAlgebra.Q (q : R) i) =
      Canon.QWeylAlgebra.monomial q (Pi.single i 1) 0 :=
  (QHolonomic.QWeylAlgebra.lift_Q _ _ i).trans (canon_Q q i)

private theorem algHom_E (i : Fin r) :
    algHom (R := R) q (QHolonomic.QWeylAlgebra.E (q : R) i) =
      Canon.QWeylAlgebra.monomial q 0 (Pi.single i 1) :=
  (QHolonomic.QWeylAlgebra.lift_E _ _ i).trans (canon_E q i)

private theorem exponent_induction {P : (Fin r → ℕ) → Prop} (h0 : P 0)
    (h1 : ∀ a i, P a → P (a + Pi.single i 1)) (a : Fin r → ℕ) : P a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases ha : a = 0
    · exact ha ▸ h0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      have h2 : a - Pi.single i 1 + Pi.single i 1 = a := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simpa using Nat.succ_pred hi
        · simp [hj]
      rw [← h2]
      refine h1 _ i (ih _ (lt_of_le_of_ne tsub_le_self fun h => ?_))
      have h3 := congrFun h i
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at h3 hi
      omega

private theorem algHom_monomial (a b : Fin r → ℕ) :
    algHom (R := R) q (Published3.QWeyl.monomial (q : R) a b) =
      Canon.QWeylAlgebra.monomial q a b := by
  have h1 : Canon.QWeylAlgebra.monomial q 0 0 = (1 : Canon.QWeylAlgebra R q r) := by
    simp [Canon.QWeylAlgebra.monomial, Canon.QWeylAlgebra.term, equivFunOnFinite_symm_zero]
    rfl
  have hQ : algHom (R := R) q (powQ (q : R) a) = Canon.QWeylAlgebra.monomial q a 0 := by
    induction a using exponent_induction with
    | h0 => rw [powQ_zero, map_one, h1]
    | h1 a i ih =>
      rw [powQ_add, map_mul, ih, powQ_single, pow_one, algHom_Q, monomial_mul_monomial]
      simp
  have hE : algHom (R := R) q (powE (q : R) b) = Canon.QWeylAlgebra.monomial q 0 b := by
    induction b using exponent_induction with
    | h0 => rw [powE_zero, map_one, h1]
    | h1 a i ih =>
      rw [powE_add, map_mul, ih, powE_single, pow_one, algHom_E, monomial_mul_monomial]
      simp
  rw [Published3.QWeyl.monomial, map_mul, hQ, hE, monomial_mul_monomial]
  simp

private theorem toLinearMap_algHom :
    (algHom (R := R) (r := r) q).toLinearMap = ((monomialBasis (q : R) (Fin r)).equiv
      (Canon.QWeylAlgebra.monomialBasis q) (.refl _)).toLinearMap :=
  (monomialBasis (q : R) (Fin r)).ext fun ⟨a, b⟩ => by
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, monomialBasis, Module.Basis.mk_apply]
    exact (algHom_monomial q a b).trans (Canon.QWeylAlgebra.monomialBasis_apply q a b).symm

/-- **The `q`-Weyl algebras agree**: generators correspond to generators. -/
def algEquiv : QHolonomic.QWeylAlgebra R (q : R) (Fin r) ≃ₐ[R] Canon.QWeylAlgebra R q r :=
  .ofBijective (algHom q) <| by
    have h := (LinearEquiv.bijective ((monomialBasis (q : R) (Fin r)).equiv
      (Canon.QWeylAlgebra.monomialBasis q) (.refl _)))
    rwa [← LinearEquiv.coe_toLinearMap, ← toLinearMap_algHom] at h

theorem algEquiv_Q (i : Fin r) :
    algEquiv (R := R) q (QHolonomic.QWeylAlgebra.Q (q : R) i) = Canon.QWeylAlgebra.Q q i :=
  QHolonomic.QWeylAlgebra.lift_Q _ _ i

theorem algEquiv_E (i : Fin r) :
    algEquiv (R := R) q (QHolonomic.QWeylAlgebra.E (q : R) i) = Canon.QWeylAlgebra.E q i :=
  QHolonomic.QWeylAlgebra.lift_E _ _ i

/-- The monomials agree. -/
theorem algEquiv_monomial (a b : Fin r → ℕ) :
    algEquiv (R := R) q (Published3.QWeyl.monomial (q : R) a b) =
      Canon.QWeylAlgebra.monomial q a b :=
  algHom_monomial q a b

/-- **The monomial bases agree.** -/
theorem map_monomialBasis : (monomialBasis (q : R) (Fin r)).map (algEquiv q).toLinearEquiv =
    Canon.QWeylAlgebra.monomialBasis q :=
  Module.Basis.eq_of_apply_eq fun ⟨a, b⟩ => by
    rw [Module.Basis.map_apply, monomialBasis, Module.Basis.mk_apply]
    exact (algEquiv_monomial q a b).trans (Canon.QWeylAlgebra.monomialBasis_apply q a b).symm

end Published3.Links.QWeyl
