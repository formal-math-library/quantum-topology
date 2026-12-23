import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.CategorificationMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Sl2.Rigid
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation

/-!
# Decategorification in rank one over a principal ideal domain

The shifts of the canonical 1-morphisms give a basis of the split Grothendieck groups of the
categorified quantum group of `sl₂`, so these have no torsion over Laurent polynomials. Hence they
receive the integral idempotented quantum group, and every relation of the latter holds in them, in
particular the rule for moving an `E^(a)` past an `F^(b)`. The coefficient ring need not be a field:
the integers are allowed.

## Main results

* `Canon.CategorifiedQuantumGroup.eq_zero_of_smul_eq_zero_sl2`: there is no torsion.
* `Canon.CategorifiedQuantumGroup.exists_categorificationMap_sl2`: the map from the integral form.
* `Canon.CategorifiedQuantumGroup.of_divEF_eq_sum`: the straightening rule for the classes.
-/

noncomputable section

open CategoryTheory

namespace Canon.CategorifiedQuantumGroup

open TwoPresentation SignedIndex RootDatum

variable {k : Type*} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  {P : KLRParameters (CartanDatum.typeA 1) k} [P.IsCyclic] {n m : ℤ}

/-- The Grothendieck groups of the categorified quantum group of `sl₂` have no torsion over
Laurent polynomials. -/
theorem eq_zero_of_smul_eq_zero_sl2 {c : LaurentPolynomial ℤ} (hc : c ≠ 0)
    {x : K0 (presentation sl2RootDatum P) n m} (hx : c • x = 0) : x = 0 :=
  isRigidFamily_canonicalMorphism.eq_zero_of_laurentAction_eq_zero
    isRetractSpanning_canonicalMorphism (Completion.shiftEquivalence 1)
    (fun _ t => ⟨Completion.shiftByShiftByIso t 1 (t + 1) rfl _⟩) hc hx

variable (P) in
/-- The homomorphism from the integral idempotented quantum group of `sl₂` to the Grothendieck
groups, over a principal ideal domain. -/
theorem exists_categorificationMap_sl2 :
    ∃ γ : ∀ lam mu : ℤ, sl2RootDatum.integralForm lam mu →ₗ[integralLaurent]
          K0 (presentation sl2RootDatum P) lam mu,
      (∀ lam : IntegralIdempotentedQuantumGroup sl2RootDatum, γ lam lam (𝟙 lam) =
        K0.one (presentation sl2RootDatum P) lam) ∧
      (∀ (lam mu nu : IntegralIdempotentedQuantumGroup sl2RootDatum) (f : lam ⟶ mu)
          (g : mu ⟶ nu), γ lam nu (f ≫ g) =
        K0.mulLinear (presentation sl2RootDatum P) lam mu nu (γ mu nu g) (γ lam mu f)) ∧
      (∀ (lam mu : ℤ) (w : SignedSequence (Fin 1)) (h : lam + sl2RootDatum.seqWeight w = mu),
        γ lam mu (sl2RootDatum.integralOfSeq w h) = K0.ofPath w h) ∧
      (∀ (lam mu : ℤ) (s : List (SignedIndex (Fin 1) × ℕ))
          (h : lam + sl2RootDatum.seqWeight (expandDivided s) = mu),
        γ lam mu ⟨sl2RootDatum.dividedMonomial s h,
            sl2RootDatum.dividedMonomial_mem_integralForm s h⟩ =
          K0.of (dividedPowerSequence sl2RootDatum P s h)) ∧
      ∀ (lam mu : ℤ) (x : sl2RootDatum.integralForm lam mu)
        (M : Completion (presentation sl2RootDatum P) lam mu),
        γ lam mu x = K0.of M →
          γ lam mu ((⟨_, qVar_zpow_mem_integralLaurent 1⟩ : integralLaurent) • x) =
            K0.of (M.shiftBy 1) :=
  exists_categorificationMap (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ s a h => ofPath_replicate _ _ s a h) fun _ _ _ _ hc => eq_zero_of_smul_eq_zero_sl2 hc

/-- The class of a sequence of two divided powers is the product of their classes. -/
lemma of_dividedPowerSequence_pair {lam nu mu : ℤ} {p q : SignedIndex (Fin 1) × ℕ}
    (hp : nu + sl2RootDatum.seqWeight (List.replicate p.2 p.1) = mu)
    (hq : lam + sl2RootDatum.seqWeight (List.replicate q.2 q.1) = nu)
    (h : lam + sl2RootDatum.seqWeight (expandDivided [p, q]) = mu) :
    K0.of (dividedPowerSequence sl2RootDatum P [p, q] h) =
      K0.of (Completion.hcomp (dividedPower sl2RootDatum P p.1 p.2 hp)
        (dividedPower sl2RootDatum P q.1 q.2 hq)) := by
  refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero_sl2 (c := powersFactorial _ [p, q])
    (fun h0 => integralLaurentHom_powersFactorial_ne_zero (D := CartanDatum.typeA 1) [p, q]
      (by rw [h0, map_zero])) ?_)
  rw [smul_sub, ← ofPath_expandDivided (fun _ _ s m h => ofPath_replicate _ _ s m h),
    sub_eq_zero, ← K0.mul_of_of, ← K0.mulLinear_apply]
  have e := K0.mul_ofPath (S := presentation sl2RootDatum P) _ _ hp hq
  rw [← K0.mulLinear_apply, ofPath_replicate _ _ p.1 p.2 hp,
    ofPath_replicate _ _ q.1 q.2 hq, map_smul] at e
  simp only [powersFactorial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    expandDivided_cons, expandDivided_nil, List.append_nil]
  refine e.symm.trans ((congrArg _ (LinearMap.map_smul₂ _ _ _ _)).trans ?_)
  rw [smul_smul, mul_comm]

/-- In the Grothendieck group `E^(a) F^(b)` straightens as in the quantum group. -/
theorem of_divEF_eq_sum (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    K0.of (divEF P a b h) = ∑ t : Fin (min a b + 1),
      sl2RootDatum.straighteningCoeff n 0 0 a b t •
        K0.of (divFE P (a - t) (b - t) (by have := t.2; omega) :
          (presentation sl2RootDatum P).Completion n m) := by
  obtain ⟨γ, -, -, -, hγ, -⟩ := exists_categorificationMap_sl2 P
  have key := congrArg (γ n m) (sl2RootDatum.monomialValue_straighten n m 0 0 a b)
  rw [← Finset.sum_subset (Finset.range_mono (by omega : min a b + 1 ≤ a + 1)) (fun t ht ht' => by
      simp only [Finset.mem_range] at ht ht'
      rw [straighteningCoeff, if_pos (by omega), zero_smul]),
    ← Fin.sum_univ_eq_sum_range, map_sum] at key
  rw [sl2RootDatum.monomialValue_of_eq (by simp [lettersWeight]; omega), hγ,
    of_dividedPowerSequence_pair (nu := n - 2 * b) (by simp; omega) (by simp; omega)] at key
  refine key.trans (Finset.sum_congr rfl fun t _ => ?_)
  have := t.2
  rw [map_smul, sl2RootDatum.monomialValue_of_eq (by simp [lettersWeight]; omega), hγ,
    of_dividedPowerSequence_pair (nu := n + 2 * (a - t : ℕ)) (by simp; omega) (by simp; omega)]
  rfl

end Canon.CategorifiedQuantumGroup

end
