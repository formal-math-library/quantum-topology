/-
The DAHA superpolynomial of a torus knot from its values in the ranks.
-/
import Canon.Lemmas.FurtherTheory.DAHA.WeightJonesUnique
import Canon.Lemmas.FurtherTheory.DAHA.WeightSuperpolynomial

/-!
# Superpolynomials from the DAHA-Jones polynomials

A torus knot and a colour have at most one tilde-normalised DAHA-Jones polynomial of type `A_n`,
which may be computed in the form of `GL_N`.  A polynomial in `a` that gives these at
`a = -t^(n+1)` is their superpolynomial, and the only one.

## Main results

* `Supplements.isTildeJonesPolynomial_unique`: uniqueness, with the type in either order.
* `Supplements.isTildeJonesPolynomial_of_isJonesPolynomial`: the form of `GL_N`.
* `Supplements.isSuperpolynomial_iff_eq`: the superpolynomial of a torus knot and a colour.
-/

noncomputable section

open DAHA.TypeA LaurentPolynomial MvPolynomial

namespace Supplements

variable {n n₀ : ℕ} {r s : ℤ} {b : YoungDiagram}

/-- A torus knot and a colour have at most one tilde-normalised DAHA-Jones polynomial of type `A_n`,
and `(s, r)` has that of `(r, s)`. -/
theorem isTildeJonesPolynomial_unique {p p' : MvPolynomial (Fin 2) ℤ}
    (h : IsTildeJonesPolynomial n r s b p)
    (h' : IsTildeJonesPolynomial n r s b p' ∨ IsTildeJonesPolynomial n s r b p') : p = p' := by
  obtain ⟨u, v, F, hu, hv, hF, -, -, hp, c, d, hc⟩ := h
  obtain ⟨u', v', G, hu', hv', hG, -, -, hp', c', d', hc'⟩ : ∃ u' v' G,
      u'.1 = algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0) ∧
        v'.1 = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) ∧
          IsWeightJonesPolynomial n u' v' r s b G ∧ IsTildeNormalization u' v' (2 * (n + 1)) G p' :=
    h'.elim id fun ⟨u', v', G, hu', hv', hG, hT⟩ =>
      ⟨u', v', G, hu', hv', FurtherTheory.isWeightJonesPolynomial_swap hG, hT⟩
  obtain rfl : u = u' := Units.ext (hu.trans hu'.symm)
  obtain rfl : v = v' := Units.ext (hv.trans hv'.symm)
  have hgen := FurtherTheory.independentParameters_pow (independentParameters_variables hu hv)
    (k := 2 * (n + 1)) (by omega)
  rw [FurtherTheory.eq_of_isWeightJonesPolynomial hgen hG hF, hc] at hc'
  exact (monomial_factor_unique_of_ne_zero hu hv (by omega) hp hp' hc').2.2

/-- The tilde-normalisation of a DAHA-Jones polynomial in the form of `GL_N` is that of type
`A_n`. -/
theorem isTildeJonesPolynomial_of_isJonesPolynomial
    {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
    {F : FractionRing (MvPolynomial (Fin 2) ℚ)} {p : MvPolynomial (Fin 2) ℤ}
    (hF : IsJonesPolynomial n u v r s b F) (hp : IsTildeNormalization u v 2 F p) :
    IsTildeJonesPolynomial n r s b p :=
  let ⟨G, hG, hT⟩ := FurtherTheory.exists_isWeightJonesPolynomial hu hv hF hp
  ⟨u, v, G, hu, hv, hG, hT⟩

/-- **The superpolynomial of a torus knot and a colour**: if `HD` gives at `a = -t^(n+1)` their
tilde-normalised DAHA-Jones polynomials `J n`, from some rank on, then `HD` is the superpolynomial
of the family `J`, and there is no other. -/
theorem isSuperpolynomial_iff_eq {J : ℕ → MvPolynomial (Fin 2) ℤ}
    {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n r s b (J n))
    (hHD : ∀ n : ℕ, n₀ ≤ n → HD.eval (-T ((n : ℤ) + 1)) = qtToLaurent (J n))
    (HD' : Polynomial (LaurentPolynomial (Polynomial ℤ))) :
    IsSuperpolynomial n₀ J HD' ↔ HD' = HD :=
  ⟨fun ⟨_, _, _, h⟩ => eq_of_eval_rank_ge n₀ fun n hn => (h n hn).1.trans (hHD n hn).symm,
    fun h => ⟨r, s, b, fun n hn => ⟨h ▸ hHD n hn, hJ n hn⟩⟩⟩

end Supplements

end
