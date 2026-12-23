/-
The DAHA superpolynomial of every torus knot in every colour.
-/
import Canon.Lemmas.DAHA.TypeA.SuperpolynomialHomflypt
import Canon.Lemmas.Supplements.DAHA.SuperpolynomialValues

/-!
# The superpolynomials of torus knots

Every torus knot has in every colour exactly one DAHA superpolynomial, and at `t = q` this is its
coloured HOMFLYPT invariant.

## Main results

* `Supplements.exists_isSuperpolynomial_iff_eq`
-/

noncomputable section

open DAHA.TypeA LaurentPolynomial FurtherTheorems.MortonSamuelson MvPolynomial

namespace Supplements

/-- **The superpolynomial of a torus knot and a colour** exists and is unique: `J n` is their one
tilde-normalised DAHA-Jones polynomial of type `A_n`, `HD` gives these polynomials at
`a = -t^(n+1)`, and no other polynomial in `a` does so from some rank on.  At `t = q` and `-a` it is
the quotient of the coloured HOMFLYPT invariants of the torus knot and of the unknot, up to a
monomial, with `q = s²` and `a = v⁻²`. -/
theorem exists_isSuperpolynomial_iff_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : m.Coprime k)
    (b : YoungDiagram) :
    ∃ (J : ℕ → MvPolynomial (Fin 2) ℤ) (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))),
      (∀ n, b.colLen 0 ≤ n + 1 → ∀ p, IsTildeJonesPolynomial n m k b p ↔ p = J n) ∧
      (∀ n₀, b.colLen 0 ≤ n₀ + 1 → ∀ HD', IsSuperpolynomial n₀ J HD' ↔ HD' = HD) ∧
      ∀ {R : Type} [Field R] [Algebra (MvPolynomial (Fin 2) ℚ) R]
        [IsFractionRing (MvPolynomial (Fin 2) ℚ) R] (s v : Rˣ),
        (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0) →
        (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1) →
        ∃ H H₀ : R, (∀ P, IsHomflyptInvariant v s [((m : ℤ), (k : ℤ))] b P ↔ P = H) ∧
          (∀ P, IsHomflyptInvariant v s [] b P ↔ P = H₀) ∧ H₀ ≠ 0 ∧ ∃ i j : ℤ,
            HD.eval₂ (laurentValue s s) (-((v : R) ^ 2)⁻¹) * H₀ =
              ((s ^ i * v ^ j : Rˣ) : R) * H := by
  have hX (i : Fin 2) : algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (X i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
  obtain ⟨HD, J, hJ, h⟩ := exists_superpolynomial_homflypt (r₀ := Units.mk0 _ (hX 0))
    (v₀ := Units.mk0 _ (hX 1)) rfl rfl hm hk hmk b
  have hT (n : ℕ) (hn : b.colLen 0 ≤ n + 1) : IsTildeJonesPolynomial n m k b (J n) :=
    have ⟨F, hF, hT⟩ := (hJ n hn).2
    ⟨_, _, F, rfl, rfl, hF, hT⟩
  exact ⟨J, HD, fun n hn p => ⟨fun hp => isTildeJonesPolynomial_unique hp (.inl (hT n hn)),
      fun hp => hp ▸ hT n hn⟩, fun n₀ hn₀ HD' =>
      isSuperpolynomial_iff_eq (fun n hn => hT n (by omega)) (fun n hn => (hJ n (by omega)).1) HD',
    h⟩

end Supplements

end
