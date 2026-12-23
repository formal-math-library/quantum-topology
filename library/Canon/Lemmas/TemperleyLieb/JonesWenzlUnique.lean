/-
The Jones–Wenzl elements by the property that determines them.
-/
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# The Jones–Wenzl element by its property

* `TemperleyLiebB.eq_jonesWenzl_iff`: it is the only element with coefficient `1` at the identity
  diagram that turns every factor into a scalar.
-/

universe u

namespace TemperleyLiebB

/-- **The property that determines the Jones–Wenzl element.** Let `ε x` be the coefficient of `x` at
the identity diagram.  While the Chebyshev values `Δ 0, …, Δ (n - 1)` at the loop value are units,
the Jones–Wenzl element on `n` strands is the only `P` with `ε P = 1` and `P x = x P = ε x • P` for
all `x`. -/
theorem eq_jonesWenzl_iff {k : Type u} [CommRing k] {δ : k} {n : ℕ}
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) {P : TL k δ n} :
    P = jonesWenzl k δ n ↔ TL.eps k δ n P = 1 ∧
      ∀ x : TL k δ n, P * x = TL.eps k δ n x • P ∧ x * P = TL.eps k δ n x • P := by
  constructor
  · rintro rfl
    exact ⟨eps_jonesWenzl δ n, fun x => ⟨jonesWenzl_mul hΔ x, mul_jonesWenzl hΔ x⟩⟩
  · rintro ⟨h1, h⟩
    have := (h (jonesWenzl k δ n)).1
    rwa [mul_jonesWenzl hΔ, h1, eps_jonesWenzl, one_smul, one_smul, eq_comm] at this

end TemperleyLiebB
