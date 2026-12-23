/-
The Jones, Alexander and Q polynomials as specialisations of the HOMFLY and Kauffman polynomials:
statement.
-/
import Canon.Diagram.Presents
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Jones
import Canon.LinkPoly.Kauffman
import Canon.LinkPoly.SymmetrizedAlexander
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Specialisations of the HOMFLY and Kauffman polynomials

The HOMFLY polynomial `P(l, m)` and the Kauffman polynomial `F(a, z)` of an oriented link are
Laurent polynomials in two variables.  The Jones polynomial is the value of either of them at
suitable powers of `t`, the Alexander polynomial in Conway's normalisation is the value of `P` at
`l = 1`, and the Q polynomial is the value of `F` at `a = 1`.

All five polynomials are read off an oriented diagram of the link.  The HOMFLY polynomial, the
Kauffman polynomial and the Q polynomial enter through the relations that characterise them: the
statement says that functions on diagrams with these relations exist, and that the four
identities hold for every such function.  The Jones polynomial is the state sum
`LinkPoly.jones`, and the Alexander polynomial in Conway's normalisation is
`LinkPoly.symmetrizedAlexander`, the Conway polynomial of the diagram in the variable
`z = t ^ (1 / 2) - t ^ (-1 / 2)`.

The substitutions `m = t ^ (1 / 2) - t ^ (-1 / 2)` and `z = t ^ (1 / 4) + t ^ (-1 / 4)` put a
Laurent polynomial in `t ^ (1 / 4)` that is not a monomial in the place of a variable with
negative exponents, so the values are taken in a commutative ring `K` in which these elements are
invertible; the field of fractions of the Laurent polynomials in `t ^ (1 / 4)` is such a ring,
and contains these Laurent polynomials.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/-- **The Jones, Alexander and Q polynomials are specialisations of the HOMFLY and Kauffman
polynomials.**  The HOMFLY polynomial, the Kauffman polynomial and the Q polynomial exist, as
functions `P`, `F` and `Q` on link diagrams with the relations below, and for any functions with
these relations the four identities hold on every oriented diagram `(D, o)` of every oriented
link `L` in the 3-sphere with at least one component.

* `P`, with values in the Laurent polynomials in `l` and `m` over the integers, is the HOMFLY
  polynomial: an invariant of oriented diagrams with `P = 1` on the round circle and
  `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)`.
* `F`, with values in the Laurent polynomials in `a` and `z`, is the Kauffman polynomial:
  `F = a ^ (-w) Λ` on a diagram of writhe `w`, where `Λ` is the invariant of regular isotopy of
  unoriented diagrams with `Λ = 1` on the round circle, which is multiplied by `a` by a positive
  curl and satisfies `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))`.
* `Q`, with values in the Laurent polynomials in `z`, is the Q polynomial: an invariant of
  unoriented diagrams with `Q = 1` on the round circle and
  `Q(D₊) + Q(D₋) = z (Q(D₀) + Q(D∞))`.
* `V` is the Jones polynomial of `(D, o)`, a Laurent polynomial in `t ^ (1 / 2)`.
* `Δ` is the Alexander polynomial of `(D, o)` in Conway's normalisation, the symmetrised
  Alexander polynomial: the Laurent polynomial in `t ^ (1 / 2)` that the Conway polynomial of
  the diagram becomes at `z = t ^ (1 / 2) - t ^ (-1 / 2)`.

Let `s` be an invertible element of a commutative ring `K`, standing for `t ^ (1 / 4)`, such that
`s ^ 2 - s ^ (-2)` and `s + s⁻¹` are invertible.  Then in `K`

1. `V(t) = P(t, t ^ (1 / 2) - t ^ (-1 / 2))`,
2. `V(t) = F(-t ^ (-3 / 4), t ^ (1 / 4) + t ^ (-1 / 4))`,
3. `Δ(t) = P(1, t ^ (1 / 2) - t ^ (-1 / 2))`,

where `t = s ^ 4` and `t ^ (1 / 2) = s ^ 2`; and, as Laurent polynomials in `z`,

4. `Q(z) = F(1, z)`.

In the Laurent polynomials in two variables the first variable, `l` or `a`, is `C (T 1)` and the
second, `m` or `z`, is `T 1`; in `V` and `Δ` the variable `T` is `t ^ (1 / 2)`, evaluated at
`s ^ 2`; `x` is the variable of `Q`, and the first parameter of `IsHomflyPT` is `l⁻¹`.

Catalogue: qt-thm-specializations-of-the-homfly-and-kauffman-polynomials-to-th

First proved or stated (we believe): Freyd, Yetter, Hoste, Lickorish, Millett, Ocneanu (1985), A new polynomial invariant of knots and links [HOMFLY specialisations]; Lickorish (1986), A relationship between link polynomials [Kauffman to Jones]; Kauffman (1990), An invariant of regular isotopy [polynomial generalising Q].
See more: ohtsuki-problems-invariants p.18
See more: ohtsuki-problems-invariants p.19

Convention: `P` and `F` have negative powers of `m` and `z`, so the identities are stated in every commutative ring `K` in which `s` (for `t ^ (1 / 4)`), `s ^ 2 - s ^ (-2)` and `s + s⁻¹` are units, e.g. the fraction field of `ℤ[s, s⁻¹]`; `l`, `a` are `C (T 1)`, `m`, `z`, `x` are `T 1`; `IsHomflyPT` takes `l⁻¹`. -/
theorem jones_alexander_q_eq_specializations.{u}
    (l : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) (hl : (l : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1))
    (x : (ℤ[T;T⁻¹])ˣ) (hx : (x : ℤ[T;T⁻¹]) = T 1) :
    (∃ P : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsHomflyPT l⁻¹ (T 1) P) ∧
      (∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsKauffmanF l (T 1) F) ∧
      (∃ Q : Diagram.PD → ℤ[T;T⁻¹], IsQPolynomial (T 1) Q) ∧
      ∀ (P F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]) (Q : Diagram.PD → ℤ[T;T⁻¹]),
        IsHomflyPT l⁻¹ (T 1) P → IsKauffmanF l (T 1) F → IsQPolynomial (T 1) Q →
        ∀ {n : ℕ}, 1 ≤ n →
        ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
        ∀ {K : Type u} [CommRing K] (s m z : Kˣ),
          (m : K) = (s : K) ^ 2 - ((s⁻¹ : Kˣ) : K) ^ 2 →
          (z : K) = (s : K) + ((s⁻¹ : Kˣ) : K) →
          eval₂ (Int.castRingHom K) (s ^ 2) (jones D o) =
              eval₂ (eval₂ (Int.castRingHom K) (s ^ 4)) m (P ⟨D, o⟩) ∧
            eval₂ (Int.castRingHom K) (s ^ 2) (jones D o) =
              eval₂ (eval₂ (Int.castRingHom K) (-s⁻¹ ^ 3)) z (F ⟨D, o⟩) ∧
            eval₂ (Int.castRingHom K) (s ^ 2) (symmetrizedAlexander D o) =
              eval₂ (eval₂ (Int.castRingHom K) 1) m (P ⟨D, o⟩) ∧
            Q D = eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) 1) x (F ⟨D, o⟩) := sorry

end LinkPoly
