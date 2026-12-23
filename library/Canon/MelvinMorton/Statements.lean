import Canon.Braid.Closure
import Canon.Burau.Alexander
import Canon.ColoredJones.Braid
import Canon.Knot.Sphere
import Canon.MelvinMorton.AlexanderConway
import Canon.MelvinMorton.HighestOrderPart
import Canon.MelvinMorton.IntegralExpansion
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The Melvin–Morton–Rozansky expansion: statements

The theorems are about an arbitrary knot `K`: a knot in `ℝ³` for the Melvin–Morton conjecture
and for Rozansky's rationality theorem, and a knot in the 3-sphere, the unit sphere of `ℝ⁴`,
for the Melvin–Morton–Rozansky conjecture and for its analytic form, as in their sources.  The
polynomials of a knot are computed from a braid: a knot of `ℝ³` is a closure of the braid of
some word `w` on some number `m` of strands, and a knot of the 3-sphere is isotopic to the image
`Knot.Link.toSphere` of such a closure in the 3-sphere `ℝ³ ∪ {∞}`.  Every statement asserts
that there is such a word, and what the statements say holds for every such `m` and `w`, with
the same numbers, polynomials or radius for all of them.  The coloured Jones polynomials
`ColoredJones.normalized N m w` and `ColoredJones.unnormalized N m w` are Laurent polynomials
in `T = q^{1/4}`, so that the substitution `q = e^h` is `T = e^{h/4}`: the substitution
`LaurentPolynomial.expSubstB` of `e^h` for the variable, followed by the rescaling
`PowerSeries.rescale (1 / 4)` of `h`; the Alexander polynomial is `Burau.alexander`, a
Laurent polynomial in `t`, and `t = e^x` is `LaurentPolynomial.expSubstB`.  The variable
`q` of the book of Chmutov, Duzhin and Mostovoy is the inverse of `T⁴`, so that for the
Melvin–Morton conjecture, which is taken from the book, `q = e^h` is `T = e^{-h/4}`: the
substitution followed by `PowerSeries.rescale (-1 / 4)`.

* `MelvinMorton.exists_coeff_normalized_eq_sum`: the coefficient of `hⁿ` in the normalised
  coloured Jones polynomial `J_N(K; e^h)` is a polynomial of degree at most `n` in `N`, and the
  series of the coefficients of `Nⁿ hⁿ` is the inverse of `Δ_K(e^h)`.
* `MelvinMorton.exists_coeff_unnormalized_div_eq_sum`: the coefficient of `hⁿ` in the coloured
  Jones polynomial with value `[k]` on the unknot, divided by `k`, is a polynomial of degree at
  most `n` in `k`, and the highest order part `MelvinMorton.highestOrderPart` of the coloured
  Jones polynomial is the inverse of the Alexander–Conway power series of the knot.
* `MelvinMorton.exists_tendstoUniformlyOn_normalized`: the values `J_N(K; e^{θ/N})` tend to
  `1 / Δ_K(e^θ)` as `N → ∞`, uniformly for `θ` in a disc around `0`.
* `MelvinMorton.existsUnique_isIntegralExpansion_coeff_mul_pow`: the coefficient of `(q - 1)ⁿ`
  in the integral Melvin–Morton expansion of `K` is a polynomial in `α² = t + t⁻¹ - 2` divided
  by the power `2 * n + 1` of the Alexander polynomial.
-/

open scoped Manifold

namespace MelvinMorton

/-- **The Melvin–Morton–Rozansky conjecture** (a theorem of Bar-Natan and Garoufalidis).  Let
`K` be a knot in the 3-sphere.  A braid word `w` on `m` strands presents `K` when some knot
`K₀` of `ℝ³` is a closure of the braid of `w` and the image of `K₀` in the 3-sphere
`ℝ³ ∪ {∞}` is isotopic to `K`.  For such a word let `J_N(K; q)` be the coloured Jones polynomial
of `w` for the `N`-dimensional representation, with zero framing and value `1` on the unknot,
and let `Δ_K(t)` be the Alexander polynomial of the braid, normalised by `Δ_K(t⁻¹) = Δ_K(t)` and
`Δ_K(1) = 1`.  Some braid word presents the knot.  There are rational numbers `b n j`, the same
for all words that present `K`, such that for every `N ≥ 1` the series `J_N(K; e^h)` is
`∑ₙ ∑_{j ≤ n} b n j N^j hⁿ`, and the series `∑ₙ b n n xⁿ` of the top coefficients is the inverse
of `Δ_K(e^x)`.  In particular the coloured Jones polynomials of a knot determine its Alexander
polynomial: a second knot of the 3-sphere with the same coloured Jones polynomials has the same
Alexander polynomial.  Here `J_N` is a Laurent polynomial in `T = q^{1/4}`, so that
`J_N(K; e^h)` is its value at `T = e^{h/4}`: the substitution `T = e^h` followed by the
rescaling of `h` to `h / 4`.

Catalogue: qt-thm-melvin-morton-rozansky-conjecture
Convention: `S³` is the unit sphere of `ℝ⁴`, with `ℝ³` inside it by the inverse stereographic projection; the polynomials are those of any braid word that presents the knot, with the same `b n j` for all such words; `J_N` is a Laurent polynomial in `T = q^{1/4}`, so `q = e^h` is `T = e^{h/4}`.
First proved or stated (we believe): Bar-Natan, Garoufalidis (1996), On the Melvin–Morton–Rozansky conjecture. -/
theorem exists_coeff_normalized_eq_sum
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧ K₀.toSphere.IsotopicB K) ∧
    (∃ b : ℕ → ℕ → ℚ, ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ → K₀.toSphere.IsotopicB K →
      (∀ N : ℕ, 1 ≤ N →
        PowerSeries.rescale (1 / 4 : ℚ)
            (LaurentPolynomial.expSubstB (ColoredJones.normalized N m w)) =
          PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j) ∧
      PowerSeries.mk (fun n => b n n) *
          LaurentPolynomial.expSubstB
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) = 1) ∧
    ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ → K₀.toSphere.IsotopicB K →
      ∀ (K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m' : ℕ)
        (w' : List (Fin (m' - 1) × Bool))
        (K₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) K₀' →
        K₀'.toSphere.IsotopicB K' →
        (∀ N : ℕ, 1 ≤ N → ColoredJones.normalized N m' w' = ColoredJones.normalized N m w) →
        Burau.alexander (Braid.BraidGroup.mk m' (FreeGroup.mk w')) =
          Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) :=
  sorry

/-- **The Melvin–Morton conjecture**.  Let `K` be a knot in `ℝ³`.  For a word `w` on `m`
strands of whose braid `K` is a closure, let `J^k(K)` be the unframed coloured Jones polynomial
of `w` for the `k`-dimensional representation, with value `[k]` on the unknot, expanded as a
series in `h` with `q = e^h`.  The knot is a closure of the braid of some word on at least
one strand: the braid on no strand closes to the empty link, never to a knot.  First, there are
rational numbers `b n j`, the same for all such words, such that for every `k ≥ 1` and every
`n` the coefficient of `hⁿ` in `J^k(K)`, divided by `k`, is `∑_{j ≤ n} b n j k^j`.
Second, the highest order part `MM(K)` of the coloured Jones polynomials is the series
`∑ₙ b n n hⁿ` of the top coefficients, and it is inverse to the Alexander–Conway power series
`A(K) = h / (e^{h/2} - e^{-h/2}) · C(K)(e^{h/2} - e^{-h/2})`, where `C(K)` is the Conway
polynomial of `K`: `MM(K) · A(K) = 1`.  Here `J^k` is a Laurent polynomial in `T`, with `T⁴`
the inverse of the book's `q`, so that its series at `q = e^h` is its value at `T = e^{-h/4}`:
the substitution `T = e^h` followed by the rescaling of `h` to `-h / 4`.

Catalogue: qt-thm-melvin-morton-conjecture
Convention: the knot lies in `ℝ³`; its polynomials are those of any braid word on `m ≥ 1` strands of which it is a closure (on no strand the closure is empty), the `b n j` the same for all such words; `J^k` is a Laurent polynomial in `T`, `T⁴` the inverse of the book's `q`, so `q = e^h` is `T = e^{-h/4}`.
First proved or stated (we believe): Bar-Natan, Garoufalidis (1996), On the Melvin–Morton–Rozansky conjecture. -/
theorem exists_coeff_unnormalized_div_eq_sum
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      m ≠ 0 ∧ Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) ∧
    ∃ b : ℕ → ℕ → ℚ, ∀ (m : ℕ) [NeZero m] (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K →
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
        PowerSeries.coeff n
            (PowerSeries.rescale (-1 / 4 : ℚ)
              (LaurentPolynomial.expSubstB (ColoredJones.unnormalized k m w))) / k =
          ∑ j ∈ Finset.range (n + 1), b n j * (k : ℚ) ^ j) ∧
      highestOrderPart m w = PowerSeries.mk (fun n => b n n) ∧
      highestOrderPart m w *
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 :=
  sorry

/-- **The analytic Melvin–Morton–Rozansky theorem** (Garoufalidis and Lê).  Let `K` be a knot
in the 3-sphere.  A braid word `w` on `m` strands presents `K` when some knot `K₀` of `ℝ³` is a
closure of the braid of `w` and the image of `K₀` in the 3-sphere `ℝ³ ∪ {∞}` is isotopic to
`K`.  For such a word let `J_N(K; q)` be the coloured Jones polynomial of `w` for the
`N`-dimensional representation, with value `1` on the unknot, and let `Δ_K(t)` be the Alexander
polynomial of the braid.  Some braid word presents the knot.  There is `ε > 0`, the same for
all words that present `K`, such that for every complex number `θ` with `|θ| < ε` the value
`Δ_K(e^θ)` is not zero and the numbers `J_N(K; e^{θ/N})`, `N ≥ 1`, tend to `1 / Δ_K(e^θ)` as
`N → ∞`; the convergence is uniform in `θ` on the disc `|θ| < ε`.

Catalogue: qt-thm-analytic-melvin-morton-rozansky-theorem
Convention: `S³` is the unit sphere of `ℝ⁴`, with `ℝ³` inside it by the inverse stereographic projection; the polynomials are those of any braid word that presents the knot, with one `ε` for all such words; `J_N` is a Laurent polynomial in `T = q^{1/4}`, taken at `T = e^{θ/(4N)}` for `q = e^{θ/N}`.
First proved or stated (we believe): Garoufalidis, Lê (2005), An analytic version of the Melvin–Morton–Rozansky conjecture; Garoufalidis, Lê (2011), Asymptotics of the colored Jones function of a knot. -/
theorem exists_tendstoUniformlyOn_normalized
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧ K₀.toSphere.IsotopicB K) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ → K₀.toSphere.IsotopicB K →
      (∀ θ : ℂ, ‖θ‖ < ε →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ≠ 0) ∧
      (∀ θ : ℂ, ‖θ‖ < ε →
        Filter.Tendsto
          (fun N : ℕ =>
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (θ / (4 * (N + 1 : ℕ))))
                (Complex.exp_ne_zero (θ / (4 * (N + 1 : ℕ)))))
              (ColoredJones.normalized (N + 1) m w))
          Filter.atTop
          (nhds
            (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
              (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)) ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (θ : ℂ) =>
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (θ / (4 * (N + 1 : ℕ))))
              (Complex.exp_ne_zero (θ / (4 * (N + 1 : ℕ)))))
            (ColoredJones.normalized (N + 1) m w))
        (fun θ : ℂ =>
          (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)
        Filter.atTop (Metric.ball 0 ε) :=
  sorry

/-- **Rozansky's rationality theorem**.  Let `K` be a knot in `ℝ³`; it is a closure of the
braid of some word.  The knot has an integral Melvin–Morton expansion `F`, a power series in
`q - 1` whose coefficients are power series in `α²` with integer coefficients: `F` is the
integral expansion of every word `w` of whose braid `K` is a closure.  The Alexander polynomial
`Δ_K(t)`, that of the braid of every such word, is a polynomial `d` in `α² = t + t⁻¹ - 2` with
integer coefficients; and for every `n` the coefficient of `(q - 1)ⁿ` in `F` is the quotient
`P n / d ^ (2 * n + 1)` of a polynomial `P n` in `α²` with integer coefficients by a power of
the Alexander polynomial.  There is exactly one such sequence of polynomials `P n`: it is
determined by the knot.

Catalogue: qt-thm-rozansky-s-rationality-theorem
Convention: the knot lies in `ℝ³`; its expansion and its Alexander polynomial are those of any braid word of which it is a closure, the same for all such words; the quotient `P n / d ^ (2 * n + 1)` is stated as the product of the coefficient with `d ^ (2 * n + 1)` being `P n`.
First proved or stated (we believe): Rozansky (1998), The universal R-matrix, Burau representation, and the Melvin–Morton expansion of the colored Jones polynomial. -/
theorem existsUnique_isIntegralExpansion_coeff_mul_pow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) ∧
    ∃! P : ℕ → Polynomial ℤ,
      ∃ (F : PowerSeries (PowerSeries ℤ)) (d : Polynomial ℤ),
        (∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
          Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K →
          IsIntegralExpansion m w F ∧
          Polynomial.aeval
              (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
            Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ∧
        ∀ n : ℕ, PowerSeries.coeff n F * (d : PowerSeries ℤ) ^ (2 * n + 1) =
          (P n : PowerSeries ℤ) :=
  sorry

end MelvinMorton
