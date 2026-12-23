import Canon.NumberTheory.EllipticCurve.Endomorphism
import Canon.NumberTheory.ModularForms.LFunction.Twisted
import Canon.NumberTheory.DirichletCharacter.Conductor
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

universe u

open CategoryTheory Polynomial IsDedekindDomain NumberField

namespace PowerSeries

/-- The power series `exp(Σ_{n ≥ 1} Nₙ tⁿ / n) ∈ ℚ⟦t⟧` of a sequence of point counts `N₁, N₂, …`:
the series with constant term `1` whose logarithm is `Σ Nₙ tⁿ / n` (`N 0` is ignored: `N 0/0 = 0`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Mustață, Zeta functions in algebraic geometry, §2.3.2, formula (2.2).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
noncomputable def zetaOfCounts (N : ℕ → ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst (mk fun n ↦ N n / n)

end PowerSeries

namespace ComplementaryLemmas.PowerSeries

open scoped RatFunc LaurentSeries

/-- The rational function in `ℚ(t)` whose expansion at `t = 0` is the power series `Z`; it is `0` if
there is none.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, formula (2.2).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
noncomputable def toRatFunc (Z : PowerSeries ℚ) : RatFunc ℚ :=
  Function.extend (algebraMap (RatFunc ℚ) ℚ⸨X⸩) id 0 Z

end ComplementaryLemmas.PowerSeries

namespace AlgebraicGeometry

variable {k : Type} [Field k] [Finite k]

/-- The number `Nₙ = #C(𝔽_{qⁿ})` of `k`-morphisms `Spec 𝔽_{qⁿ} → C`, for `n ≥ 1` (`q = #k`); `0` for
`n = 0` and when there are infinitely many.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Mustață, Zeta functions in algebraic geometry, §2.3.2, formula (2.2).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
noncomputable def finiteFieldPointCount (C : Over (Spec (.of k))) (n : ℕ) : ℕ :=
  haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    Nat.card (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (FiniteField.Extension k (ringChar k) n)))) ⟶ C)

/-- The zeta function `Z(C, t) ∈ ℚ⟦t⟧` of a curve `C` over `k = 𝔽_q`: `log Z(C, t) = Σ Nₙ tⁿ / n`
with `Nₙ = #C(𝔽_{qⁿ})`. Defined for every `k`-scheme (its Hasse–Weil zeta series).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Mustață, Zeta functions in algebraic geometry, §2.3.2, formula (2.2).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
noncomputable def zetaSeries (C : Over (Spec (.of k))) : PowerSeries ℚ :=
  PowerSeries.zetaOfCounts fun n ↦ finiteFieldPointCount C n

/-- The zeta function in the `s`-variable, `ζ(C, s) = Z(C, q^{-s})`: the value at `t = q^{-s}` of
the rational function `Z(C, t)`, so a meromorphic function of `s` on the whole
plane. At a pole, where it is usually left undefined, its value here is `0`. It is defined for
every `k`-scheme `C`, and is `0` should `zetaSeries C` not be the expansion of a rational function.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Poonen, Lectures on rational points on curves, Definition 3.4.1.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
noncomputable def zetaFunction (C : Over (Spec (.of k))) (s : ℂ) : ℂ :=
  let Z := ComplementaryLemmas.PowerSeries.toRatFunc (zetaSeries C)
  Z.eval (algebraMap ℚ ℂ) ((Nat.card k : ℂ) ^ (-s))

/-- A `K`-scheme `C` has good reduction over `R` (`K` an `R`-algebra) if it is the generic fibre of
a smooth proper `R`-scheme `𝒞`: `𝒞 ×_{Spec R} Spec K ≅ C` over `K`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-def-good-reduction-bad-reduction. -/
def HasGoodReductionOver (R : Type u) [CommRing R] {K : Type u} [CommRing K] [Algebra R K]
    (C : Over (Spec (.of K))) : Prop :=
  ∃ 𝒞 : Over (Spec (.of R)), Smooth 𝒞.hom ∧ IsProper 𝒞.hom ∧
    Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝒞 ≅ C)

/-- A prime `p` is good for a curve `C` over `ℚ` if `C_{ℚ_p}` has good reduction over `ℤ_p`; the
bad primes are the others.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-def-good-reduction-bad-reduction. -/
def HasGoodReductionAt (C : Over (Spec (.of ℚ))) (p : ℕ) [Fact p.Prime] : Prop :=
  HasGoodReductionOver ℤ_[p]
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p])))).obj C)

/-- The reduction `C(p)` over `𝔽_p` of a curve `C` over `ℚ` at a good prime `p`: the special fibre
of a chosen smooth proper model over `ℤ_p`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-def-good-reduction-bad-reduction. -/
noncomputable def reductionAt (C : Over (Spec (.of ℚ))) (p : ℕ) [Fact p.Prime]
    (h : HasGoodReductionAt C p) : Over (Spec (.of (ZMod p))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))))).obj h.choose

/-- The local factors of the zeta function of a curve `C` over `ℚ`: the numerators
`P_p(T) = ∏ᵢ (1 - αᵢ(p) T) ∈ ℤ[T]`, `P_p(0) = 1`, with `Z(C(p), T) = P_p(T)/((1 - T)(1 - pT))` at
good `p`. At bad `p` they are Serre's (`ℓ`-adic inertia invariants), not definable here: data.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
structure HasseWeilFactors (C : Over (Spec (.of ℚ))) where
  /-- The numerator `P_p` of the local zeta function at `p`. -/
  numerator : Nat.Primes → ℤ[X]
  coeff_zero : ∀ p, (numerator p).coeff 0 = 1
  good : ∀ p : Nat.Primes, haveI : Fact (p : ℕ).Prime := ⟨p.2⟩; ∀ h : HasGoodReductionAt C p,
    (((numerator p).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) =
      zetaSeries (reductionAt C p h) * ((1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℚ) * .X))

namespace HasseWeilFactors

variable {C : Over (Spec (.of ℚ))} (F : HasseWeilFactors C)

/-- The local zeta function `ζ_p(C, s) = P_p(p^{-s}) / ((1 - p^{-s})(1 - p^{1-s}))`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
noncomputable def localZeta (p : Nat.Primes) (s : ℂ) : ℂ :=
  aeval ((p : ℂ) ^ (-s)) (F.numerator p) / ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (1 - s)))

/-- The zeta function `ζ(C, s) = ∏_p ζ_p(C, s)` of a curve over `ℚ` (`1` if not multipliable).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
noncomputable def zeta (s : ℂ) : ℂ := ∏' p : Nat.Primes, F.localZeta p s

/-- The L-function `L(C, s) = ∏_p ∏ᵢ (1 - αᵢ(p) p^{-s})⁻¹ = ∏_p P_p(p^{-s})⁻¹`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-l-function-of-a-curve-over-a-number-field. -/
noncomputable def lFunction (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, (aeval ((p : ℂ) ^ (-s)) (F.numerator p))⁻¹

end HasseWeilFactors

end AlgebraicGeometry

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K]

/-- A minimal Weierstrass model of `W` at the finite place `v`, over the completion `K_v`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
noncomputable abbrev minimalAt (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    WeierstrassCurve (v.adicCompletion K) :=
  (W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)

/-- The conductor exponents `f_v` of an elliptic curve `W` over `K`: `0` at good places, `1` at
multiplicative ones, `≥ 2` at additive ones with `= 2` when the residue characteristic is not `2`
or `3`. The wild part at `2`, `3` needs the Swan conductor (not in Mathlib): it is data.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
See more: zagier-elliptic-modular-forms-123, §4.4, unnumbered (p. 44, parenthetical remark).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), Remark 2.26.
See more: Darmon, Diamond and Taylor, Fermat's Last Theorem, §1.1 (local conductor m_p(E); global
conductor N_E); Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, Definition 24.31.
See more: frenkel-lectures-langlands-cft, p. 23, prose.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
structure ConductorExponent (W : WeierstrassCurve K) where
  /-- The exponent `f_v`. -/
  toFun : HeightOneSpectrum (𝓞 K) → ℕ
  good : ∀ v, (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K) → toFun v = 0
  multiplicative : ∀ v, (W.minimalAt v).HasMultiplicativeReduction (v.adicCompletionIntegers K) →
    toFun v = 1
  additive : ∀ v, (W.minimalAt v).HasAdditiveReduction (v.adicCompletionIntegers K) → 2 ≤ toFun v
  additive_tame : ∀ v, (W.minimalAt v).HasAdditiveReduction (v.adicCompletionIntegers K) →
    (2 : 𝓞 K) ∉ v.asIdeal → (3 : 𝓞 K) ∉ v.asIdeal → toFun v = 2

/-- The conductor `N = ∏_v 𝔭_v^{f_v}` (for `K = ℚ`, `N = ∏_p p^{f_p}` via `Ideal.absNorm`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
See more: zagier-elliptic-modular-forms-123, §4.4, unnumbered (p. 44, parenthetical remark).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), Remark 2.26.
See more: Darmon, Diamond and Taylor, Fermat's Last Theorem, §1.1 (local conductor m_p(E); global
conductor N_E); Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, Definition 24.31.
See more: frenkel-lectures-langlands-cft, p. 23, prose.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
noncomputable def ConductorExponent.conductor {W : WeierstrassCurve K} (f : W.ConductorExponent) :
    Ideal (𝓞 K) :=
  ∏ᶠ v, v.asIdeal ^ f.toFun v

/-- The completed L-function `Λ(E, s) = (2π)^{-s} Γ(s) L(E, s)` of `E` over `ℚ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-completed-l-function-of-an-elliptic-curve. -/
noncomputable def completedLSeries (W : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  LSeries.completed (fun n ↦ (W.LFunction n : ℂ)) s

/-- The twisted L-function `L_ψ(E, s) = Σ cₙ ψ(n) n^{-s}` for `L(E, s) = Σ cₙ n^{-s}`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-twisted-l-function-of-an-elliptic-curve. -/
noncomputable def twistedLSeries (W : WeierstrassCurve ℚ) {m : ℕ} (ψ : DirichletCharacter ℂ m)
    (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (W.LFunction n : ℂ) * ψ n) s

/-- The completed twisted L-function `Λ_ψ(E, s) = (m/2π)^s Γ(s) L_ψ(E, s)`, `ψ` mod `m > 0`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 111.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-twisted-l-function-of-an-elliptic-curve. -/
noncomputable def completedTwistedLSeries (W : WeierstrassCurve ℚ) {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  LSeries.completedTwist (fun n ↦ (W.LFunction n : ℂ)) ψ s

end WeierstrassCurve
