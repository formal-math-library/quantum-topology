import Canon.AlgebraicGeometry.Analytic.Analytification
import Canon.NumberTheory.Adele.Restricted
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

universe u w

open CategoryTheory AbsoluteValue
open scoped RestrictedProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace ValuedPoints

/-- The **integral points** `X(O_v) ⊆ X(k_v)` of the model of the `k`-scheme `X` given by the
finitely many charts `(U_j, f_j)`: the points `p` lying in some `U_j(k_v)` at which every `g ∈ f_j`
takes a value in `O_v`. For a finite affine cover `U_j` with `f_j` generating `Γ(X, U_j)` over `k`,
it is `𝒳(O_v)` for the model `𝒳` glued from the `Spec O_{k,S}[f_j]`, for `v ∉ S`. At an
archimedean place it is `X(k_v)`.
Original citation: Poonen, Rational Points on Varieties, §2.6.3.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 October 2019),
§12.1.3; Fehm, Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431.
Catalogue: nt-def-adelic-points-of-a-variety. -/
def integralPoints {s : X ⟶ Spec (.of k)} (v : Place k) {J : Type w} [Finite J] (U : J → X.Opens)
    (f : ∀ j, Finset Γ(X, U j)) : Set (ValuedPoints X s v.Completion) :=
  {p | ∃ j, ∃ h : ⊤ ≤ p.1 ⁻¹ᵁ U j, ∀ g ∈ f j, eval g p h ∈ v.completionIntegers}

end ValuedPoints

variable (s : X ⟶ Spec (.of k)) {J : Type w} [Finite J] (U : J → X.Opens)
  (f : ∀ j, Finset Γ(X, U j))

/-- The **adelic points** `X(𝔸) = ∏'_v (X(k_v), X(O_v))` of the `k`-scheme `X`, for the model given
by the finitely many charts `(U, f)` (for a finite affine cover with generating `f_j`, Poonen's
`X(𝔸)`): the families `(x_v)` of `k_v`-points with `x_v ∈ X(O_v)` for all but finitely many
places `v`. It carries the restricted-product topology of the analytic topologies (the adelic
topology).
Original citation: Poonen, Rational Points on Varieties, §2.6.3.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §12.1.3;
Sharifi, Algebraic Number Theory, Definition 10.1.1; Stein, Algebraic Number Theory, a Computational
Approach (2012), Definition 18.2.1.
Catalogue: nt-def-adelic-points-of-a-variety. -/
abbrev AdelicPoints : Type u :=
  Πʳ v : Place k, [ValuedPoints X s v.Completion, ValuedPoints.integralPoints v U f]

/-- The **prime-to-`S` adelic points** `X(𝔸^S) = ∏'_{v ∉ S} (X(k_v), X(O_v))` of the `k`-scheme `X`,
for a finite set `S` of places and the model given by the finitely many charts `(U, f)` (a finite
affine cover with generating `f_j` in the usual setup), with the restricted-product topology of the
analytic topologies (the adelic topology on `X(𝔸^S)`).
Original citation: Poonen, Rational Points on Varieties, §2.6.4.5.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), Definition
12.2.7; Rapinchuk, Tralle, On almost strong approximation in reductive algebraic groups,
arXiv:2503.00696.
Catalogue: nt-def-strong-approximation. -/
abbrev AdelicPointsAwayFrom (S : Finset (Place k)) : Type u :=
  Πʳ v : ↥((S : Set (Place k))ᶜ),
    [ValuedPoints X s (v : Place k).Completion, ValuedPoints.integralPoints (v : Place k) U f]

/-- The `k`-scheme `X` satisfies **weak approximation** if the image of `X(k) → ∏_v X(k_v)` is
dense for the product of the analytic topologies: the families `(x_v)` with
`x_v = p ∘ (Spec k_v → Spec k)` for one `p ∈ X(k)` are dense. No condition `X(k_v) ≠ ∅` is built
in; where some `X(k_v)` is empty the condition holds vacuously.
Original citation: Poonen, Rational Points on Varieties, §2.6.4.5.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 October 2019),
Definition 12.2.2.
Catalogue: nt-def-weak-approximation. -/
def SatisfiesWeakApproximation : Prop :=
  Dense {x : ∀ v : Place k, ValuedPoints X s v.Completion | ∃ p : ValuedPoints X s k,
    ∀ v, (x v).1 = Spec.map (CommRingCat.ofHom (algebraMap k v.Completion)) ≫ p.1}

/-- The `k`-scheme `X` satisfies **adelic approximation** (adelic density) if the image of
`X(k) → X(𝔸)` is dense for the adelic topology, `X(𝔸)` taken for the model given by the finitely
many charts `(U, f)` (a finite affine cover with generating `f_j` in the usual definition).
Original citation: Poonen, Rational Points on Varieties, §2.6.4.5.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), Definition
12.2.7.
Catalogue: nt-def-adelic-approximation. -/
def SatisfiesAdelicApproximation : Prop :=
  Dense {x : AdelicPoints s U f | ∃ p : ValuedPoints X s k,
    ∀ v, (x v).1 = Spec.map (CommRingCat.ofHom (algebraMap k v.Completion)) ≫ p.1}

/-- The `k`-scheme `X` satisfies **strong approximation with respect to** the finite set `S` of
places if the image of `X(k) → X(𝔸^S)` is dense for the adelic topology on `X(𝔸^S)`, taken for the
model given by the finitely many charts `(U, f)` (a finite affine cover with generating `f_j` in
the usual definition).
Original citation: Poonen, Rational Points on Varieties, §2.6.4.5.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), Definition
12.2.7; Rapinchuk, Tralle, On almost strong approximation in reductive algebraic groups,
arXiv:2503.00696.
Catalogue: nt-def-strong-approximation. -/
def SatisfiesStrongApproximation (S : Finset (Place k)) : Prop :=
  Dense {x : AdelicPointsAwayFrom s U f S | ∃ p : ValuedPoints X s k,
    ∀ v : ↥((S : Set (Place k))ᶜ),
      (x v).1 = Spec.map (CommRingCat.ofHom (algebraMap k (v : Place k).Completion)) ≫ p.1}

end AlgebraicGeometry.Scheme

namespace MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] {σ ι : Type*}

/-- **Chasing denominators**: for a discrete valuation ring `R` with fraction field `K` and
uniformiser `π`, the equations `g_i` over the residue field are obtained from the equations `f_i`
over `K` by scaling each `f_i` by a power `π^n` (`n ∈ ℤ`) so that its coefficients lie in `R` and
one of them is a unit, then reducing modulo `π`. The zero equation reduces to zero. The result
depends on the equations, not only on the variety they define.
Original citation: Poonen, Rational Points on Varieties, §3.2.3.
See more: Darmon, Diamond, Taylor, Fermat's Last Theorem.
Catalogue: nt-con-chasing-denominators. -/
def IsLowbrowReduction [IsFractionRing R K] (π : R) (f : ι → MvPolynomial σ K)
    (g : ι → MvPolynomial σ (IsLocalRing.ResidueField R)) : Prop :=
  ∀ i, ∃ (n : ℤ) (F : MvPolynomial σ R), map (algebraMap R K) F = algebraMap R K π ^ n • f i ∧
    (F = 0 ∨ ∃ m, IsUnit (F.coeff m)) ∧ g i = map (IsLocalRing.residue R) F

end MvPolynomial
