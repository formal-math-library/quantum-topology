import Canon.AlgebraicGeometry.Perverse.LocalConstant.Epsilon
import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Canon.NumberTheory.Automorphic.GodementJacquet
import Canon.NumberTheory.FunctionField.EpsilonFactor
import Canon.NumberTheory.GaloisRepresentation.Basic
import Canon.NumberTheory.GaloisRepresentation.Purity
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.RepresentationTheory.FDRep

universe u v

open CategoryTheory MonoidalCategory Module Polynomial
noncomputable section

section GodementJacquet

open scoped WithZero

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL n K) V}
  {ψ : AddChar K Circle} {μM : MeasureTheory.Measure (Matrix n n K)}
  {μ : MeasureTheory.Measure (GL n K)}

/-- Godement–Jacquet's local constant `ε(s, π_x, ψ_x)` of a representation `π_x` of `GL_n` as a
function of `s`: the factor `ε t^a` of the local functional equation (`GodementJacquetFactors`) at
`t = q^{-s}`, for `q` the cardinality of the residue field. So
`ε(s, π_x, ψ_x) = q^{a(π_x, ψ_x)·(1/2 - s)} · ε(1/2, π_x, ψ_x)`. The exponent
`a = a(π_x, ψ_x)` belongs to the whole representation: `n` does not multiply it.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarques (3.1.3.1).
Catalogue: rt-not-godement-jacquet-s-s-parametrized-notation-local-constant. -/
def godementJacquetEpsilon (D : ρ.GodementJacquetFactors ψ μM μ) (s : ℂ) : ℂ :=
  D.ε * (Nat.card (Valued.ResidueField K) : ℂ) ^ (-(D.exponent * s))

end GodementJacquet

namespace MeasureTheory

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]

/-- The pairing `⟨f, g⟩ = ∫_X f(x) g(x) dμ(x)` of functions on a measure space `(X, μ)`, called
an inner product by abuse: it is bilinear, with no complex conjugation on either factor. For
`f g` not integrable it is `0` (Mathlib's Bochner integral).
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.10.1, unnumbered.
Catalogue: rt-def-inner-product-notation-used-bilinear-pairing-functions. -/
def bilinearPairing (μ : Measure X) (f g : X → 𝕜) : 𝕜 :=
  ∫ x, f x * g x ∂μ

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The Petersson-type pairing `⟨f₁, f₂⟩ = ∫_{Γ\G} f₁(g) f₂(g) dg` of left-`Γ`-invariant
functions on `G` (for `G = GL_k(𝔸)`, `Γ = GL_k(F)`, `μ` a Haar measure): the bilinear pairing
on a fundamental domain `𝓕` of a countable `Γ` acting on `(G, μ)` by left multiplication, `μ`
invariant under `Γ`, `dg` the quotient of `μ` by the counting measure on `Γ`. No complex
conjugation. When left translations are measurable (`MeasurableConstSMul Γ G`) it does not
depend on `𝓕` (`IsFundamentalDomain.setIntegral_eq`).
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, formula (10.2) region, unnumbered.
Catalogue: rt-def-petersson-type-inner-product-automorphic-forms. -/
def automorphicBilinearPairing (Γ : Subgroup G) [Countable Γ] (μ : Measure G)
    [SMulInvariantMeasure Γ G μ] (𝓕 : Set G)
    (_h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (f₁ f₂ : G → 𝕜) (_hf₁ : ∀ γ ∈ Γ, ∀ g, f₁ (γ * g) = f₁ g)
    (_hf₂ : ∀ γ ∈ Γ, ∀ g, f₂ (γ * g) = f₂ g) : 𝕜 :=
  bilinearPairing (μ.restrict 𝓕) f₁ f₂

end MeasureTheory

namespace CategoryTheory

variable (k : Type u) [Field k] {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasShift C ℤ]

/-- The pairing `⟨K, K'⟩ = RHom(K, K')` of objects of a `k`-linear category with a shift, `k` a
field (for the source's `D(Bun_k)` with coefficients `ℚ̄_ℓ`: there `k` is the rank of the
bundles, not this coefficient field, which is `ℚ̄_ℓ`), as the graded `k`-vector space
`n ↦ Hom(K, K'[n]) = Hⁿ RHom(K, K')`; over a field this determines `RHom(K, K')`. The finiteness
conditions of the source (`K` a `!`-extension from a finite type substack, or `K'` a
`*`-extension) are where `RHom` is computed in the ind-completion; here `Hom` always exists.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, Remark 10.9, unnumbered.
Catalogue: rt-not-rhom-pairing-notation-complexes-bun-k. -/
def rHomPairing (K K' : C) : GradedObject ℤ (ModuleCat.{v} k) :=
  fun n => ModuleCat.of k (K ⟶ (shiftFunctor C n).obj K')

end CategoryTheory

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `σ_i(A)`, `det(t - A) = t^r + σ₁(A) t^{r-1} + ⋯ + σ_r(A)` for `A` an `r × r` matrix: the
coefficient of `t^{r-i}` in `A.charpoly`; `σ₀(A) = 1`, and `σ_i(A) = 0` for `i > r`.
So `σ₁(A) = -tr A`, `σ_r(A) = (-1)^r det A`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, p. 20, prose (§6, ⸢Hitchin's proper map⸣).
Catalogue: rt-not-elementary-symmetric-polynomials-coefficients-characteristic. -/
def charpolySigma (A : Matrix n n R) (i : ℕ) : R :=
  if i ≤ Fintype.card n then A.charpoly.coeff (Fintype.card n - i) else 0

end Matrix

namespace Representation

variable {E G V : Type*} [Field E] [Monoid G] [AddCommGroup V] [Module E V]

/-- `det V = ⋀^{r(V)} V`, `r(V) = dim V`, with `g` acting by `⋀^{r(V)} ρ(g)`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarques (3.4.2.1).
Catalogue: rt-not-determinant-complex-galois-module. -/
def det (ρ : Representation E G V) : Representation E G (⋀[E]^(finrank E V) V) :=
  ρ.monoidExteriorPower (finrank E V)

end Representation

namespace FDRep

variable {E : Type u} [Field E] {G : Type v} [Group G]

/-- `det V = ⋀^{r(V)} V` for a finite-dimensional representation `V` (a Galois module).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarques (3.4.2.1).
Catalogue: rt-not-determinant-complex-galois-module. -/
def det (V : FDRep E G) : FDRep E G := FDRep.of (Representation.det V.ρ)

/-- `det K = ⊗_{i ∈ ℤ} det(Hⁱ K)^{(-1)^i}` from the cohomology `H i = Hⁱ K`, zero for `|i| > N`:
`det(Hⁱ)` for `i` even, its dual for `i` odd, tensored over `i = -N, …, N` in increasing order,
ending with the unit.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarques (3.4.2.1).
Catalogue: rt-not-determinant-complex-galois-module. -/
def detComplex (H : ℤ → FDRep E G) (N : ℕ) (_hH : ∀ i : ℤ, (N : ℤ) < |i| → finrank E (H i) = 0) :
    FDRep E G :=
  ((List.range (2 * N + 1)).map fun j : ℕ => (j : ℤ) - N).foldr
    (fun i D => (if i % 2 = 0 then (H i).det else FDRep.of (Representation.dual (H i).det.ρ)) ⊗ D)
    (𝟙_ (FDRep E G))

end FDRep

namespace FDRep

variable {E : Type u} [Field E] {k L : Type v} [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L]

/-- `det(1 - t·Frob_x, F) ∈ E[t]` for the stalk `V = F_x̄`, a representation of
`Gal(k(x)̄/k(x))`: the reverse characteristic polynomial of the geometric Frobenius acting on
`V`, given by the library's `Representation.geometricFrobeniusCharpoly` of `V.ρ`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (0.9).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
def localCharPoly (V : FDRep E (L ≃ₐ[k] L)) : E[X] :=
  Representation.geometricFrobeniusCharpoly V.ρ

/-- `tr(Frob_x, F)`, the trace of the geometric Frobenius on the stalk `V = F_x̄`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (0.9).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
def frobeniusTrace (V : FDRep E (L ≃ₐ[k] L)) : E :=
  Representation.geomFrobeniusTrace V.ρ

/-- `det(Frob_x, F)`, the determinant of the geometric Frobenius on the stalk `V = F_x̄`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (0.9).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
def frobeniusDet (V : FDRep E (L ≃ₐ[k] L)) : E :=
  LinearMap.det (V.ρ (FiniteField.geomFrobenius k L))

/-- `det(1 - t·Frob_x, K) = ∏_i det(1 - t·Frob_x, Hⁱ K)^{(-1)^i} ∈ E(t)` from the stalks
`H i = Hⁱ(K)_x̄`, zero for `|i| > N`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (0.9).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
def localCharPolyComplex (H : ℤ → FDRep E (L ≃ₐ[k] L)) (N : ℕ)
    (_hH : ∀ i : ℤ, (N : ℤ) < |i| → finrank E (H i) = 0) : RatFunc E :=
  ∏ i ∈ Finset.Icc (-(N : ℤ)) N, algebraMap E[X] (RatFunc E) (H i).localCharPoly ^ (i.negOnePow : ℤ)

end FDRep
