import Canon.NumberTheory.FunctionField.WeilGroup
import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Trace

universe u

open CategoryTheory MonoidalCategory FiniteField

noncomputable section

namespace Representation

variable {E K Ω V : Type*} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [AddCommGroup V] [Module E V]

/-- `[V]`: the trace of the geometric Frobenius `F` (the inverse of `x ↦ x^q`) on a vector space
`V` with an action of `Gal(F̄_q/F_q)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
def geomFrobeniusTrace (ρ : Representation E Gal(Ω/K) V) : E :=
  LinearMap.trace E V (ρ (geomFrobenius K Ω))

end Representation

namespace FDRep

variable {E G : Type u} [Field E] [Monoid G]

/-- The one-dimensional representation `E` on which `g` acts by the scalar `ψ(g)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equations (2.6)-(2.7).
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
def ofCharacter (ψ : G →* Eˣ) : FDRep E G :=
  FDRep.of ((Algebra.lmul E E).toRingHom.toMonoidHom.comp ((Units.coeHom E).comp ψ))

/-- The Euler characteristic `∑ (-1)^i dim C^i` of a complex of finite-dimensional
representations: the image of `[C]` under `K(Spec k, Q̄_ℓ) = ℤ`. For `C = RΓ_c(X, K)`, `k`
algebraically closed, it is `χ(X, K) = a_![K]`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil (Publ. Math. IHÉS 65, 1987), (0.8), last paragraph.
Catalogue: rt-def-euler-characteristic. -/
def eulerChar (C : CochainComplex (FDRep E G) ℤ) : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℤ) fun i => ModuleCat.of E (C.X i)

end FDRep

namespace FiniteField

variable {E K Ω : Type u} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- `[V] = ∑_{p, i} (-1)^{p + i} tr(F | V_p^i)`: the super trace of the geometric Frobenius on a
complex `V = (V₀, V₁)` of super `Gal(F̄_q/F_q)`-modules.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equations (2.6)-(2.7).
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius.
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
def superTrace (V : GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ)) : E :=
  ∑ p : ZMod 2, ((((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) : E) *
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) * Representation.geomFrobeniusTrace ((V p).X i).ρ

variable (E K Ω) in
/-- A half Tate twist `Q̄_ℓ(1/2)`: a character `χ` of `Gal(F̄_q/F_q)` with `χ(F)² = q⁻¹`, the
choice of square root of the cyclotomic character the source fixes. Continuity is not recorded.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equations (2.6)-(2.7).
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
structure HalfTateCharacter where
  /-- The character `χ`. -/
  toMonoidHom : Gal(Ω/K) →* Eˣ
  /-- `χ(F)² = q⁻¹`, `F` the geometric Frobenius and `q = |K|`. -/
  sq_geomFrobenius : (toMonoidHom (geomFrobenius K Ω) : E) ^ 2 = (Fintype.card K : E)⁻¹

/-- `Π^b V[b]`: the super shift, `(Π^b V[b])_p = V_{p+b}[b]`; this is `V⟨b⟩` without a Frobenius.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equations (2.6)-(2.7).
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
def superShift (b : ℤ) (V : GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ)) :
    GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ) :=
  fun p => (V (p + b))⟦b⟧

/-- `V⟨b⟩ = Π^b V(b, b/2]`: the super shift `Π^b V[b]` twisted by `Q̄_ℓ(b/2) = E(χ^b)`, so that
`[V⟨b⟩] = q^{-b/2}[V]` with no sign.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equations (2.6)-(2.7).
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
def superTwist (χ : HalfTateCharacter E K Ω) (b : ℤ)
    (V : GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ)) :
    GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ) :=
  fun p => (Functor.mapHomologicalComplex (tensorRight (FDRep.ofCharacter (χ.toMonoidHom ^ b)))
    _).obj (superShift b V p)

/-- The conductor `a(X, K) = -χ(X ⊗ F̄, K)`, for `C` a complex computing `RΓ(X ⊗ F̄, K)`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil (Publ. Math. IHÉS 65, 1987), (3.1.1.4), (3.1.1.5).
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
def conductor (C : CochainComplex (FDRep E Gal(Ω/K)) ℤ) : ℤ :=
  -FDRep.eulerChar C

/-- The constant `ε(X, K) = det(-F, RΓ(X ⊗ F̄, K))⁻¹ = ∏_i det(-F | C^i)^{-(-1)^i}`, `F` the
geometric Frobenius, for `C` a complex computing `RΓ(X ⊗ F̄, K)`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil (Publ. Math. IHÉS 65, 1987), (3.1.1.4), (3.1.1.5).
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
def epsilonFactor (C : CochainComplex (FDRep E Gal(Ω/K)) ℤ) : E :=
  (∏ᶠ i : ℤ, LinearMap.det (-(C.X i).ρ (geomFrobenius K Ω)) ^ (i.negOnePow : ℤ))⁻¹

end FiniteField

namespace FunctionField

variable {P : Type*} [CommGroup P]

/-- `ξ^norm(s, χ) = ε(s, χ)^{-1/2} ξ(s, χ) = χ(B)^{-1/2} q^{(s-1/2)(g-1)} ξ(s, χ)` for a global
function field of genus `g` over `F_q`, `ξ` its completed L-function on unramified characters `χ`
of `P = Pic X`, and `χ(B)^{1/2} = χ(θ)` for a spin structure `θ` (`θ² = B`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §E.1.2.
Catalogue: rt-not-normalized-completed-l-function-norm. -/
def normalizedCompletedLFunction (q g : ℕ) (θ : P) (ξ : (P →* ℂˣ) → ℂ → ℂ) (χ : P →* ℂˣ)
    (s : ℂ) : ℂ :=
  (χ θ : ℂ)⁻¹ * (q : ℂ) ^ ((s - 1 / 2) * ((g : ℂ) - 1)) * ξ χ s

end FunctionField
