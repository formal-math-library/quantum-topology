/-
The strata of an affine variety and the Hamiltonian flows of regular functions on them.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Smooth.Locus

/-!
# Strata of an affine variety and Hamiltonian flows on them

The points of a `ℂ`-algebra `A` are its characters.  The first stratum is the smooth locus, the
next one is the smooth locus of what is left, and so on.  On a stratum every regular function, that
is every function that is locally a quotient of elements of `A`, has a Hamiltonian flow for a
Poisson bracket on `A`.

## Main definitions

* `PoissonAlgebra.stratum`: the strata.
* `PoissonAlgebra.FlowOn`: the flows of regular functions.
-/

noncomputable section

open Set

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The **smooth locus** of a closed set `Z` of points of `A`: the points of `Z` at which the
coordinate ring of `Z`, the quotient of `A` by the elements that vanish on `Z`, is smooth. -/
def smoothLocus (Z : Set (A →ₐ[ℂ] ℂ)) : Set (A →ₐ[ℂ] ℂ) :=
  {χ ∈ Z | ∃ p ∈ Algebra.smoothLocus ℂ (A ⧸ ⨅ φ ∈ Z, RingHom.ker φ),
    p.asIdeal.comap (Ideal.Quotient.mk _) = RingHom.ker χ}

variable (A) in
/-- The points that are left when the first `i` strata are removed. -/
def residual : ℕ → Set (A →ₐ[ℂ] ℂ)
  | 0 => univ
  | i + 1 => residual i \ smoothLocus (residual i)

variable (A) in
/-- The **strata** of the points of `A`: the stratum `i` is the smooth locus of what is left when
all strata before it are removed.

See more: standard textbooks
Convention: the source's `X ∖ X^i`, whose smooth locus is the next stratum, is read as what the strata up to `i` leave; the strata after the last one are empty. -/
def stratum (i : ℕ) : Set (A →ₐ[ℂ] ℂ) :=
  smoothLocus (residual A i)

/-- The function `f` is the quotient of `a` by `b` at the points of `S` where `b` does not
vanish. -/
def IsQuotientOn (S : Set (A →ₐ[ℂ] ℂ)) (f : (A →ₐ[ℂ] ℂ) → ℂ) (a b : A) : Prop :=
  ∀ ψ ∈ S, ψ b ≠ 0 → f ψ = ψ a / ψ b

/-- `f` is a **regular function** on the set `S` of points: near each point of `S` it is a quotient
of two elements of `A`. -/
def IsRegularOn (S : Set (A →ₐ[ℂ] ℂ)) (f : (A →ₐ[ℂ] ℂ) → ℂ) : Prop :=
  ∀ χ ∈ S, ∃ a b : A, χ b ≠ 0 ∧ IsQuotientOn S f a b

/-- The point `y` is reached from `x` inside `S` by running the **Hamiltonian flow** of a regular
function `f` on `S` for some time `t`: where `f = a / b`, the flow moves `g` by
`{a / b, g} = (b {a, g} - a {b, g}) / b²`.

See more: standard textbooks
Convention: the time is real; complex times come from complex multiples of `f`. -/
def FlowOn (P : PoissonAlgebra ℂ A) (S : Set (A →ₐ[ℂ] ℂ)) (x y : A →ₐ[ℂ] ℂ) : Prop :=
  ∃ f, IsRegularOn S f ∧ ∃ (γ : ℝ → A →ₐ[ℂ] ℂ) (t : ℝ), γ 0 = x ∧ γ t = y ∧
    ∀ s ∈ uIcc 0 t, γ s ∈ S ∧ ∀ a b : A, γ s b ≠ 0 → IsQuotientOn S f a b → ∀ g : A,
      HasDerivWithinAt (fun r => γ r g)
        ((γ s b * γ s (P.bracket a g) - γ s a * γ s (P.bracket b g)) / γ s b ^ 2) (uIcc 0 t) s

end PoissonAlgebra

end
