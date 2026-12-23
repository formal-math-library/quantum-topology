/-
State spaces of webs by the universal construction.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.LinkPoly.FoamEvaluation.Stack
import Canon.Lemmas.LinkPoly.FoamEvaluation.UniversalConstruction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# State spaces of webs

The universal construction gives to a web `Γ` the module over symmetric polynomials spanned by the
foams from the empty web to `Γ`, divided by the combinations that pair to zero with every foam from
`Γ` to the empty web, two foams being paired by evaluating their composite.

## Main definitions

* `GlFoam.FoamBetween.isClosed_stack`: the composite of a foam into `Γ` and a foam out of it is
  closed.
* `GlFoam.foamPairing`: the pairing of the formal combinations.
* `GlFoam.StateSpace`: the state space, with the class `GlFoam.StateSpace.foamClass` of a foam.
* `GlFoam.StateSpace.part`: its grading.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open Triangulation

/-- A foam from the empty web to the empty web is closed. -/
theorem FoamBetween.isClosed_of_empty (F : FoamBetween PlaneWeb.empty PlaneWeb.empty) :
    F.toFoam.IsClosed := by
  intro s hs
  rcases F.boundary_mem_planes s hs with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨ε, -, fan, -, hfan⟩ := F.lower_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan s.1 s.2 h
    exact e.elim0
  · obtain ⟨ε, -, fan, -, hfan⟩ := F.upper_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan s.1 s.2 h
    exact e.elim0

/-- The composite of a foam into a web and a foam out of it is closed. -/
theorem FoamBetween.isClosed_stack {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) : (F.stack G).toFoam.IsClosed :=
  (F.stack G).isClosed_of_empty

variable (N : ℕ) (k : Type) [CommRing k]

/-- The pairing of formal combinations of foams into `Γ` and out of `Γ`: two foams pair to the
evaluation of their composite. -/
noncomputable def foamPairing (Γ : PlaneWeb) :
    (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N k) →ₗ[SymPoly N k]
      (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N k) →ₗ[SymPoly N k] SymPoly N k :=
  Finsupp.linearCombination (SymPoly N k) fun F =>
    Finsupp.linearCombination (SymPoly N k) fun G =>
      (F.stack G).toDecoratedFoam.polynomialValue N k

/-- The state space of a web: the module over symmetric polynomials spanned by the foams from the
empty web to it, divided by the combinations whose pairing with every foam from it to the empty
web is zero.

See more: robert-wagner-closed-formula-evaluation p.40
See more: robert-wagner-closed-formula-evaluation p.39
Convention: the module without its grading, which is a further structure defined on it; foams out of the web replace mirror images of foams into it, the same foams; evaluation by the left-hand rule; symmetric scalars over any ring, as the source allows (p. 19), those over all polynomials by extending scalars. -/
abbrev StateSpace (Γ : PlaneWeb) : Type :=
  (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N k) ⧸ LinearMap.ker (foamPairing N k Γ)

namespace StateSpace

variable {Γ : PlaneWeb}

/-- The class of a foam in the state space of its top web. -/
noncomputable def foamClass (F : FoamBetween PlaneWeb.empty Γ) : StateSpace N k Γ :=
  Submodule.Quotient.mk (Finsupp.single F 1)

/-- The part of degree `j` of a state space: it is spanned over `k` by the classes of the foams
with homogeneous decorations times homogeneous symmetric polynomials, the degree of such a product
being twice that of the polynomial plus that of the foam.

See more: robert-wagner-closed-formula-evaluation p.40
See more: robert-wagner-closed-formula-evaluation p.39
Convention: the scalars are the symmetric polynomials, as for the state spaces, rather than all polynomials in the variables. -/
noncomputable def part (Γ : PlaneWeb) (j : ℤ) : Submodule k (StateSpace N k Γ) :=
  Submodule.span k {x | ∃ (p : SymPoly N k) (d : ℕ) (F : FoamBetween PlaneWeb.empty Γ),
    p.1.IsHomogeneous d ∧ F.toDecoratedFoam.IsHomogeneous ∧
      2 * (d : ℤ) + F.toDecoratedFoam.degree N = j ∧ p • foamClass N k F = x}

end StateSpace

end GlFoam
