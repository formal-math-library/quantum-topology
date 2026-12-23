/-
The linking pairing of an oriented 3-manifold, by surfaces bounding multiples of curves.
-/
import Canon.Manifold.FundamentalCycle
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.Manifold.LocalCycle
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The linking pairing of a 3-manifold

Let `N` be an oriented 3-manifold, compact or not, with or without boundary.  Two torsion classes
`α` and `β` of `H_1(N; ℤ)` have a linking number in `ℚ/ℤ`: a multiple `n · a` of a curve `a`
representing `α` bounds a surface `F`, and the number is `1/n` times the intersection number of
`F` with a curve `b` representing `β`.  This is a bi-additive map on the torsion subgroup, the
linking pairing of `N`.

The recipe is stated for singular chains.  The curves are singular `1`-cycles, the surface is a
singular `2`-chain `F` with `∂F = n · a`, and the intersection number `F · b` is the value on `F`
of an integral `2`-cocycle `η` with compact support that is Poincaré dual to `b`.  That is: `η`
vanishes on the chains that miss a compact set `K` of interior points, and `b` is the cap product
of `η` with a chain `μ` that represents the orientation along `K`; for a closed manifold `K` may
be all of `N`, and then `μ` is a fundamental cycle.  Homology is Mathlib's singular homology, and
`ℚ/ℤ` is Mathlib's `AddCircle (1 : ℚ)`.

## Main definition

* `Manifold3.IsLinkingPairing o L`: the bi-additive map `L` on the torsion subgroup of
  `H_1(N; ℤ)` is the linking pairing of the 3-manifold `N` with orientation `o`.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Manifold3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The element `q` of `ℚ/ℤ` is a value of the linking recipe on the classes `α` and `β` of
`H_1(N; ℤ)`, for the orientation `o` of the 3-manifold `N`.  In full, `N` has dimension three and
there are

* singular `1`-cycles `a` and `b` representing `α` and `β`;
* a non-zero integer `n` and a singular `2`-chain `F` with `∂F = n · a`;
* a compact set `K` of interior points of `N` and a singular `3`-chain `μ` that represents the
  orientation along `K`: its boundary misses `K`, and at every point `x` of `K` it is homologous,
  relative to the complement of `x`, to an affine simplex around `x` in the chart, taken with the
  sign of its orientation;
* an integral singular `2`-cochain `η` that vanishes on the chains missing `K`, whose cap product
  with `μ` is `b` (every integral `1`-cochain `φ` takes on `b` the value of `φ ∪ η` on `μ`), and
  a rational singular `1`-cochain `γ` with coboundary `η`;

such that `q` is the class of the rational number `η(F) / n`.  The integer `η(F)` is the
intersection number `F · b`. -/
def IsLinkingPairing.IsValue (o : Manifold.Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) : Prop :=
  Module.finrank ℝ E = 3 ∧
    ∃ (a b : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).cycles 1) (n : ℤ)
      (F : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).X 2)
      (K : Set N) (μ : singularChain N 3) (η : singularCochain N ℤ 2)
      (γ : singularCochain N ℚ 1),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).homologyπ 1).hom a = α ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).homologyπ 1).hom b = β ∧
      n ≠ 0 ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).d 2 1).hom F =
        n • ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a ∧
      IsCompact K ∧ (∀ x ∈ K, I.IsInteriorPoint x) ∧
      singularChainBoundary N 3 μ ∈ singularChainsIn N Kᶜ 2 ∧
      (∀ x ∈ K, Manifold.IsLocalCycleAt o μ x) ∧
      (∀ c ∈ singularChainsIn N Kᶜ 2, Finsupp.linearCombination ℤ η c = 0) ∧
      (∀ φ : singularCochain N ℤ 1,
        singularChainEval ℤ 1 φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom b) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 2 φ η) μ) ∧
      (∀ σ, singularCoboundary ℤ N ℚ 1 γ σ = (η σ : ℚ)) ∧
      q = (((singularChainEval ℤ 2 η F : ℤ) / n : ℚ) : AddCircle (1 : ℚ))

/-- The bi-additive map `L` on the torsion subgroup of `H_1(N; ℤ)`, with values in `ℚ/ℤ`, is the
**linking pairing** of the 3-manifold `N` with orientation `o`: on torsion classes `α` and `β`
its value is the class of `(1/n) · (F · b)`, whatever the choices.  Here `a` and `b` are curves
representing `α` and `β`, the integer `n` is not zero, `F` is a surface with `∂F = n · a`, and
`F · b` is the intersection number of `F` with `b`.  In full: an element `q` of `ℚ/ℤ` is a value
of this recipe on `α` and `β`, with singular cycles for the curves, a singular chain for the
surface and the value on `F` of a cocycle dual to `b` for `F · b`, exactly when `q = L α β`.

The manifold need not be compact and may have a boundary.

See more: ohtsuki-problems-invariants p.46
See more: ohtsuki-problems-invariants p.46
Convention: on singular chains: the curves are cycles `a`, `b`, the surface a chain `F` with `∂F = n · a`; `F · b` is `η(F)` for a cocycle `η` with compact support and a rational primitive, Poincaré dual to `b`: `η ∩ μ = b` for a chain `μ` representing the orientation on the support. -/
def IsLinkingPairing (o : Manifold.Orientation I N)
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ)) : Prop :=
  ∀ (α β : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))) (q : AddCircle (1 : ℚ)),
    IsLinkingPairing.IsValue o (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) β q ↔ q = L α β

end Manifold3
