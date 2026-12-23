/-
Graphs of a manifold in two parts with pairs of residual coordinates across.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphEnds
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign

/-!
# Graphs with pairs of residual coordinates across two parts

The bulk vertices and the boundary vertices are given to two parts of a manifold, the residual
coordinates likewise.  A crossed pairing of the ends of a graph joins ends of different parts only
with a `B` in the first and an `A` in the second part, and may join two residual coordinates of
different parts.  Its weight is that of the graph on the other variables, restricted to
configurations in the parts, times a number for each pair of residual coordinates, with the sign of
the parameters.  These are the terms of two states paired along a seam.

## Main definitions

* `QuantisationTheory.BVBFV.IsCrossedPairing`: the pairings.
* `QuantisationTheory.BVBFV.crossedIntegrand`, `QuantisationTheory.BVBFV.crossedWeight`: their terms.
* `QuantisationTheory.BVBFV.crossedState`: the sum.
* `QuantisationTheory.BVBFV.crossedQuadratic`: the quadratic functional of the values of pairs.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}

/-- The part of a residual index; composite variables count to the first. -/
def variablePart (side : G.Res → Bool) : CompositeIndex ι G.Res → Bool
  | Sum.inl (_, _, r) => side r
  | Sum.inr _ => false

/-- The part of an end, given the parts of the vertices and of the residual coordinates. -/
def endPart (side : G.Res → Bool) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool) :
    GraphEnd V G τ l → Bool
  | Sum.inl (Sum.inl h) => part (Sum.inl h.1)
  | Sum.inl (Sum.inr h) => part (Sum.inr h.1)
  | Sum.inr a => variablePart side (l.get a.1).1

/-- Ends that may be paired: in one part as in a graph, across with the `B` in the first part. -/
def crossedOk (side : G.Res → Bool) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool)
    (u v : GraphEnd V G τ l) : Prop :=
  if endPart side part u = endPart side part v then endOk u v
  else (endField (if endPart side part u then v else u)).isRight = true

/-- **A crossed pairing** of the ends. -/
def IsCrossedPairing (side : G.Res → Bool) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool)
    (p : GraphEnd V G τ l → GraphEnd V G τ l) : Prop :=
  IsEndPairing endField (crossedOk side part) p

/-- The pairs of residual coordinates of a pairing, the one of the second part first. -/
def crossedPairs (side : G.Res → Bool) (p : GraphEnd V G τ l → GraphEnd V G τ l) :
    List (Fin l.length × Fin l.length) :=
  (List.finRange l.length).filterMap fun a =>
    if h : CompositeIndex.block? (l.get a).1 = none then
      if variablePart side (l.get a).1 then
        (p (Sum.inr ⟨a, h⟩)).getRight?.map fun b => (a, b.1)
      else none
    else none

variable (V G τ l) in
/-- The form degrees and parameters of the factors and of the pairs. -/
def crossedData (side : G.Res → Bool) (p : GraphEnd V G τ l → GraphEnd V G τ l) :
    List (ℤ × Option (ℤ × ℕ)) :=
  (graphSlots V G τ l (pairingGraph p)).map (fun z => ((slotDegree (pairingGraph p) z : ℤ),
      (slotPosition (pairingGraph p) z).map fun a => (parameterDegree l (some a), a.1))) ++
    (crossedPairs side p).flatMap fun ab =>
      [((0 : ℤ), some (parameterDegree l (some ab.1), ab.1.1)),
        ((0 : ℤ), some (parameterDegree l (some ab.2), ab.2.1))]

variable (V G τ l) in
open Classical in
/-- **The integrand of a crossed pairing**: that of its graph on configurations in the given parts,
with the sign of the parameters of all variables. -/
def crossedIntegrand (bulk : Bool → Set M) (bdry : Bool → Set N) (side : G.Res → Bool)
    (part : Fin k ⊕ Fin (boundaryCount G l) → Bool) (p : GraphEnd V G τ l → GraphEnd V G τ l)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  if (∀ v, x v ∈ bulk (part (Sum.inl v))) ∧ ∀ b, y b ∈ bdry (part (Sum.inr b)) then
    (((sortingSign (actionOrder V G τ l (HalfEdge.rank (pairingGraph p))) *
        dataSign (k * (n + 1) + boundaryCount G l * n : ℕ) (crossedData V G τ l side p) :
          ℤˣ) : ℤ) : ℂ) *
      (wedgeValue ((graphFactors V G τ l (pairingGraph p) x y).map Prod.fst) w : ℂ)
  else 0

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

variable (V G τ l) in
/-- **The weight of a crossed pairing**: as for a graph, with `value` for each pair of residual
coordinates, which lowers the power of `ħ` by one. -/
def crossedWeight (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (bulk : Bool → Set M) (bdry : Bool → Set N) (side : G.Res → Bool)
    (value : (G.variables ι).Point → (G.variables ι).Point → ℂ)
    (part : Fin k ⊕ Fin (boundaryCount G l) → Bool)
    (p : GraphEnd V G τ l → GraphEnd V G τ l) : LaurentPolynomial ℂ :=
  hbarMonomial
    (Complex.I ^ k * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l (pairingGraph p) *
        ((crossedPairs side p).map fun ab => value (l.get ab.1) (l.get ab.2)).prod *
      configurationIntegral oM oN (crossedIntegrand V G τ l bulk bdry side part p))
    ((edgeCount V G τ l (pairingGraph p) : ℤ) - k - ∑ b, ((blockAt G l b).2.length : ℤ) -
      (crossedPairs side p).length)

variable (V G) in
open Classical in
/-- **The sum over the parts of the vertices and the crossed pairings.** -/
def crossedState (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (bulk : Bool → Set M) (bdry : Bool → Set N) (side : G.Res → Bool)
    (value : (G.variables ι).Point → (G.variables ι).Point → ℂ) :
    List (G.variables ι).Point → StateRing := fun l =>
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ •
    ∑ τ : Fin k → V.Monomial, ∑ part : Fin k ⊕ Fin (boundaryCount G l) → Bool,
      ∑ p ∈ Finset.univ.filter
          (fun p : GraphEnd V G τ l → GraphEnd V G τ l => IsCrossedPairing side part p),
        crossedWeight V G τ l oM oN bulk bdry side value part p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The quadratic functional of the values of pairs, symmetrised by the Koszul rule. -/
def crossedQuadratic (value : (G.variables ι).Point → (G.variables ι).Point → ℂ) :
    List (G.variables ι).Point → StateRing
  | [x, z] => PowerSeries.C (hbarMonomial (value x z +
      koszulSign ℂ ((G.variables ι).degree x.1) ((G.variables ι).degree z.1) * value z x) (-1))
  | _ => 0

end QuantisationTheory.BVBFV
