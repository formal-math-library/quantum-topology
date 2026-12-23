/-
Hidden faces of constant coefficients as sums of values of lists of edges.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit

/-!
# Hidden faces as sums over joinings

For an interaction with constant coefficients the contribution of a subgraph that collapses at an
interior point depends on the list of its edges alone, up to the constants of its vertices.  So the
contributions of all subgraphs on a number of vertices with given external fields are a sum over
joinings with a function of lists of edges.

## Main definitions

* `StatementNotions.BVBFV.joiningSum`: the sum over joinings of a function of the lists of edges.
* `StatementNotions.BVBFV.edgesValue`: the fibre integral of a list of edges.

## Main results

* `StatementNotions.BVBFV.hiddenFaceIntegral_eq_edgesValue`: the fibre integral of one joining.
* `StatementNotions.BVBFV.hiddenFaceTotal_eq_joiningSum`: **the hidden faces.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n j q : ℕ} {P : PolarisedManifold n} {ι : Type}

section Sum

variable (V : Interaction n P.M ι) (G : GaugeData n P.M P.N)

open Classical in
/-- The sum, over the subgraphs on `j + 2` bulk vertices that leave external fields of the word
`w`, of their weights, the constants `c` of their vertices and the value `F` of the list of their
edges. -/
def joiningSum (c : V.Monomial → ℝ) (j : ℕ) (w : List (ι ⊕ ι))
    (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ) : LaurentPolynomial ℂ :=
  ∑ τ : Fin (j + 2) → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
      ∑ σ : {h // Q h = none} → Fin w.length,
        if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
              (((sortingSign (actionOrder V G τ []
                (collapsedRank V G τ [] Q fun h =>
                  if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              ((((List.finRange (j + 2)).map fun v => c (τ v)).prod * F (joinEdges τ Q) : ℝ) : ℂ))
            (internalEdgeCount V G τ [] Q)
        else 0

end Sum

/-- The integral over the relative positions of the product of the limit forms `α` of a list of
edges, evaluated on the base vectors `v`. -/
def edgesValue
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (es : List (Fin (j + 2) × Fin (j + 2))) : ℝ :=
  (∫ u in interiorDomain 1, interiorFaceValue α 1 es v u) -
    ∫ u in interiorDomain (-1), interiorFaceValue α (-1) es v u

variable {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

/-- **The fibre integral of constant coefficients** is their product times the integral of the limit
forms of the edges. -/
theorem hiddenFaceIntegral_eq_edgesValue {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    {x : P.M} {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsClusterEdgeLimit G.eta x α) {τ : Fin (j + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ Q x v =
      ((List.finRange (j + 2)).map fun w => c (τ w)).prod * edgesValue α v (joinEdges τ Q) := by
  have hmeas : ∀ ε : ℝ, MeasurableSet (interiorDomain (n := n) (j := j) ε) := fun ε =>
    (isOpen_interiorSliceDomain ε).measurableSet
  have hlimit : ∀ ε : ℝ,
      EqOn (fun u => limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q x ε v t u)
        (fun u => ((List.finRange (j + 2)).map fun w => c (τ w)).prod *
          interiorFaceValue α ε (joinEdges τ Q) v u) (interiorDomain ε) := fun ε u hu =>
    limUnder_hiddenFaceIntegrand hc hQ hu (fun a b hab => hα j ε u a b hab) v
  rw [hiddenFaceIntegral, setIntegral_congr_fun (hmeas 1) (hlimit 1),
    setIntegral_congr_fun (hmeas (-1)) (hlimit (-1)), integral_const_mul, integral_const_mul,
    ← mul_sub, edgesValue]

/-- **The hidden faces of constant coefficients** on three or more vertices. -/
theorem hiddenFaceTotal_eq_joiningSum [Fintype ι] [DecidableEq ι] {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    {x : P.M} {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsClusterEdgeLimit G.eta x α) (hj : 1 ≤ j) (w : List (ι ⊕ ι))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceTotal V G j w x v = joiningSum V G c j w (edgesValue α v) := by
  classical
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr ?_ fun Q hQ =>
    Finset.sum_congr rfl fun σ _ => ?_
  · exact Finset.filter_congr fun Q _ => and_iff_left (Or.inl hj)
  rw [hiddenFaceIntegral_eq_edgesValue hc hα (Finset.mem_filter.1 hQ).2 v]
  by_cases h : Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

end StatementNotions.BVBFV

end
