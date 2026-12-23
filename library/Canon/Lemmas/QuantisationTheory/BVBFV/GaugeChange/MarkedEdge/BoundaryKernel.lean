/-
The collapsing field of the boundary faces with a mark.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundarySign

/-!
# The kernel of the boundary faces with a mark

Each collapsed graph and each of its edges give, in the place of the composite fields of the
cluster, the composite field of the external word with the form of the face with `λ` on that edge,
with the constant of a collapse of degree zero.

## Main definitions

* `QuantisationTheory.BVBFV.markedScalar`: the constant of one collapsed graph with a mark.
* `QuantisationTheory.BVBFV.markedEntry`: what one collapsed graph with a mark gives.
* `QuantisationTheory.BVBFV.markedKernel`: the collapsing field.

## Main results

* `QuantisationTheory.BVBFV.coeff_collapseField_markedKernel`: its coefficients by collapses.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

/-- The constant of one collapsed graph with a mark, the sign of moving the variables to the front
apart. -/
def markedScalar (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    StateRing :=
  constantCoefficient
    (((k' + 1).factorial : ℂ)⁻¹ * (((markCollapseSign Q : ℤˣ) : ℤ) : ℂ) * Complex.I ^ (k' + 1) *
      (∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ S Q *
      (blockConstant n inA (externalWord V G τ S Q).length)⁻¹)
    ((internalEdgeCount V G τ S Q : ℤ) - ((k' : ℤ) + 1) -
      (∑ b, ((blockAt G S b).2.length : ℤ)) + (externalWord V G τ S Q).length)

/-- What one collapsed graph with `λ` on the edge with head `h` puts in the place of its
variables. -/
def markedEntry (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) {k' : ℕ}
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (h : HalfEdge V G τ S) :
    List (StateRing × List (G.variables ι).Point) :=
  (collapsedEntry G oN inA (externalWord V G τ S Q) _ (markedFaceForm lam Q h oN inA)).map
    fun c => (PowerSeries.X ^ (k' + 1) * (markedScalar V G inA τ S Q * c.1), c.2)

open Classical in
/-- **The kernel of the boundary faces with a mark**, for fewer than `K` bulk vertices. -/
def markedKernel (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)
    (S : List (G.variables ι).Point) : List (StateRing × List (G.variables ι).Point) :=
  [true, false].flatMap fun inA =>
    if IsOnPart G inA S then
      (List.range K).flatMap fun k' =>
        ((Finset.univ : Finset (Fin (k' + 1) → V.Monomial)).toList.flatMap fun τ =>
          ((Finset.univ.filter (IsCollapsedGraph V G τ S inA)).toList.flatMap fun Q =>
            ((Finset.univ.filter fun h => isInternalHead Q h = true).toList.flatMap fun h =>
              markedEntry V G lam oN inA τ S Q h)))
    else []

variable {V G}

open Classical in
/-- **The coefficients of the collapses with a mark.** -/
theorem coeff_collapseField_markedKernel (lam : P.PairForm q) (hn : n ≠ 0)
    (oN : Manifold.Orientation (𝓡 n) P.N) {j K : ℕ} (hjK : j ≤ K)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (collapseField (markedKernel V G lam oN K) F l) =
      ∑ k' ∈ Finset.range j, PowerSeries.coeff (j - (k' + 1))
        (∑ inA : Bool, ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
            ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
          (((sortingSign ((((List.finRange l.length).filter fun a => a ∈ A) ++
              (List.finRange l.length).filter fun a => a ∉ A).map (positionItem l)) : ℤˣ) : ℤ) :
                StateRing) *
            ∑ τ : Fin (k' + 1) → V.Monomial, ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ
                (((List.finRange l.length).filter fun a => a ∈ A).map l.get) inA),
              ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
                markedScalar V G inA τ _ Q *
                  collapsedValue G oN inA (externalWord V G τ _ Q) _ (markedFaceForm lam Q h oN inA)
                    F (((List.finRange l.length).filter fun a => a ∉ A).map l.get)) := by
  have hfield : collapseField (markedKernel V G lam oN K) F l =
      ∑ k' ∈ Finset.range K, PowerSeries.X ^ (k' + 1) * splitSum (fun S T => ∑ inA : Bool,
        if IsOnPart G inA S then
          ∑ τ : Fin (k' + 1) → V.Monomial,
            ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA),
              ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
                markedScalar V G inA τ S Q *
                  collapsedValue G oN inA (externalWord V G τ S Q) _ (markedFaceForm lam Q h oN inA)
                    F T
        else 0) l := by
    simp only [← splitSum_const_mul, splitSum_finset_sum]
    refine splitSum_congr fun S T _ => ?_
    simp only [markedKernel, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      listKernelValue_append, Fintype.sum_bool, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    all_goals
      split_ifs with h
      · rw [listKernelValue_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        refine Finset.sum_congr rfl fun k' _ => ?_
        simp only [listKernelValue_flatMap, Finset.sum_map_toList, Finset.mul_sum, markedEntry,
          listKernelValue_map_mul, collapsedValue_eq_listKernelValue G hn]
      · simp
  rw [hfield, map_sum]
  simp only [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k' => by simp; omega) fun k' _ => congrArg _ ?_
  rw [← sum_subsets_eq_splitSum]
  simp only [subsetTerm, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [← Finset.sum_filter, Finset.powerset_univ]
  exact Finset.sum_congr (Finset.filter_congr fun A _ => by simp [IsOnPart]) fun _ _ => rfl

end QuantisationTheory.BVBFV
