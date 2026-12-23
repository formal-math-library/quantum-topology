/-
The faces with a mark: at the boundary and inside.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundarySum
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Variation

/-!
# The faces with a mark, by type

The strata with the mark are clusters at the boundary, whose faces are the collapse of degree zero
applied to the state, and clusters of bulk vertices alone.

## Main definitions

* `QuantisationTheory.BVBFV.markedInteriorSum`: the faces inside with the mark.

## Main results

* `QuantisationTheory.BVBFV.markedFaceSum_eq`: the faces with the mark are the two parts.
* `QuantisationTheory.BVBFV.markedFaceSum_eq_collapse`: **the faces with the mark are the collapse
  on the state and the faces inside.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {lam : P.PairForm q}

open Classical in
/-- The faces of clusters of bulk vertices alone with the mark, with the constants of the
graphs. -/
def markedInteriorSum (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) (lam : P.PairForm q)
    (K : ℕ) (l : List (G.variables ι).Point) : LaurentPolynomial ℂ :=
  (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ,
        ∑ T ∈ (Finset.univ : Finset (InteriorStratum K)).filter
          (fun T => (Sum.inr T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inr T)) (graphExponent Γ)

/-- The faces with the mark are those at the boundary and those inside. -/
theorem markedFaceSum_eq (K : ℕ) (l : List (G.variables ι).Point) :
    markedFaceSum V G lam K l =
      markedBoundarySum V G lam K l + markedInteriorSum V G lam K l := by
  classical
  rw [markedFaceSum, markedBoundarySum, markedInteriorSum, ← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  have hsum : ∀ i, ∑ T ∈ markStrata Γ i, markedFaceValue lam Γ i T =
      ∑ T ∈ (markStrata Γ i).toLeft, markedFaceValue lam Γ i (Sum.inl T) +
        ∑ T ∈ (markStrata Γ i).toRight, markedFaceValue lam Γ i (Sum.inr T) := fun i => by
    rw [← Finset.sum_disjSum, Finset.toLeft_disjSum_toRight]
  rw [hbarMonomial, hbarMonomial, hbarMonomial, ← add_mul, ← map_add, ← mul_add,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hsum i]
  refine congrArg₂ (· * ·) (congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))) rfl
  exact congrArg₂ (· + ·) (Finset.sum_congr (Finset.ext fun T => by simp) fun _ _ => rfl)
    (Finset.sum_congr (Finset.ext fun T => by simp) fun _ _ => rfl)

/-- **The faces with the mark are the collapse on the state and the faces inside.** -/
theorem markedFaceSum_eq_collapse (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G) {K N : ℕ} (hKN : K ≤ N)
    (l : List (G.variables ι).Point) :
    markedFaceSum V G lam K l =
      PowerSeries.coeff K (collapseField (markedKernel V G lam P.boundaryOrientation N)
        (feynmanState V G P.orientation P.boundaryOrientation) l) +
      markedInteriorSum V G lam K l := by
  rw [markedFaceSum_eq, markedBoundarySum_eq hlam hq hG hB hKN]

end QuantisationTheory.BVBFV
