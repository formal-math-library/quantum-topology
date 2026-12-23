/-
The sign of a boundary face with a mark inside.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FaceIntegrand

/-!
# The total sign of a boundary face with a mark

The sign of a glued graph in the order of the outer factors and then the internal ones, times the
sign of the coordinates of the face and of moving the mark past the outer factors, is the sign of
a collapse of degree zero times that of the outer graph with the new boundary vertex.

## Main definitions

* `QuantisationTheory.BVBFV.markCollapseSign`: the sign of a collapse with a mark.

## Main results

* `QuantisationTheory.BVBFV.glueSign_mul_clusterOrder_mark`: **the total sign.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- The parities of the signs at a face with a mark, in the numbers and degrees of the two
groups. -/
theorem markSign_parity {n k' o mR mS ext q dFo dFi pR pS : ℤ}
    (hin : dFi = q + 1 + (k' * (n + 1) + mS * n))
    (hout : dFo + q = o * (n + 1) + (mR + 1) * n)
    (hR : Even (o * (n + 1) + mR * n + ext - (dFo + pR)))
    (hS : Even ((k' + 1) * (n + 1) + mS * n - ext - (dFi + pS))) :
    ((n + 1) * (o * (n + 1) + mR * n) + ((k' + 1) * (n + 1) + mS * n - ext) * ext +
        ((k' + 1 + o) * (n + 1) + (mS + mR) * n) * pR +
        ((k' + 1 + o) * (n + 1) + (mS + mR) * n) * pS + (dFo * pS + pR * pS) + dFo).negOnePow =
      ((k' * (n + 1) + mS * n) * ext + pS +
        (mR * n * n + (n - ext) * ext + (o * (n + 1) + (mR + 1) * n) * pR +
          (o * (n + 1) + (mR + 1) * n) * (n - ext - q) +
          (dFo * (n - ext - q) + pR * (n - ext - q)))).negOnePow := by
  obtain rfl : dFo = o * (n + 1) + (mR + 1) * n - q := by linarith
  subst hin
  have h2 : ∀ z : ℤ, Even z ↔ (z : ZMod 2) = 0 := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    norm_num
  rw [Int.negOnePow_eq_iff]
  rw [h2] at hR hS ⊢
  push_cast at hR hS ⊢
  generalize ((n : ℤ) : ZMod 2) = n₂ at *
  generalize ((k' : ℤ) : ZMod 2) = k₂ at *
  generalize ((o : ℤ) : ZMod 2) = o₂ at *
  generalize ((mR : ℤ) : ZMod 2) = r₂ at *
  generalize ((mS : ℤ) : ZMod 2) = s₂ at *
  generalize ((ext : ℤ) : ZMod 2) = e₂ at *
  generalize ((q : ℤ) : ZMod 2) = q₂ at *
  generalize ((pR : ℤ) : ZMod 2) = a₂ at *
  generalize ((pS : ℤ) : ZMod 2) = b₂ at *
  revert hR hS
  revert n₂ k₂ o₂ r₂ s₂ e₂ q₂ a₂ b₂
  decide

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k' : ℕ}

/-- The sign of a collapse with a mark, the sign of moving the variables to the front apart. -/
def markCollapseSign {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : ℤˣ :=
  (((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n) * externalTotal Q +
    ListSplit.parameterTotal S).negOnePow

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {o K : ℕ}
  (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The total sign of a boundary face with a mark.** -/
theorem glueSign_mul_clusterOrder_mark (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (x : Fin K → M) (y : Fin (boundaryCount G l) → N) {q : ℕ}
    (hin : L.innerTotal e Q = q + 1 + ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n))
    (hout : L.outerTotal e P' + q =
      (o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n) :
    L.glueSign e P' * sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) *
        (L.outerTotal e P').negOnePow =
      markCollapseSign Q * L.orderSign *
        (sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
            (collapsedRank V G _ S Q HalfEdge.position)) *
          dataSign 0 ((subgraphFactorSlots Q).map subgraphData)) *
        outerProductSign (externalFields Q) P' q := by
  obtain ⟨hO, hI⟩ := L.even_balance e P' hS hQ hP' hdeg x y
  have key := markSign_parity hin hout hO hI
  have hU := L.unitsSign_mul_clusterOrder e
  rw [ListSplit.glueSign, L.sortingSign_glueKey e hS hQ hP', L.dataSign_glueSlots e P' hS hP',
    dataSign_dim (configurationDimension n K (boundaryCount G l) : ℤ)
      ((outerFactorSlots (externalFields Q) P').map (outerData P')),
    dataSign_dim (configurationDimension n K (boundaryCount G l) : ℤ)
      ((subgraphFactorSlots Q).map subgraphData),
    degreeTotal_perm (dataItems_outer_perm hP'), dataItems_subgraph hS, outerProductSign,
    dataSign_append, shiftedOuterData]
  have hshift : dataSign ((o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n)
      (((outerFactorSlots (externalFields Q) P').map (outerData P')).map
        fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))) =
      (((o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n) *
        ListSplit.parameterTotal R).negOnePow *
        dataSign 0 ((outerFactorSlots (externalFields Q) P').map (outerData P')) := by
    rw [dataSign_map_key _ _ (fun a b h => Nat.add_lt_add_right h 1), dataSign_dim,
      degreeTotal_perm (dataItems_outer_perm hP')]
  have hsingle : ∀ (D p : ℤ), dataSign D [((q : ℤ), some (p, 0))] = (D * p).negOnePow := by
    intro D p
    simp [dataSign, dataItems, degreeTotal, crossParity]
  have hfst : ((((outerFactorSlots (externalFields Q) P').map (outerData P')).map
      fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))).map Prod.fst).sum = L.outerTotal e P' := by
    simp [ListSplit.outerTotal, Function.comp_def]
  have hd : dataItems (((outerFactorSlots (externalFields Q) P').map
      (outerData P')).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))) =
        (dataItems ((outerFactorSlots (externalFields Q) P').map (outerData P'))).map
          fun p => (p.1, p.2 + 1) := by
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  have hsnd : degreeTotal (dataItems [((q : ℤ), some ((n : ℤ) - externalTotal Q - q, 0))]) =
      (n : ℤ) - externalTotal Q - q := by
    simp [dataItems, degreeTotal]
  have hcross : crossParity (dataItems (((outerFactorSlots (externalFields Q) P').map
      (outerData P')).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))))
      (dataItems [((q : ℤ), some ((n : ℤ) - externalTotal Q - q, 0))]) =
      ListSplit.parameterTotal R * ((n : ℤ) - externalTotal Q - q) := by
    rw [crossParity_eq_mul, hsnd, hd, ListSplit.degreeTotal_map_key (fun i => i + 1),
      degreeTotal_perm (dataItems_outer_perm hP')]
    · intro a ha b hb
      rw [hd] at ha
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = ((n : ℤ) - externalTotal Q - q, 0) := by simpa [dataItems] using hb
      exact Nat.succ_pos _
  simp only [externalTotal_eq, hshift, hsingle, hfst, hcross, hsnd]
  have hD : (configurationDimension n K (boundaryCount G l) : ℤ) =
      ((k' : ℤ) + 1 + o) * ((n : ℤ) + 1) +
        ((boundaryCount G S : ℤ) + boundaryCount G R) * n := by
    rw [← ListSplit.bulk_count e, ← L.boundary_count]
    simp [configurationDimension]
  rw [hD] at *
  simp only [markCollapseSign, Int.negOnePow_add] at key ⊢
  rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by push_cast; ring]
  rw [← hU] at key
  refine Eq.trans ?_ ((congrArg (· * (sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
      (collapsedRank V G _ S Q HalfEdge.position)) * outerActionSign (externalFields Q) P' *
    dataSign 0 ((outerFactorSlots (externalFields Q) P').map (outerData P')) *
    dataSign 0 ((subgraphFactorSlots Q).map subgraphData) * L.orderSign)) key).trans ?_)
  all_goals
    simp only [ListSplit.parameterTotal]
    ac_rfl

end QuantisationTheory.BVBFV
