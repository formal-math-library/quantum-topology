/-
The faces in the bulk, added up over the graphs that collapse to the same vertex.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace

/-!
# Faces in the bulk at a place

A collapse in the bulk leaves a vertex with the fields on the leaves of the graph.  The contribution
of a place `x` is the sum over all graphs with the same leaves and the same numbers of vertices and
edges: this is what the proof of the master equation sees of the faces.

## Main definitions

* `RefinedNotions.facesTotal`: the sum over the graphs with given leaves and number of edges.

## Main results

* `RefinedNotions.hiddenFaceTotal_succ_eq_zero_iff`: the total over all numbers of edges.
* `RefinedNotions.sum_bulkFace_eq_zero_iff`: the faces in terms of the plain data.
* `RefinedNotions.hiddenFaceTotal_iff_sum_bulkFace`,
  `RefinedNotions.twoVertexFacesVanish_iff_sum_bulkFace`: **the assumptions of the master equation.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace RefinedNotions

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [DecidableEq ι] {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {j : ℕ}

variable (V G j) in
/-- The faces of `j + 2` vertices with `N` edges and the leaves `w`. -/
def facesTotal (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) : ℝ :=
  ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) N,
    ∑ place : Fin w.length → Fin (j + 2), collapsedGraphTotal V G j (curry E) w place x v

open Classical in
/-- The sum over the graphs as one over the joinings. -/
theorem facesTotal_eq (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) :
    facesTotal V G j w x v N = ∑ τ : Fin (j + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
        ∑ σ : {h // Q h = none} → Fin w.length,
          if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
            if internalEdgeCount V G τ [] Q = N then
              ((sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q fun h =>
                if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤ) : ℝ) *
                hiddenFaceIntegral V G τ Q x v
            else 0
          else 0 := by
  simp only [facesTotal, collapsedGraphTotal]
  rw [← Finset.sum_product', Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q
  swap
  · simp only [hQ, false_and, if_false, Finset.sum_const_zero]
  have hcount : internalEdgeCount V G τ [] Q = ∑ c, uncurry (edgeMatrix Q) c :=
    (internalEdgeCount_eq_sum hQ).trans (Fintype.sum_prod_type (uncurry (edgeMatrix Q))).symm
  have hiff : ∀ c : Fin (j + 2) × Fin (j + 2) → ℕ,
      (∀ u u', edgeMatrix Q u u' = curry c u u') ↔ c = uncurry (edgeMatrix Q) := fun c => by
    constructor
    · exact fun h => funext fun u => (h u.1 u.2).symm
    · rintro rfl u u'
      rfl
  simp only [edgeMatrix] at hiff
  rw [if_pos hQ, Finset.sum_product]
  simp only [hQ, true_and, hiff]
  by_cases hN : internalEdgeCount V G τ [] Q = N
  swap
  · simp only [hN, if_false, ite_self, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun p _ => if_neg ?_
    rintro rfl
    exact hN (hcount.trans (Finset.mem_piAntidiag.1 hc).1)
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_piAntidiag.2
    ⟨hcount.symm.trans hN, fun i _ => Finset.mem_univ i⟩)
    fun c _ hc => Finset.sum_eq_zero fun p _ => if_neg hc]
  simp only [if_true, hN]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : Function.Bijective σ ∧ ∀ g, w.get (σ g) = g.1.field
  swap
  · rw [if_neg hσ]
    exact Finset.sum_eq_zero fun p _ => if_neg fun he => hσ ⟨he.1, he.2.1⟩
  rw [if_pos hσ, Finset.sum_eq_single_of_mem
    (fun b => collapseVertex V G ((Equiv.ofBijective σ hσ.1).symm b).1) (Finset.mem_univ _)
    fun p _ hp => if_neg fun he => hp (funext fun b => (congrArg p
        ((Equiv.ofBijective σ hσ.1).apply_symm_apply b).symm).trans (he.2.2 _))]
  rw [if_pos ⟨hσ.1, hσ.2, fun g => congrArg (collapseVertex V G ·.1)
      ((Equiv.ofBijective σ hσ.1).symm_apply_apply g)⟩]

/-- Two vertices with `N` edges. -/
theorem facesTotal_zero (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) :
    facesTotal V G 0 w x v N = FurtherTheorems.BVBFVGluing.edgesTotal V G w x v N :=
  (facesTotal_eq w x v N).trans (FurtherTheorems.BVBFVGluing.edgesTotal_eq w x v N).symm

/-- The coefficients of the total of more than two vertices. -/
theorem coeff_hiddenFaceTotal_succ (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) :
    (hiddenFaceTotal V G (j + 1) w x v).coeff N =
      ((-1) ^ (n + 1) * Complex.I) ^ N * (facesTotal V G (j + 1) w x v N : ℂ) := by
  classical
  rw [facesTotal_eq, hiddenFaceTotal]
  simp only [Nat.le_add_left 1 j, true_or, and_true, Complex.ofReal_sum, Finset.mul_sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hσ hN
  · rw [coeff_hbarMonomial, if_pos (by rw [hN]), hN]
    push_cast
    ring
  · rw [coeff_hbarMonomial, if_neg fun h => hN (by exact_mod_cast h.symm)]
    simp
  · simp

/-- The total of more than two vertices vanishes if that of each number of edges does. -/
theorem hiddenFaceTotal_succ_eq_zero_iff (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceTotal V G (j + 1) w x v = 0 ↔ ∀ N, facesTotal V G (j + 1) w x v N = 0 := by
  classical
  constructor
  · intro h N
    have h1 := coeff_hiddenFaceTotal_succ (V := V) (G := G) (j := j) w x v N
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
    exact Complex.ofReal_eq_zero.1 (h1.resolve_left (pow_ne_zero _
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) Complex.I_ne_zero)))
  · intro h
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun e => ?_)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [coeff_hiddenFaceTotal_succ, h N]
      simp
    · rw [hiddenFaceTotal]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ =>
        Finset.sum_eq_zero fun σ _ => ?_
      split_ifs
      · exact (coeff_hbarMonomial _ _ _).trans (if_neg (by omega))
      · rfl

variable [Fintype ι] (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W : ResidualSpace P)

variable (j) in
/-- The faces in the bulk at every place in terms of the plain data. -/
theorem sum_bulkFace_eq_zero_iff :
    (∀ (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ E ∈ Finset.piAntidiag Finset.univ e, ∑ place,
        W.bulkFace V (j := j) (curry E) w place x v = 0) ↔
    ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (e : ℕ),
        facesTotal V.toInteraction W.gaugeData j w x v e = 0 := by
  have hsum : ∀ (e : ℕ) (w : List (ι ⊕ ι)) {x : P.M}, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ E ∈ Finset.piAntidiag Finset.univ e, ∑ place,
        W.bulkFace V (j := j) (curry E) w place x v =
      chartSign P x ^ (j + 1) * facesTotal V.toInteraction W.gaugeData j w x v e := by
    intro e w x hx q v
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    refine Finset.sum_congr rfl fun p _ => Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    exact Finset.sum_congr rfl fun place _ => W.bulkFace_eq_collapsedGraphTotal V _ w place hx v
  constructor
  · exact fun h w x hx q v e => (mul_eq_zero.1 ((hsum e w hx v).symm.trans
      (h e w x q v))).resolve_left (pow_ne_zero _ (ResidualSpace.chartSign_ne_zero x))
  · intro h e w x q v
    by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
    · exact (hsum e w hx v).trans (mul_eq_zero_of_right _ (h w x hx q v e))
    · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun place _ =>
        W.bulkFace_of_not_isInteriorPoint V _ w place hx v

variable (j) in
/-- **More than two vertices**: their faces cancel at every place if and only if their total with
all numbers of edges vanishes. -/
theorem hiddenFaceTotal_iff_sum_bulkFace :
    (∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        hiddenFaceTotal V.toInteraction W.gaugeData (j + 1) w x v = 0) ↔
    ∀ (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ E ∈ Finset.piAntidiag Finset.univ e, ∑ place,
        W.bulkFace V (j := j + 1) (curry E) w place x v = 0 := by
  simp only [sum_bulkFace_eq_zero_iff, hiddenFaceTotal_succ_eq_zero_iff]

/-- **Two vertices**: their faces cancel if and only if they do at every place. -/
theorem twoVertexFacesVanish_iff_sum_bulkFace :
    TwoVertexFacesVanish V.toInteraction W.gaugeData ↔
    ∀ (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ E ∈ Finset.piAntidiag Finset.univ e, ∑ place,
        W.bulkFace V (j := 0) (curry E) w place x v = 0 := by
  simp only [sum_bulkFace_eq_zero_iff, facesTotal_zero, TwoVertexFacesVanish,
    FurtherTheorems.BVBFVGluing.twoVertexFaceTotal_eq_zero_iff]

end RefinedNotions

end
