/-
The form of a boundary face with a mark inside.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitParameters
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryLimit

/-!
# The form of a boundary face with a mark on one internal edge

The internal factors with `λ` on one edge have one degree less than those of the face, and so has
the form of the face.  It carries the signs of the face and that of the degrees of the factors
before the mark.

## Main definitions

* `QuantisationTheory.BVBFV.headDegreeSum`: the degrees of the internal factors before an edge.
* `QuantisationTheory.BVBFV.markedFaceForm`: the form of the face with the mark.

## Main results

* `QuantisationTheory.BVBFV.faceIntegrandWith_markForms_eq_zero`: the integrand in other degrees.
* `QuantisationTheory.BVBFV.markedFaceForm_mem_sideForms`: the form is smooth on its part.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {S : List (G.variables ι).Point}

open Classical in
/-- The degrees of the internal factors before the edge with head `h`. -/
def headDegreeSum (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (h : HalfEdge V G τ S) : ℤ :=
  (((subgraphFactorSlots Q).takeWhile fun z => z ≠ Sum.inr h).map
    fun z => (subgraphData z).1).sum

/-- The form of the face of a collapsing subgraph with `λ` on the edge with head `h`, of one degree
less, with the signs of the face and of the factors before that edge. -/
def markedFaceForm (lam : P.PairForm q) (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S))
    (h : HalfEdge V G τ S) (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) :
    (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ Q - 1)]→L[ℝ] ℝ :=
  signValue (sortingSign (actionOrder V G τ S (collapsedRank V G τ S Q HalfEdge.position)) *
      dataSign 0 ((subgraphFactorSlots Q).map subgraphData) * (headDegreeSum Q h).negOnePow) •
    variedFaceForm (markForms lam h) Q oN inA (boundaryFaceDegree V G S τ Q - 1)

/-- It is smooth on its part. -/
theorem markedFaceForm_mem_sideForms (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hpart : IsClopen G.aPart) {lam : P.PairForm q}
    (hlam : IsSmoothOnTwoPoints P lam) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hQ : IsJoining V G τ S Q)
    (h : HalfEdge V G τ S) (oN : Manifold.Orientation (𝓡 n) P.N) :
    markedFaceForm lam Q h oN inA ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ)
      (boundaryFaceDegree V G S τ Q - 1) :=
  Submodule.smul_mem _ _ (variedFaceForm_mem_sideForms hincl
    (isSmoothOnTwoPoints_markForms heta hlam h) hS hQ oN hpart _)

/-- The internal places do not repeat. -/
theorem nodup_subgraphFactorSlots {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} :
    (subgraphFactorSlots Q).Nodup := by
  refine List.Nodup.append (List.Nodup.append ((List.nodup_finRange _).map
    (Sum.inl_injective.comp Sum.inl_injective)) ((List.nodup_finRange _).map
    (Sum.inl_injective.comp Sum.inr_injective)) ?_)
    ((nodup_insertionList.filter _).map Sum.inr_injective) ?_
  · intro z hz hz'
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hz'
    simp at hb
  · intro z hz hz'
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz'
    simp at hz

open Classical in
/-- The internal places around an edge. -/
theorem exists_split_subgraphFactorSlots {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}
    {h : HalfEdge V G τ S} (hh : isInternalHead Q h = true) :
    ∃ pre post, subgraphFactorSlots Q = pre ++ Sum.inr h :: post ∧ Sum.inr h ∉ pre ++ post ∧
      headDegreeSum Q h = (pre.map fun z => (subgraphData z).1).sum := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (inr_mem_subgraphFactorSlots.2 hh)
  have hnot : Sum.inr h ∉ pre ++ post :=
    (List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 (hsplit ▸ nodup_subgraphFactorSlots))).1
  refine ⟨pre, post, hsplit, hnot, ?_⟩
  rw [headDegreeSum, hsplit, List.takeWhile_append_of_pos fun z hz => by
    simpa using fun he : z = Sum.inr h => hnot (List.mem_append_left _ (he ▸ hz))]
  simp

/-- The degree of the internal product with a mark. -/
theorem degreeSum_internalFactorsWith_markForms (lam : P.PairForm q)
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hQ : IsJoining V G τ S Q)
    {h h' : HalfEdge V G τ S} (hh : isInternalHead Q h = true) (hg : Q h = some h')
    (x : Fin (k' + 1) → P.M) (y : Fin (boundaryCount G S) → P.N) :
    degreeSum ((internalFactorsWith (markForms lam h) Q x y).map Prod.fst) + n =
      internalDegree V G τ S Q + q := by
  classical
  obtain ⟨pre, post, hsplit, hnot, -⟩ := exists_split_subgraphFactorSlots hh
  rw [← degreeSum_internalFactors hQ x y, internalFactors_eq_map,
    internalFactorsWith_markForms lam hg, hsplit]
  have hmap : ∀ M' : List (GraphSlot V G τ S), Sum.inr h ∉ M' →
      ∀ b, M'.map (update (subgraphFactor Q x y) (Sum.inr h) b) =
        M'.map (subgraphFactor Q x y) := fun M' hM b =>
    List.map_congr_left fun z hz => update_of_ne (fun he => hM (by rwa [he] at hz)) _ _
  simp only [List.mem_append, not_or] at hnot
  simp only [List.map_append, List.map_cons, update_self, hmap _ hnot.1, hmap _ hnot.2,
    degreeSum_append, degreeSum]
  simp only [PointFactor.hom, PointFactor.degree, subgraphFactor, HalfEdge.edgeForm]
  omega

/-- In other degrees the integrand of the face with a mark vanishes. -/
theorem faceIntegrandWith_markForms_eq_zero {lam : P.PairForm q} (hq : q + 1 = n)
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hQ : IsJoining V G τ S Q)
    {h h' : HalfEdge V G τ S} (hh : isInternalHead Q h = true) (hg : Q h = some h') {r : ℕ}
    (hr : internalDegree V G τ S Q ≠ r + 1 + (k' * (n + 1) + boundaryCount G S * n)) (y : P.N)
    (v : Fin r → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) :
    faceIntegrandWith (markForms lam h) Q y v t u = 0 := by
  refine wedgeValue_of_degreeSum_ne ?_ _
  have he := degreeSum_internalFactorsWith_markForms lam hQ hh hg
    (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2
  rw [← degreeSum_map_comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S)) _
    (collapseDeriv G y t ((0 : EuclideanSpace ℝ (Fin n)), u)), List.map_map] at he
  intro hd
  change degreeSum (List.map (fun f : Factor n (k' + 1) (boundaryCount G S) S.length =>
    (f.1.comp (collapseDeriv G y t ((0 : EuclideanSpace ℝ (Fin n)), u)))) _) = _ at hd
  rw [show ((fun x => HomForm.comp x (collapseDeriv G y t ((0 : EuclideanSpace ℝ (Fin n)), u))) ∘
    Prod.fst) = fun f : Factor n (k' + 1) (boundaryCount G S) S.length =>
      f.1.comp (collapseDeriv G y t ((0 : EuclideanSpace ℝ (Fin n)), u)) from rfl] at he
  rw [hd] at he
  omega

/-- There the form of the face with a mark is zero. -/
theorem variedFaceForm_markForms_eq_zero (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) {lam : P.PairForm q} (hlam : IsSmoothOnTwoPoints P lam)
    (hq : q + 1 = n) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hQ : IsJoining V G τ S Q)
    {h h' : HalfEdge V G τ S} (hh : isInternalHead Q h = true) (hg : Q h = some h') {r : ℕ}
    (hr : internalDegree V G τ S Q ≠ r + 1 + (k' * (n + 1) + boundaryCount G S * n))
    (oN : Manifold.Orientation (𝓡 n) P.N) (y : P.N) :
    variedFaceForm (markForms lam h) Q oN inA r y = 0 := by
  by_cases hy : y ∈ bif inA then G.aPart else G.aPartᶜ
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (variedFaceForm_apply hincl (isSmoothOnTwoPoints_markForms heta hlam h) hS hQ oN hy
      v).trans ?_
    refine mul_eq_zero_of_right _ ?_
    refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun u => ?_)
    refine Tendsto.limUnder_eq ((tendsto_const_nhds (x := (0 : ℝ))).congr fun t => ?_)
    exact (faceIntegrandWith_markForms_eq_zero hq hQ hh hg hr y v t u).symm
  · exact if_neg hy

end QuantisationTheory.BVBFV
