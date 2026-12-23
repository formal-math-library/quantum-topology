/-
The form of a boundary face at a point depends only on the fields near that point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.KernelTransport
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Boundary faces are local

Changing the forms of the composite fields of a collapsing subgraph, without changing their kinds,
carries the subgraphs to those of the new fields, with the same words and constants.  The form of
a face at a point is unchanged if the new fields agree with the old ones near the point, and it is
zero there if one of the fields vanishes near the point.

## Main definitions

* `QuantisationTheory.BVBFV.Union.fieldRelabelJoins`: the correspondence of subgraphs.

## Main results

* `QuantisationTheory.BVBFV.Union.faceForm_congr_nhds`
* `QuantisationTheory.BVBFV.Union.faceForm_eq_zero_nhds`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter MeasureTheory
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The wedge product of a list with a zero member is zero. -/
theorem wedgeValue_eq_zero_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : List (HomForm E)} {a : HomForm E} (ha : a ∈ L) (h0 : a.2 = 0) {m : ℕ} (w : Fin m → E) :
    wedgeValue L w = 0 := by
  have key : wedgeList L = 0 := by
    induction L with
    | nil => simp at ha
    | cons b L ih =>
      rcases List.mem_cons.1 ha with rfl | h
      · have e := Manifold.WedgeAlgebra.wedgeAt_smul_left (0 : ℝ) a.2 (wedgeList L)
        rw [zero_smul, zero_smul] at e
        show Manifold.wedgeAt a.2 (wedgeList L) = 0
        rw [h0]
        exact e
      · have e := Manifold.WedgeAlgebra.wedgeAt_smul_right (0 : ℝ) b.2 (wedgeList L)
        rw [zero_smul, zero_smul] at e
        show Manifold.wedgeAt b.2 (wedgeList L) = 0
        rw [ih h]
        exact e
  unfold wedgeValue
  split_ifs <;> simp [key]

/-- The form of a variable at a point, zero for a residual one. -/
def fieldAt (x : (G.variables ι).Point) (y : N) : HomForm (EuclideanSpace ℝ (Fin n)) :=
  boundaryForm (G := G) (l := [x]) 0 y

variable (φ : (G.variables ι).Point → (G.variables ι).Point) (hφ : ∀ x, (φ x).1 = x.1)
  (S : List (G.variables ι).Point)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hφ in
/-- Changed fields stand at the same boundary positions. -/
theorem boundaryPositions_map :
    boundaryPositions G (S.map φ) =
      (boundaryPositions G S).map (Fin.cast (List.length_map φ).symm) := by
  have e : List.finRange (S.map φ).length =
      (List.finRange S.length).map (Fin.cast (List.length_map φ).symm) := by
    apply List.ext_getElem <;> simp
  simp only [boundaryPositions, e, List.filter_map]
  exact congrArg _ (List.filter_congr fun a _ => by simp [hφ])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hφ in
/-- Changed fields have the same words. -/
theorem block_map (a : Fin S.length) :
    CompositeIndex.block? ((S.map φ).get (Fin.cast (List.length_map φ).symm a)).1 =
      CompositeIndex.block? (S.get a).1 := by
  simp [hφ]

variable {k : ℕ} (τ : Fin k → V.Monomial)

variable (V) in
/-- The correspondence of the insertions. -/
abbrev fieldRelabel : HalfEdge V G τ S ≃ HalfEdge V G τ (S.map φ) :=
  relabel V (boundaryPositions_map φ hφ S) (block_map φ hφ S) τ

variable (V) in
/-- The correspondence of subgraphs. -/
def fieldRelabelJoins :
    (HalfEdge V G τ S → Option (HalfEdge V G τ S)) ≃
      (HalfEdge V G τ (S.map φ) → Option (HalfEdge V G τ (S.map φ))) :=
  Equiv.arrowCongr (fieldRelabel V φ hφ S τ) (Equiv.optionCongr (fieldRelabel V φ hφ S τ))

variable {τ} (P : HalfEdge V G τ S → Option (HalfEdge V G τ S))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The corresponding subgraph on a corresponding insertion. -/
theorem fieldRelabelJoins_apply (h : HalfEdge V G τ S) :
    fieldRelabelJoins V φ hφ S τ P (fieldRelabel V φ hφ S τ h) =
      (P h).map (fieldRelabel V φ hφ S τ) := by
  simp [fieldRelabelJoins]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Collapsing subgraphs correspond. -/
theorem isCollapsedGraph_relabel (inA : Bool) :
    IsCollapsedGraph V G τ (S.map φ) inA (fieldRelabelJoins V φ hφ S τ P) ↔
      IsCollapsedGraph V G τ S inA P := by
  simp only [IsCollapsedGraph, IsJoining, (fieldRelabel V φ hφ S τ).surjective.forall,
    fieldRelabelJoins_apply, fieldRelabel, canJoin_relabel, Option.map_eq_some_iff,
    Option.map_eq_none_iff, field_relabel,
    (relabel V (boundaryPositions_map φ hφ S) (block_map φ hφ S) τ).injective.eq_iff,
    exists_eq_right]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external insertions correspond in order. -/
theorem externalInsertions_relabel :
    externalInsertions V G τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) =
      (externalInsertions V G τ S P).map (fieldRelabel V φ hφ S τ) := by
  simp [externalInsertions, insertionList_relabel (boundaryPositions_map φ hφ S) (block_map φ hφ S),
    List.filter_map, Function.comp_def, fieldRelabelJoins_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external words agree. -/
theorem externalWord_relabel :
    externalWord V G τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) = externalWord V G τ S P := by
  simp [externalWord, externalInsertions_relabel, field_relabel, Function.comp_def]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of internal edges agree. -/
theorem internalEdgeCount_relabel :
    internalEdgeCount V G τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) =
      internalEdgeCount V G τ S P := by
  unfold internalEdgeCount
  congr 1
  refine (Finset.card_equiv (fieldRelabel V φ hφ S τ) fun h => ?_).symm
  simp [fieldRelabelJoins_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hφ in
/-- The numbers of letters agree. -/
theorem sum_wordLength_map :
    ∑ b, (blockAt G (S.map φ) b).2.length = ∑ b, (blockAt G S b).2.length :=
  (Fintype.sum_equiv (finCongr (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm) _ _
    fun b => by
      rw [finCongr_apply, blockAt_relabel (boundaryPositions_map φ hφ S) (block_map φ hφ S)]).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hφ in
/-- A changed field at a vertex. -/
theorem get_boundaryPositions_map (b : Fin (boundaryCount G S)) :
    (S.map φ).get ((boundaryPositions G (S.map φ)).get
        (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b)) =
      φ (S.get ((boundaryPositions G S).get b)) := by
  rw [boundaryPositions_get_relabel (boundaryPositions_map φ hφ S) b]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the internal products agree. -/
theorem internalDegree_relabel :
    internalDegree V G τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) =
      internalDegree V G τ S P := by
  unfold internalDegree
  rw [internalEdgeCount_relabel]
  congr 2
  refine (Fintype.sum_equiv (finCongr (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm)
    _ _ fun b => ?_).symm
  refine Eq.symm ?_
  exact congrArg (fun i : (G.variables ι).Index => (i.elim (fun _ => 0) fun c => c.2.2 : ℕ))
    ((congrArg Sigma.fst (get_boundaryPositions_map φ hφ S b)).trans (hφ _))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action of corresponding subgraphs agree. -/
theorem actionOrder_collapsedRank_relabel :
    actionOrder V G τ (S.map φ)
        (collapsedRank V G τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) HalfEdge.position) =
      actionOrder V G τ S (collapsedRank V G τ S P HalfEdge.position) := by
  rw [actionOrder_relabel (boundaryPositions_map φ hφ S) (block_map φ hφ S)]
  refine congrArg _ (funext fun h => ?_)
  simp only [Function.comp_apply, collapsedRank,
    show relabel V (boundaryPositions_map φ hφ S) (block_map φ hφ S) τ h =
      fieldRelabel V φ hφ S τ h from rfl, fieldRelabelJoins_apply,
    boundaryCount_relabel (boundaryPositions_map φ hφ S), sum_wordLength_map φ hφ S]
  rw [show (fieldRelabel V φ hφ S τ h).field = h.field from field_relabel _ _ h]
  rcases hh : P h with _ | u
  · simp [position_relabel]
  · rcases h.field <;> simp [position_relabel]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The internal factors correspond where the changed fields have the old values. -/
theorem internalFactors_relabel (x : Fin k → M) (y : Fin (boundaryCount G (S.map φ)) → N)
    (hy : ∀ b : Fin (boundaryCount G S),
      fieldAt (φ (S.get ((boundaryPositions G S).get b)))
          (y (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b)) =
        fieldAt (S.get ((boundaryPositions G S).get b))
          (y (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b))) :
    internalFactors V G τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) x y =
      (internalFactors V G τ S P x
        (y ∘ Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm)).map fun f =>
        (f.1.comp (configurationCast n k (boundaryCount_relabel (boundaryPositions_map φ hφ S))),
          f.2.map (Fin.cast (List.length_map φ).symm)) := by
  have hfin : List.finRange (boundaryCount G (S.map φ)) =
      (List.finRange (boundaryCount G S)).map
        (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_relabel (boundaryPositions_map φ hφ S)]
  simp only [internalFactors, vertexFactors, List.map_append, List.map_map, hfin,
    insertionList_relabel (boundaryPositions_map φ hφ S) (block_map φ hφ S), List.filterMap_map,
    List.map_filterMap]
  refine congrArg₂ (fun a b => a ++ b) (congrArg₂ (fun a b => a ++ b)
    (List.map_congr_left fun v _ => rfl) ((List.map_map ..).trans
      ((List.map_congr_left fun b _ => ?_).trans (List.map_map ..).symm)))
    (List.filterMap_congr fun h _ => ?_)
  · refine Prod.ext ?_ (congrArg some
      (boundaryPositions_get_relabel (boundaryPositions_map φ hφ S) b))
    have e : boundaryForm (G := G) ((boundaryPositions G (S.map φ)).get
          (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b))
          (y (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b)) =
        boundaryForm (G := G) ((boundaryPositions G S).get b)
          (y (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b)) :=
      ((congrArg (fun z => fieldAt z _) (get_boundaryPositions_map φ hφ S b)).trans (hy b))
    exact (congrArg (fun a => HomForm.comp a
      ((ContinuousLinearMap.proj
          (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm b)).comp
        (ContinuousLinearMap.snd ℝ (Fin k → EuclideanSpace ℝ (Fin (n + 1)))
          (Fin (boundaryCount G (S.map φ)) → EuclideanSpace ℝ (Fin n))))) e).trans rfl
  · simp only [Function.comp_apply,
      show relabel V (boundaryPositions_map φ hφ S) (block_map φ hφ S) τ h =
        fieldRelabel V φ hφ S τ h from rfl, fieldRelabelJoins_apply]
    rw [show (fieldRelabel V φ hφ S τ h).field = h.field from field_relabel _ _ h]
    rcases P h with _ | u
    · rfl
    · rcases h.field with i | i
      · rcases h with g | g <;> rcases u with g' | g' <;> rfl
      · rfl

section Face

variable {k' : ℕ} {τ' : Fin (k' + 1) → V.Monomial}
  (P' : HalfEdge V G τ' S → Option (HalfEdge V G τ' S)) (oN : Manifold.Orientation (𝓡 n) N)
  (inA : Bool)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of corresponding faces agree. -/
theorem boundaryFaceDegree_relabel :
    boundaryFaceDegree V G (S.map φ) τ' (fieldRelabelJoins V φ hφ S τ' P') =
      boundaryFaceDegree V G S τ' P' := by
  simp only [boundaryFaceDegree, internalDegree_relabel,
    boundaryCount_relabel (boundaryPositions_map φ hφ S)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The Koszul signs of the internal parameters agree. -/
theorem internalParity_relabel (y : N) :
    internalParity V G (S.map φ) τ' (fieldRelabelJoins V φ hφ S τ' P') y =
      internalParity V G S τ' P' y := by
  simp only [internalParity, parameterSign_eq_dataSign, internalFactors, vertexFactors,
    List.map_append, List.map_map, insertionList_relabel (boundaryPositions_map φ hφ S)
      (block_map φ hφ S), List.filterMap_map, List.map_filterMap]
  have hfin : List.finRange (boundaryCount G (S.map φ)) =
      (List.finRange (boundaryCount G S)).map
        (Fin.cast (boundaryCount_relabel (boundaryPositions_map φ hφ S)).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_relabel (boundaryPositions_map φ hφ S)]
  refine congrArg _ (congrArg₂ (fun a b => a ++ b) (congrArg₂ (fun a b => a ++ b)
    (List.map_congr_left fun v _ => rfl) ?_) (List.filterMap_congr fun h _ => ?_))
  · refine (congrArg (List.map _) (congrArg (List.map _) hfin)).trans ?_
    refine (List.map_map ..).trans ((List.map_map ..).trans ?_)
    refine Eq.trans ?_ (List.map_map ..).symm
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply]
    refine Prod.ext ?_ ?_
    · have h1 : ∀ x : (G.variables ι).Point,
          (fieldAt x y).1 = x.1.elim (fun _ => 0) fun c => c.2.2 := fun x => by
        rcases x with ⟨⟨_, _, r⟩ | ⟨_, _, q⟩, α⟩ <;> rfl
      show ((fieldAt ((S.map φ).get _) y).1 : ℤ) = ((fieldAt (S.get _) y).1 : ℤ)
      refine congrArg Nat.cast ((h1 _).trans (Eq.trans ?_ (h1 _).symm))
      exact congrArg (fun i : (G.variables ι).Index => (i.elim (fun _ => 0) fun c => c.2.2 : ℕ))
        ((congrArg Sigma.fst (get_boundaryPositions_map φ hφ S b)).trans (hφ _))
    · refine congrArg some (Prod.ext ?_ ?_)
      · exact congrArg (G.variables ι).degree
          ((congrArg Sigma.fst (get_boundaryPositions_map φ hφ S b)).trans (hφ _))
      · exact (congrArg Fin.val
          (boundaryPositions_get_relabel (boundaryPositions_map φ hφ S) b)).trans rfl
  · simp only [Function.comp_apply,
      show relabel V (boundaryPositions_map φ hφ S) (block_map φ hφ S) τ' h =
        fieldRelabel V φ hφ S τ' h from rfl, fieldRelabelJoins_apply]
    rw [show (fieldRelabel V φ hφ S τ' h).field = h.field from field_relabel _ _ h]
    rcases P' h with _ | u
    · rfl
    · rcases h.field with i | i
      · rcases h with g | g <;> rcases u with g' | g' <;> rfl
      · rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- The base of a collapse tends to its point. -/
theorem tendsto_collapseBase (y : N) (v : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ => collapseBase y (0 + t • v)) (𝓝[>] 0) (𝓝 y) := by
  have h1 : Tendsto (fun t : ℝ => extChartAt (𝓡 n) y y + (0 + t • v)) (𝓝[>] 0)
      (𝓝 (extChartAt (𝓡 n) y y)) := by
    have : Continuous fun t : ℝ => extChartAt (𝓡 n) y y + (0 + t • v) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [collapseBase, Function.comp_def] using (continuousAt_extChartAt_symm y).tendsto.comp h1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The points of a collapse tend to its point. -/
theorem eventually_collapsePoints (y : N) {m : ℕ} (u : ConfigurationVector n k' m) {p : N → Prop}
    (hp : ∀ᶠ z in 𝓝 y, p z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b, p ((collapsePoints G y t (0, u)).2 b) :=
  eventually_all.2 fun b => (tendsto_collapseBase y (u.2 b)).eventually hp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The form of a face is local**: fields with the same kinds and the same values near a point
give the same form there. -/
theorem faceForm_congr_nhds (y : N) (hy : ∀ x ∈ S, ∀ᶠ z in 𝓝 y, fieldAt (φ x) z = fieldAt x z) :
    (⟨boundaryFaceDegree V G (S.map φ) τ' (fieldRelabelJoins V φ hφ S τ' P'),
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
          boundaryFaceForm V G (S.map φ) τ' (fieldRelabelJoins V φ hφ S τ' P') oN inA y)⟩ :
      HomForm (EuclideanSpace ℝ (Fin n))) =
      ⟨boundaryFaceDegree V G S τ' P', (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
        boundaryFaceForm V G S τ' P' oN inA y)⟩ := by
  classical
  have hc := boundaryCount_relabel (boundaryPositions_map φ hφ S)
  have hall : ∀ᶠ z in 𝓝 y, ∀ b : Fin (boundaryCount G S),
      fieldAt (φ (S.get ((boundaryPositions G S).get b))) z =
        fieldAt (S.get ((boundaryPositions G S).get b)) z :=
    eventually_all.2 fun b => hy _ (List.get_mem _ _)
  have hlim : ∀ {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin n))
      (u : ConfigurationVector n k' (boundaryCount G (S.map φ))),
      (limUnder (𝓝[>] (0 : ℝ)) fun t =>
        boundaryFaceIntegrand V G (S.map φ) τ' (fieldRelabelJoins V φ hφ S τ' P') y v t u) =
      limUnder (𝓝[>] (0 : ℝ)) fun t =>
        boundaryFaceIntegrand V G S τ' P' y v t (configurationCast n k' hc u) := by
    intro q v u
    refine congrArg lim (Filter.map_congr ?_)
    filter_upwards [eventually_collapsePoints (G := G) y u hall] with t ht
    unfold boundaryFaceIntegrand
    rw [internalFactors_relabel φ hφ S P' _ _ fun b => ht _ b, List.map_map,
      (collapsePoints_cast G hc y t u).1, (collapsePoints_cast G hc y t u).2]
    have key := wedgeValue_collapse_cast G hc
      ((internalFactors V G τ' S P' (collapsePoints G y t (0, u)).1
        ((collapsePoints G y t (0, u)).2 ∘ Fin.cast hc.symm)).map Prod.fst) y t u v
    simp only [List.map_map] at key
    exact key
  have hint : ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin n)),
      (∫ u in relativeDomain (boundaryCount G (S.map φ)), limUnder (𝓝[>] (0 : ℝ)) fun t =>
        boundaryFaceIntegrand V G (S.map φ) τ' (fieldRelabelJoins V φ hφ S τ' P') y v t u) =
      ∫ u in relativeDomain (boundaryCount G S), limUnder (𝓝[>] (0 : ℝ)) fun t =>
        boundaryFaceIntegrand V G S τ' P' y v t u := fun q v => by
    simp only [hlim]
    exact integral_relativeDomain_cast hc fun u => limUnder (𝓝[>] (0 : ℝ)) fun t =>
      boundaryFaceIntegrand V G S τ' P' y v t u
  set f : ∀ r, (Fin r → EuclideanSpace ℝ (Fin n)) → ℝ := fun r v =>
    (((sortingSign (actionOrder V G τ' S (collapsedRank V G τ' S P' HalfEdge.position)) *
        internalParity V G S τ' P' y : ℤˣ) : ℤ) : ℝ) *
      relativeSign oN y (k' + boundaryCount G S) *
      ∫ u in relativeDomain (boundaryCount G S), limUnder (𝓝[>] (0 : ℝ)) fun t =>
        boundaryFaceIntegrand V G S τ' P' y v t u with hf
  have key : ∀ (q q' : ℕ), q' = q → ∀ (p p' : Prop) [Decidable p] [Decidable p'], (p' ↔ p) →
      (⟨q', if p' then formOfValues (f q') else 0⟩ : HomForm (EuclideanSpace ℝ (Fin n))) =
        ⟨q, if p then formOfValues (f q) else 0⟩ := by
    intro q q' h p p' _ _ hp
    subst h
    rw [if_congr hp rfl rfl]
  refine Eq.trans ?_ ((key _ _ (boundaryFaceDegree_relabel φ hφ S P') _
    (y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧ k' * (n + 1) + boundaryCount G (S.map φ) * n ≤
      internalDegree V G τ' (S.map φ) (fieldRelabelJoins V φ hφ S τ' P'))
    (by rw [internalDegree_relabel, hc])).trans rfl)
  refine congrArg (Sigma.mk _) (if_congr Iff.rfl (congrArg formOfValues (funext fun v => ?_)) rfl)
  rw [hint _ v, actionOrder_collapsedRank_relabel, internalParity_relabel φ hφ S P',
    congrArg (fun m => relativeSign oN y (k' + m)) hc]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The zero function gives the zero form. -/
theorem formOfValues_eq_zero {d q : ℕ} {f : (Fin q → EuclideanSpace ℝ (Fin d)) → ℝ}
    (h : ∀ v, f v = 0) : formOfValues f = 0 := by
  classical
  unfold formOfValues
  split_ifs with he
  · exact ContinuousAlternatingMap.ext fun v => (he.choose_spec v).trans (h v)
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A field that vanishes near a point kills the form of the face there.** -/
theorem faceForm_eq_zero_nhds (y : N) (b : Fin (boundaryCount G S))
    (hy : ∀ᶠ z in 𝓝 y, (fieldAt (S.get ((boundaryPositions G S).get b)) z).2 = 0) :
    boundaryFaceForm V G S τ' P' oN inA y = 0 := by
  classical
  by_cases hc : y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
      k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ' S P'
  · refine (if_pos hc).trans (formOfValues_eq_zero fun v => ?_)
    have hz : ∀ u : ConfigurationVector n k' (boundaryCount G S),
        (limUnder (𝓝[>] (0 : ℝ)) fun t => boundaryFaceIntegrand V G S τ' P' y v t u) = 0 := by
      intro u
      refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_collapsePoints (G := G) y u hy] with t ht
      refine (wedgeValue_eq_zero_of_mem (List.mem_map.2
        ⟨_, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩)), rfl⟩) ?_ _).symm
      have h0 := ht b
      simp only [fieldAt] at h0
      show ((boundaryForm (G := G) ((boundaryPositions G S).get b) _).2.compContinuousLinearMap
        _).compContinuousLinearMap _ = 0
      rw [show (boundaryForm (G := G) ((boundaryPositions G S).get b)
        ((collapsePoints G y t (0, u)).2 b)).2 = 0 from h0]
      rfl
    simp only [hz, integral_zero, mul_zero]
  · exact if_neg hc

end Face

end QuantisationTheory.BVBFV.Union
