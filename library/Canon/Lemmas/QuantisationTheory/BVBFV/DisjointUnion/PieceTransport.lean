/-
Graphs on a piece of a manifold and on the manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.VertexFreeTransport

/-!
# Graphs of a piece

A piece of a manifold comes with maps of its points and boundary points and with the pull-backs of
the interaction, the residual forms and the propagator.  A list of variables of the manifold
whose forms pull back to those of a list of the piece has the same graphs, and the integrand of a
graph at configurations in the piece is that of the piece.

## Main definitions

* `QuantisationTheory.BVBFV.Union.PieceMap`: the maps of a piece.
* `QuantisationTheory.BVBFV.Union.HavePulledForms`: lists of variables with pulled-back forms.

## Main results

* `QuantisationTheory.BVBFV.Union.HavePulledForms.isGraph_joins`
* `QuantisationTheory.BVBFV.Union.HavePulledForms.graphIntegrand_eq`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ}
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

/-- **A piece** of a space with an interaction and gauge data: the maps of points with their
differentials, the monomials, and the compatibility of inclusion and coefficients. -/
structure PieceMap (V₁ : Interaction n M₁ ι) (G₁ : GaugeData n M₁ N₁) (V : Interaction n M ι)
    (G : GaugeData n M N) where
  /-- The points of the piece in the manifold. -/
  bulk : M₁ → M
  /-- Its differential. -/
  bulkDeriv : M₁ → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  /-- The boundary points of the piece. -/
  bdry : N₁ → N
  /-- Its differential. -/
  bdryDeriv : N₁ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The monomials of the piece among those of the manifold. -/
  monomial : V₁.Monomial → V.Monomial
  /-- They have as many fields. -/
  arity_eq : ∀ t, V.arity (monomial t) = V₁.arity t
  /-- The same fields. -/
  field_eq : ∀ t p, V.field (monomial t) (Fin.cast (arity_eq t).symm p) = V₁.field t p
  /-- The coefficients pull back. -/
  coeff_eq : ∀ t x, (V.coeffAt (monomial t) (bulk x)).comp (bulkDeriv x) = V₁.coeffAt t x
  /-- The inclusions of the boundary commute. -/
  incl_eq : ∀ y, G.incl (bdry y) = bulk (G₁.incl y)
  /-- So do their differentials. -/
  incl_deriv : ∀ y, (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl (bdry y)).comp (bdryDeriv y) =
    (bulkDeriv (G₁.incl y)).comp (show EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡 n) (𝓡∂ (n + 1)) G₁.incl y)

variable {V₁ : Interaction n M₁ ι} {G₁ : GaugeData n M₁ N₁} {V : Interaction n M ι}
  {G : GaugeData n M N} (φ : PieceMap V₁ G₁ V G)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡 n) ∞ N₁] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsManifold (𝓡 n) ∞ N] in
/-- The coefficients have the same degree. -/
theorem PieceMap.coeffDegree_eq (x : M₁) (t : V₁.Monomial) :
    V.coeffDegree (φ.monomial t) = V₁.coeffDegree t :=
  congrArg Sigma.fst (φ.coeff_eq t x)

/-- The two lists have at each position variables of one kind and degree, the forms of the second
being the pull-backs of those of the first. -/
structure HavePulledForms (l₁ : List (G₁.variables ι).Point) (l : List (G.variables ι).Point) :
    Prop where
  /-- They are equally long. -/
  length_eq : l₁.length = l.length
  /-- The composite fields stand at the same positions and have the same words. -/
  block : ∀ a, CompositeIndex.block? (l.get (Fin.cast length_eq a)).1 =
    CompositeIndex.block? (l₁.get a).1
  /-- The parameters have the same degrees. -/
  degree : ∀ a, (G.variables ι).degree (l.get (Fin.cast length_eq a)).1 =
    (G₁.variables ι).degree (l₁.get a).1
  /-- The residual coordinates have the same component and side. -/
  leaf : ∀ a b i, (∃ r, (l.get (Fin.cast length_eq a)).1 = Sum.inl (b, i, r)) ↔
    ∃ r, (l₁.get a).1 = Sum.inl (b, i, r)
  /-- The residual fields pull back. -/
  residual : ∀ a x, (residualForm (G := G) (Fin.cast length_eq a) (φ.bulk x)).comp (φ.bulkDeriv x) =
    residualForm (G := G₁) a x
  /-- The composite fields pull back. -/
  boundary : ∀ a y, (boundaryForm (G := G) (Fin.cast length_eq a) (φ.bdry y)).comp
    (φ.bdryDeriv y) = boundaryForm (G := G₁) a y

variable {φ} {l₁ : List (G₁.variables ι).Point} {l : List (G.variables ι).Point}
  (h : HavePulledForms φ l₁ l)

include h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices stand at the same positions. -/
theorem HavePulledForms.boundaryPositions_eq :
    boundaryPositions G l = (boundaryPositions G₁ l₁).map (Fin.cast h.length_eq) := by
  have hfin : List.finRange l.length = (List.finRange l₁.length).map (Fin.cast h.length_eq) :=
    List.ext_getElem (by simp [h.length_eq]) fun i _ _ => by simp
  simp only [boundaryPositions, hfin, List.filter_map]
  exact congrArg _ (List.filter_congr fun a _ => by simp only [Function.comp_apply, h.block])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- There are as many. -/
theorem HavePulledForms.boundaryCount_eq : boundaryCount G l = boundaryCount G₁ l₁ := by
  rw [boundaryCount, h.boundaryPositions_eq, List.length_map]; rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The position of a boundary vertex. -/
theorem HavePulledForms.boundaryPositions_get (b : Fin (boundaryCount G₁ l₁)) :
    (boundaryPositions G l).get (Fin.cast h.boundaryCount_eq.symm b) =
      Fin.cast h.length_eq ((boundaryPositions G₁ l₁).get b) := by
  simp only [List.get_eq_getElem, h.boundaryPositions_eq, List.getElem_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They have the same words. -/
theorem HavePulledForms.blockAt_eq (b : Fin (boundaryCount G₁ l₁)) :
    blockAt G l (Fin.cast h.boundaryCount_eq.symm b) = blockAt G₁ l₁ b :=
  congrArg (Option.getD · _) ((congrArg (fun a => CompositeIndex.block? (l.get a).1)
    (h.boundaryPositions_get b)).trans (h.block _))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of fields agree. -/
theorem HavePulledForms.length_blockAt (b : Fin (boundaryCount G₁ l₁)) :
    (blockAt G l (Fin.cast h.boundaryCount_eq.symm b)).2.length = (blockAt G₁ l₁ b).2.length :=
  congrArg (fun z => z.2.length) (h.blockAt_eq b)

variable {k : ℕ} (τ : Fin k → V₁.Monomial)

/-- The corresponding insertions. -/
def HavePulledForms.insertions :
    HalfEdge V₁ G₁ τ l₁ ≃ HalfEdge V G (fun v => φ.monomial (τ v)) l :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun v => finCongr (φ.arity_eq (τ v)).symm)
    (Equiv.sigmaCongr (finCongr h.boundaryCount_eq.symm) fun b =>
      finCongr (h.length_blockAt b).symm)

variable {τ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They have the same fields. -/
theorem HavePulledForms.field_insertions (g : HalfEdge V₁ G₁ τ l₁) :
    (h.insertions τ g).field = g.field := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · exact φ.field_eq (τ v) p
  · have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (q : Fin z.2.length),
        (if z'.1 then Sum.inr (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q))
          else Sum.inl (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q)) :
            ι ⊕ ι) = if z.1 then Sum.inr (z.2.get q) else Sum.inl (z.2.get q) := by
      intro z z' ez q
      subst ez
      rfl
    exact key _ _ (h.blockAt_eq b) p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They may be joined alike. -/
theorem HavePulledForms.canJoin_iff (g u : HalfEdge V₁ G₁ τ l₁) :
    (h.insertions τ g).CanJoin (h.insertions τ u) ↔ g.CanJoin u := by
  simp only [HalfEdge.CanJoin, h.field_insertions]
  refine and_congr_right fun _ => ⟨fun H g' u' hg hu e => ?_, fun H g' u' hg hu e => ?_⟩
  · subst hg hu
    exact H _ _ rfl rfl e
  · rcases g with g | g <;> rcases u with u | u <;>
      simp only [HavePulledForms.insertions, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        reduceCtorEq, Sum.inl.injEq] at hg hu
    subst hg hu
    exact H g u rfl rfl e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They may carry corresponding variables. -/
theorem HavePulledForms.canBeLeaf_iff (g : HalfEdge V₁ G₁ τ l₁) (a : Fin l₁.length) :
    (h.insertions τ g).CanBeLeaf (Fin.cast h.length_eq a) ↔ g.CanBeLeaf a := by
  simp only [HalfEdge.CanBeLeaf, h.field_insertions, exists_or, exists_and_left, h.leaf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They have the same positions. -/
theorem HavePulledForms.position_insertions (g : HalfEdge V₁ G₁ τ l₁) :
    (h.insertions τ g).position = g.position := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · show (∑ w : Fin k, if w < v then V.arity (φ.monomial (τ w)) else 0) + p.1 = _
    simp only [φ.arity_eq]
    rfl
  · show ((∑ v : Fin k, V.arity (φ.monomial (τ v))) + (∑ c : Fin (boundaryCount G l),
      if c < Fin.cast h.boundaryCount_eq.symm b then (blockAt G l c).2.length else 0) + p.1 : ℕ) = _
    rw [← (finCongr h.boundaryCount_eq.symm).sum_comp]
    simp only [φ.arity_eq, finCongr_apply, h.blockAt_eq]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions at a bulk vertex. -/
theorem HavePulledForms.bulkInsertions_eq (v : Fin k) :
    bulkInsertions V G (fun v => φ.monomial (τ v)) l v =
      (bulkInsertions V₁ G₁ τ l₁ v).map (h.insertions τ) := by
  simp only [bulkInsertions, List.map_map]
  rw [show List.finRange (V.arity (φ.monomial (τ v))) = (List.finRange (V₁.arity (τ v))).map
      (Fin.cast (φ.arity_eq (τ v)).symm) from
    List.ext_getElem (by simp [φ.arity_eq]) fun i _ _ => by simp, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions at a boundary vertex. -/
theorem HavePulledForms.boundaryInsertions_eq (b : Fin (boundaryCount G₁ l₁)) :
    boundaryInsertions V G (fun v => φ.monomial (τ v)) l (Fin.cast h.boundaryCount_eq.symm b) =
      (boundaryInsertions V₁ G₁ τ l₁ b).map (h.insertions τ) := by
  simp only [boundaryInsertions, List.map_map]
  rw [show List.finRange (blockAt G l (Fin.cast h.boundaryCount_eq.symm b)).2.length =
      (List.finRange (blockAt G₁ l₁ b).2.length).map (Fin.cast (h.length_blockAt b).symm) from
    List.ext_getElem (by rw [List.length_finRange, List.length_map, List.length_finRange,
      h.length_blockAt]) fun i _ _ => by simp, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices, renamed. -/
theorem HavePulledForms.finRange_eq :
    List.finRange (boundaryCount G l) =
      (List.finRange (boundaryCount G₁ l₁)).map (Fin.cast h.boundaryCount_eq.symm) :=
  List.ext_getElem (by simp [h.boundaryCount_eq]) fun i _ _ => by simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They stand in the same order. -/
theorem HavePulledForms.insertionList_eq :
    insertionList V G (fun v => φ.monomial (τ v)) l =
      (insertionList V₁ G₁ τ l₁).map (h.insertions τ) := by
  simp only [insertionList, List.map_append, List.map_flatMap, h.finRange_eq, List.flatMap_map,
    h.boundaryInsertions_eq]
  exact congrArg (· ++ _) (List.flatMap_congr fun v _ => h.bulkInsertions_eq v)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action agree. -/
theorem HavePulledForms.actionOrder_eq (x : Fin k → M₁)
    (rank : HalfEdge V G (fun v => φ.monomial (τ v)) l → ℕ) :
    actionOrder V G (fun v => φ.monomial (τ v)) l rank =
      actionOrder V₁ G₁ τ l₁ (rank ∘ h.insertions τ) := by
  have hc : ∀ v, V.coeffDegree (φ.monomial (τ v)) = V₁.coeffDegree (τ v) := fun v =>
    φ.coeffDegree_eq (x v) (τ v)
  simp only [actionOrder, h.bulkInsertions_eq, h.finRange_eq, List.flatMap_map,
    h.boundaryInsertions_eq, List.map_map, h.blockAt_eq, hc, comp_def,
    h.field_insertions, Fin.val_cast]

variable (τ) in
/-- The corresponding joins. -/
def HavePulledForms.joins : (HalfEdge V₁ G₁ τ l₁ → HalfEdge V₁ G₁ τ l₁ ⊕ Fin l₁.length) ≃
    (HalfEdge V G (fun v => φ.monomial (τ v)) l →
      HalfEdge V G (fun v => φ.monomial (τ v)) l ⊕ Fin l.length) :=
  Equiv.arrowCongr (h.insertions τ) ((h.insertions τ).sumCongr (finCongr h.length_eq))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The join of a corresponding insertion. -/
theorem HavePulledForms.joins_apply (P : HalfEdge V₁ G₁ τ l₁ → HalfEdge V₁ G₁ τ l₁ ⊕ Fin l₁.length)
    (g : HalfEdge V₁ G₁ τ l₁) :
    h.joins τ P (h.insertions τ g) = (P g).map (h.insertions τ) (Fin.cast h.length_eq) := by
  simp [HavePulledForms.joins]
  cases P g <;> rfl

variable (P : HalfEdge V₁ G₁ τ l₁ → HalfEdge V₁ G₁ τ l₁ ⊕ Fin l₁.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs correspond to graphs.** -/
theorem HavePulledForms.isGraph_joins :
    IsGraph V G (fun v => φ.monomial (τ v)) l (h.joins τ P) ↔ IsGraph V₁ G₁ τ l₁ P := by
  have hinl : ∀ g u, h.joins τ P (h.insertions τ g) = Sum.inl (h.insertions τ u) ↔
      P g = Sum.inl u := fun g u => by rw [h.joins_apply]; cases P g <;> simp
  have hinr : ∀ g a, h.joins τ P (h.insertions τ g) = Sum.inr (Fin.cast h.length_eq a) ↔
      P g = Sum.inr a := fun g a => by
    rw [h.joins_apply]; cases P g <;> simp [-finCongr_apply]
  constructor
  · intro hP
    refine ⟨fun g u e => ?_, fun g a e => (h.canBeLeaf_iff g a).1 (hP.2.1 _ _ ((hinr g a).2 e)),
      fun a ha => ?_⟩
    · obtain ⟨e', hj⟩ := hP.1 _ _ ((hinl g u).2 e)
      exact ⟨(hinl u g).1 e', (h.canJoin_iff g u).1 hj⟩
    · obtain ⟨g', hg, hu⟩ := hP.2.2 (Fin.cast h.length_eq a) ((h.block a).trans ha)
      obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      exact ⟨g, (hinr g a).1 hg, fun u eu => (h.insertions τ).injective (hu _ ((hinr u a).2 eu))⟩
  · intro hP
    refine ⟨fun g' u' e => ?_, fun g' a' e => ?_, fun a' ha => ?_⟩
    · obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      obtain ⟨u, rfl⟩ := (h.insertions τ).surjective u'
      have hu := (hinl g u).1 e
      exact ⟨(hinl u g).2 (hP.1 g u hu).1, (h.canJoin_iff g u).2 (hP.1 g u hu).2⟩
    · obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      obtain ⟨a, rfl⟩ := (finCongr h.length_eq).surjective a'
      exact (h.canBeLeaf_iff g a).2 (hP.2.1 g a ((hinr g a).1 e))
    · obtain ⟨a, rfl⟩ := (finCongr h.length_eq).surjective a'
      obtain ⟨g, hg, hu⟩ := hP.2.2 a ((h.block a).symm.trans ha)
      refine ⟨h.insertions τ g, (hinr g a).2 hg, fun u' eu => ?_⟩
      obtain ⟨u, rfl⟩ := (h.insertions τ).surjective u'
      rw [hu u ((hinr u a).1 eu)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The edges correspond.** -/
theorem HavePulledForms.edgeCount_joins :
    edgeCount V G (fun v => φ.monomial (τ v)) l (h.joins τ P) = edgeCount V₁ G₁ τ l₁ P := by
  classical
  unfold edgeCount
  congr 1
  refine (Finset.card_equiv (h.insertions τ) fun g => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.joins_apply]
  rcases P g with u | u <;> rfl

omit h in
/-- The tangent vectors of a configuration of the piece as those of the manifold. -/
def pieceDeriv (φ : PieceMap V₁ G₁ V G) {m m₁ : ℕ} (e : m = m₁) (x : Fin k → M₁)
    (y : Fin m₁ → N₁) : ConfigurationVector n k m₁ →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v => (φ.bulkDeriv (x v)).comp (bulkProjection n v)).prod
    (ContinuousLinearMap.pi fun b =>
      (φ.bdryDeriv (y (Fin.cast e b))).comp (boundaryProjection n (Fin.cast e b)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A corresponding insertion lies at the image point. -/
theorem HavePulledForms.point_insertions (g : HalfEdge V₁ G₁ τ l₁) (x : Fin k → M₁)
    (y : Fin (boundaryCount G₁ l₁) → N₁) :
    (h.insertions τ g).point (φ.bulk ∘ x) (φ.bdry ∘ y ∘ Fin.cast h.boundaryCount_eq) =
      φ.bulk (g.point x y) := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · rfl
  · exact φ.incl_eq (y b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of its position. -/
theorem HavePulledForms.pointDeriv_insertions (g : HalfEdge V₁ G₁ τ l₁) (x : Fin k → M₁)
    (y : Fin (boundaryCount G₁ l₁) → N₁) :
    ((h.insertions τ g).pointDeriv (φ.bdry ∘ y ∘ Fin.cast h.boundaryCount_eq)).comp
        (pieceDeriv φ h.boundaryCount_eq x y) =
      (φ.bulkDeriv (g.point x y)).comp (g.pointDeriv y) := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · rfl
  · exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun (φ.incl_deriv (y b)) (v.2 b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The factors of a graph of the piece**, the propagators agreeing at its edges. -/
theorem HavePulledForms.graphFactors_eq (x : Fin k → M₁) (y : Fin (boundaryCount G₁ l₁) → N₁)
    (hη : ∀ g u, P g = Sum.inl u →
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
          from G.eta (φ.bulk (g.point x y), φ.bulk (u.point x y))).compContinuousLinearMap
        ((φ.bulkDeriv (g.point x y)).prodMap (φ.bulkDeriv (u.point x y))) =
      G₁.eta (g.point x y, u.point x y)) :
    (graphFactors V G (fun v => φ.monomial (τ v)) l (h.joins τ P) (φ.bulk ∘ x)
        (φ.bdry ∘ y ∘ Fin.cast h.boundaryCount_eq)).map
        (fun f => (HomForm.comp f.1 (pieceDeriv φ h.boundaryCount_eq x y), f.2)) =
      (graphFactors V₁ G₁ τ l₁ P x y).map fun f => (f.1, f.2.map (Fin.cast h.length_eq)) := by
  rw [graphFactors, graphFactors, List.map_append, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [vertexFactors, List.map_append, h.finRange_eq]
    refine congrArg₂ (· ++ ·) ?_
      (((List.map_map ..).trans (List.map_map ..)).trans (Eq.trans ?_ (List.map_map ..).symm))
    rotate_left
    · refine List.map_congr_left fun b _ => Prod.ext ?_ (congrArg some (h.boundaryPositions_get b))
      refine (congrArg (fun a => (((boundaryForm (G := G) a (φ.bdry (y b))).comp
        (boundaryProjection n (Fin.cast h.boundaryCount_eq.symm b))).comp
          (pieceDeriv φ h.boundaryCount_eq x y))) (h.boundaryPositions_get b)).trans ?_
      exact congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin n)) =>
        a.comp (boundaryProjection n b)) (h.boundary ((boundaryPositions G₁ l₁).get b) (y b))
    · refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
      refine List.map_congr_left fun v _ => Prod.ext ?_ rfl
      exact congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
        a.comp (bulkProjection n v)) (φ.coeff_eq (τ v) (x v))
  · rw [h.insertionList_eq, List.filterMap_map, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun g _ => ?_
    simp only [Function.comp_apply, HalfEdge.factor, h.joins_apply, h.field_insertions]
    rcases hu : P g with u | u
    · rcases g.field with i | i
      · simp only [Sum.map_inl, Option.map_some]
        refine congrArg some (Prod.ext ?_ rfl)
        refine (congrArg (fun z => (⟨n, ((show (EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
              G.eta z).compContinuousLinearMap _).compContinuousLinearMap _⟩ : HomForm _))
          (congrArg₂ Prod.mk (h.point_insertions g x y) (h.point_insertions u x y))).trans ?_
        refine congrArg (Sigma.mk n) ?_
        have hd := h.pointDeriv_insertions g x y
        have hd' := h.pointDeriv_insertions u x y
        refine ContinuousAlternatingMap.ext fun v => ?_
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hη g u hu]
        refine congrArg (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ from G.eta (φ.bulk (g.point x y), φ.bulk (u.point x y)))
          (funext fun r => Prod.ext ?_ ?_)
        · exact DFunLike.congr_fun hd (v r)
        · exact DFunLike.congr_fun hd' (v r)
      · rfl
    · simp only [Sum.map_inr, Option.map_some]
      refine congrArg some (Prod.ext ?_ rfl)
      refine Eq.trans ?_ (congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
        a.comp (g.pointDeriv y)) (h.residual u (g.point x y)))
      refine (congrArg (fun z => HomForm.comp (HomForm.comp (residualForm (G := G)
        (Fin.cast h.length_eq u) z) _) _) (h.point_insertions g x y)).trans ?_
      refine congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun v => ?_)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact congrArg _ (funext fun r => DFunLike.congr_fun (h.pointDeriv_insertions g x y) (v r))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand of a graph of the piece.** -/
theorem HavePulledForms.graphIntegrand_eq (x : Fin k → M₁)
    (y : Fin (boundaryCount G₁ l₁) → N₁)
    (hη : ∀ g u, P g = Sum.inl u →
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
          from G.eta (φ.bulk (g.point x y), φ.bulk (u.point x y))).compContinuousLinearMap
        ((φ.bulkDeriv (g.point x y)).prodMap (φ.bulkDeriv (u.point x y))) =
      G₁.eta (g.point x y, u.point x y))
    (w : Fin (k * (n + 1) + boundaryCount G₁ l₁ * n) →
      ConfigurationVector n k (boundaryCount G₁ l₁)) :
    graphIntegrand V G (fun v => φ.monomial (τ v)) l (h.joins τ P) (φ.bulk ∘ x)
        (φ.bdry ∘ y ∘ Fin.cast h.boundaryCount_eq)
        (pieceDeriv φ h.boundaryCount_eq x y ∘ w ∘ Fin.cast (by rw [h.boundaryCount_eq])) =
      graphIntegrand V₁ G₁ τ l₁ P x y w := by
  have hdim : k * (n + 1) + boundaryCount G l * n = k * (n + 1) + boundaryCount G₁ l₁ * n := by
    rw [h.boundaryCount_eq]
  have hrank : HalfEdge.rank (h.joins τ P) ∘ h.insertions τ = HalfEdge.rank P := funext fun g => by
    simp only [Function.comp_apply, HalfEdge.rank, h.joins_apply, h.field_insertions,
      h.boundaryCount_eq]
    rcases P g with u | u <;> rcases g.field with i | i <;>
      simp only [Sum.map_inl, Sum.map_inr, h.position_insertions]
  have hf := h.graphFactors_eq P x y hη
  rw [graphIntegrand, graphIntegrand, h.actionOrder_eq x, hrank]
  set F := graphFactors V G (fun v => φ.monomial (τ v)) l (h.joins τ P) (φ.bulk ∘ x)
    (φ.bdry ∘ y ∘ Fin.cast h.boundaryCount_eq)
  set F₁ := graphFactors V₁ G₁ τ l₁ P x y
  have hp : parameterSign F (k * (n + 1) + boundaryCount G l * n) =
      parameterSign F₁ (k * (n + 1) + boundaryCount G₁ l₁ * n) := by
    rw [← parameterSign_map rfl (fun _ => rfl) F
      (fun f => (HomForm.comp f.1 (pieceDeriv φ h.boundaryCount_eq x y), f.2))
      (fun f _ => ⟨rfl, by simp⟩), hf, parameterSign_map h.length_eq h.degree F₁ _
      (fun f _ => ⟨rfl, rfl⟩), hdim]
  have hw : wedgeValue (F.map Prod.fst)
      (pieceDeriv φ h.boundaryCount_eq x y ∘ w ∘ Fin.cast hdim) =
        wedgeValue (F₁.map Prod.fst) w := by
    rw [← wedgeValue_map_comp, List.map_map]
    have e := congrArg (List.map Prod.fst) hf
    simp only [List.map_map] at e
    refine (congrArg (fun L => wedgeValue L (w ∘ Fin.cast hdim)) e).trans ?_
    exact (wedgeValue_congr_cast _ hdim.symm _).trans rfl
  rw [hp, hw]

end QuantisationTheory.BVBFV.Union
