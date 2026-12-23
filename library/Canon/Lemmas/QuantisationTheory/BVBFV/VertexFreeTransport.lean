/-
The state without bulk vertices only sees the forms of the variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Relabel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The order zero of the state does not see the gauge data

Two lists of variables, for gauge data on one boundary map, match if at each position they have
variables of one kind with the same forms.  If one boundary vertex at most stands on them, their
graphs without bulk vertices have no edges, so the propagators do not enter and the two states
agree to order zero.

## Main definitions

* `QuantisationTheory.BVBFV.HaveSameForms`: matching lists.

## Main results

* `QuantisationTheory.BVBFV.coeff_zero_feynmanState_eq_of_haveSameForms`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G G' : GaugeData n M N}
  {l : List (G.variables ι).Point} {l' : List (G'.variables ι).Point}

/-- The two lists have at each position variables of one kind, degree and form. -/
structure HaveSameForms (l : List (G.variables ι).Point) (l' : List (G'.variables ι).Point) :
    Prop where
  /-- They are equally long. -/
  length_eq : l.length = l'.length
  /-- The composite fields stand at the same positions and have the same words. -/
  block : ∀ a, CompositeIndex.block? (l'.get (Fin.cast length_eq a)).1 =
    CompositeIndex.block? (l.get a).1
  /-- The parameters have the same degrees. -/
  degree : ∀ a, (G'.variables ι).degree (l'.get (Fin.cast length_eq a)).1 =
    (G.variables ι).degree (l.get a).1
  /-- The residual coordinates have the same component and side. -/
  leaf : ∀ a b i, (∃ r, (l'.get (Fin.cast length_eq a)).1 = Sum.inl (b, i, r)) ↔
    ∃ r, (l.get a).1 = Sum.inl (b, i, r)
  /-- The residual fields have the same forms. -/
  residual : ∀ a x, residualForm (G := G') (Fin.cast length_eq a) x = residualForm (G := G) a x
  /-- The composite fields have the same forms. -/
  boundary : ∀ a y, boundaryForm (G := G') (Fin.cast length_eq a) y = boundaryForm (G := G) a y

variable (h : HaveSameForms l l')

include h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices stand at the same positions. -/
theorem HaveSameForms.boundaryPositions_eq :
    boundaryPositions G' l' = (boundaryPositions G l).map (Fin.cast h.length_eq) := by
  have hfin : List.finRange l'.length = (List.finRange l.length).map (Fin.cast h.length_eq) :=
    List.ext_getElem (by simp [h.length_eq]) fun i _ _ => by simp
  simp only [boundaryPositions, hfin, List.filter_map]
  exact congrArg _ (List.filter_congr fun a _ => by simp only [Function.comp_apply, h.block])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- There are as many. -/
theorem HaveSameForms.boundaryCount_eq : boundaryCount G' l' = boundaryCount G l := by
  rw [boundaryCount, h.boundaryPositions_eq, List.length_map]; rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The position of a boundary vertex. -/
theorem HaveSameForms.boundaryPositions_get (b : Fin (boundaryCount G l)) :
    (boundaryPositions G' l').get (Fin.cast h.boundaryCount_eq.symm b) =
      Fin.cast h.length_eq ((boundaryPositions G l).get b) := by
  simp only [List.get_eq_getElem, h.boundaryPositions_eq, List.getElem_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They have the same words. -/
theorem HaveSameForms.blockAt_eq (b : Fin (boundaryCount G l)) :
    blockAt G' l' (Fin.cast h.boundaryCount_eq.symm b) = blockAt G l b :=
  congrArg (Option.getD · _) ((congrArg (fun a => CompositeIndex.block? (l'.get a).1)
    (h.boundaryPositions_get b)).trans (h.block _))

section Insertions

variable {k : ℕ} (τ : Fin k → V.Monomial)

/-- The corresponding insertions. -/
def HaveSameForms.insertions : HalfEdge V G τ l ≃ HalfEdge V G' τ l' :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongr (finCongr h.boundaryCount_eq.symm) fun b =>
      finCongr (congrArg (fun z => z.2.length) (h.blockAt_eq b).symm))

variable {τ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They have the same fields. -/
theorem HaveSameForms.field_insertions (g : HalfEdge V G τ l) :
    (h.insertions τ g).field = g.field := by
  rcases g with g | ⟨b, p⟩
  · rfl
  · have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (q : Fin z.2.length),
        (if z'.1 then Sum.inr (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q))
          else Sum.inl (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q)) :
            ι ⊕ ι) = if z.1 then Sum.inr (z.2.get q) else Sum.inl (z.2.get q) := by
      intro z z' ez q
      subst ez
      rfl
    exact key _ _ (h.blockAt_eq b) p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They may carry corresponding variables. -/
theorem HaveSameForms.canBeLeaf_iff (g : HalfEdge V G τ l) (a : Fin l.length) :
    (h.insertions τ g).CanBeLeaf (Fin.cast h.length_eq a) ↔ g.CanBeLeaf a := by
  simp only [HalfEdge.CanBeLeaf, h.field_insertions, exists_or, exists_and_left, h.leaf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They have the same positions. -/
theorem HaveSameForms.position_insertions (g : HalfEdge V G τ l) :
    (h.insertions τ g).position = g.position := by
  rcases g with g | ⟨b, p⟩
  · rfl
  · show (_ + (∑ c : Fin (boundaryCount G' l'), if c < Fin.cast h.boundaryCount_eq.symm b then
        (blockAt G' l' c).2.length else 0) + p.1 : ℕ) = _
    rw [← (finCongr h.boundaryCount_eq.symm).sum_comp]
    simp only [finCongr_apply, h.blockAt_eq]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They stand in the same order. -/
theorem HaveSameForms.insertionList_eq :
    insertionList V G' τ l' = (insertionList V G τ l).map (h.insertions τ) := by
  have hfin : List.finRange (boundaryCount G' l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast h.boundaryCount_eq.symm) :=
    List.ext_getElem (by simp [h.boundaryCount_eq]) fun i _ _ => by simp
  simp only [insertionList, List.map_append, List.map_flatMap]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun v _ => ?_) ?_
  · simp only [bulkInsertions, List.map_map]
    rfl
  rw [hfin, List.flatMap_map]
  refine List.flatMap_congr fun b _ => ?_
  simp only [boundaryInsertions, List.map_map]
  rw [show List.finRange (blockAt G' l' (Fin.cast h.boundaryCount_eq.symm b)).2.length =
      (List.finRange (blockAt G l b).2.length).map
        (Fin.cast (congrArg (fun z => z.2.length) (h.blockAt_eq b).symm)) from
    List.ext_getElem (by rw [List.length_finRange, List.length_map, List.length_finRange,
      h.blockAt_eq]) fun i _ _ => by simp, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action agree. -/
theorem HaveSameForms.actionOrder_eq (rank : HalfEdge V G' τ l' → ℕ) :
    actionOrder V G' τ l' rank = actionOrder V G τ l (rank ∘ h.insertions τ) := by
  have hfin : List.finRange (boundaryCount G' l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast h.boundaryCount_eq.symm) :=
    List.ext_getElem (by simp [h.boundaryCount_eq]) fun i _ _ => by simp
  unfold actionOrder
  rw [hfin, List.flatMap_map]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun v _ => ?_) (List.flatMap_congr fun b _ => ?_)
  · simp only [bulkInsertions, List.map_map]
    rfl
  simp only [boundaryInsertions, List.map_map]
  rw [show List.finRange (blockAt G' l' (Fin.cast h.boundaryCount_eq.symm b)).2.length =
      (List.finRange (blockAt G l b).2.length).map
        (Fin.cast (congrArg (fun z => z.2.length) (h.blockAt_eq b).symm)) from
    List.ext_getElem (by rw [List.length_finRange, List.length_map, List.length_finRange,
      h.blockAt_eq]) fun i _ _ => by simp, List.map_map]
  refine congrArg₂ List.cons (by rw [h.blockAt_eq]; rfl) (List.map_congr_left fun p _ => ?_)
  exact Prod.ext (congrArg (fieldDegree n) (h.field_insertions (Sum.inr ⟨b, p⟩))) rfl

variable (τ) in
/-- The corresponding joins. -/
def HaveSameForms.joins : (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ≃
    (HalfEdge V G' τ l' → HalfEdge V G' τ l' ⊕ Fin l'.length) :=
  Equiv.arrowCongr (h.insertions τ) ((h.insertions τ).sumCongr (finCongr h.length_eq))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The join of a corresponding insertion. -/
theorem HaveSameForms.joins_apply (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (g : HalfEdge V G τ l) :
    h.joins τ P (h.insertions τ g) = (P g).map (h.insertions τ) (Fin.cast h.length_eq) := by
  simp [HaveSameForms.joins]
  cases P g <;> rfl

end Insertions

variable {τ : Fin 0 → V.Monomial}

omit h in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- With at most one boundary vertex and no bulk vertex there are no edges. -/
theorem exists_leaf_of_isGraph {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hone : boundaryCount G l ≤ 1) (g : HalfEdge V G τ l) :
    ∃ a, P g = Sum.inr a := by
  rcases hu : P g with u | a
  · obtain ⟨hj, -⟩ := (hP.1 g u hu).2
    rcases g with ⟨v, -⟩ | ⟨b, p⟩
    · exact v.elim0
    rcases u with ⟨v, -⟩ | ⟨b', p'⟩
    · exact v.elim0
    obtain rfl : b = b' := Fin.ext (by omega)
    simp only [HalfEdge.field] at hj
    cases hside : (blockAt G l b).1 <;> simp [hside] at hj
  · exact ⟨a, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Graphs correspond to graphs. -/
theorem HaveSameForms.isGraph_iff (hone : boundaryCount G l ≤ 1)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G' τ l' (h.joins τ P) ↔ IsGraph V G τ l P := by
  have hinl : ∀ g u, h.joins τ P (h.insertions τ g) = Sum.inl (h.insertions τ u) ↔
      P g = Sum.inl u := fun g u => by rw [h.joins_apply]; cases P g <;> simp
  have hinr : ∀ g a, h.joins τ P (h.insertions τ g) = Sum.inr (Fin.cast h.length_eq a) ↔
      P g = Sum.inr a := fun g a => by
    rw [h.joins_apply]; cases P g <;> simp [-finCongr_apply]
  constructor
  · intro hP
    refine ⟨fun g u e => ?_, fun g a e => (h.canBeLeaf_iff g a).1 (hP.2.1 _ _ ((hinr g a).2 e)),
      fun a ha => ?_⟩
    · obtain ⟨v, hv⟩ := exists_leaf_of_isGraph hP (h.boundaryCount_eq.trans_le hone)
        (h.insertions τ g)
      rw [(hinl g u).2 e] at hv
      exact absurd hv (by simp)
    · obtain ⟨g', hg, hu⟩ := hP.2.2 (Fin.cast h.length_eq a) ((h.block a).trans ha)
      obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      exact ⟨g, (hinr g a).1 hg, fun u eu => (h.insertions τ).injective (hu _ ((hinr u a).2 eu))⟩
  · intro hP
    refine ⟨fun g' u' e => ?_, fun g' a' e => ?_, fun a' ha => ?_⟩
    · obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      obtain ⟨u, rfl⟩ := (h.insertions τ).surjective u'
      obtain ⟨v, hv⟩ := exists_leaf_of_isGraph hP hone g
      rw [(hinl g u).1 e] at hv
      exact absurd hv (by simp)
    · obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      obtain ⟨a, rfl⟩ := (finCongr h.length_eq).surjective a'
      exact (h.canBeLeaf_iff g a).2 (hP.2.1 g a ((hinr g a).1 e))
    · obtain ⟨a, rfl⟩ := (finCongr h.length_eq).surjective a'
      obtain ⟨g, hg, hu⟩ := hP.2.2 a ((h.block a).symm.trans ha)
      refine ⟨h.insertions τ g, (hinr g a).2 hg, fun u' eu => ?_⟩
      obtain ⟨u, rfl⟩ := (h.insertions τ).surjective u'
      rw [hu u ((hinr u a).1 eu)]

omit h in
/-- The sign of the parameters only sees the degrees and positions. -/
theorem parameterSign_map {W W' : GradedSpace} {L : List W.Point} {L' : List W'.Point}
    {k m m' : ℕ} (e : L.length = L'.length)
    (hd : ∀ a, W'.degree (L'.get (Fin.cast e a)).1 = W.degree (L.get a).1)
    (fs : List (Factor n k m L.length)) (φ : Factor n k m L.length → Factor n k m' L'.length)
    (hφ : ∀ f ∈ fs, (φ f).1.1 = f.1.1 ∧ (φ f).2 = f.2.map (Fin.cast e)) (dim : ℕ) :
    parameterSign (fs.map φ) dim = parameterSign fs dim := by
  have hdeg : ∀ f ∈ fs, parameterDegree L' (φ f).2 = parameterDegree L f.2 := fun f hf => by
    rw [(hφ f hf).2]
    rcases f.2 with _ | a
    · rfl
    · exact hd a
  have hsum : ((fs.map φ).map fun g => parameterDegree L' g.2).sum =
      (fs.map fun g => parameterDegree L g.2).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun f hf => hdeg f hf)
  have hpar : parameterParity (fs.map φ) = parameterParity fs := by
    clear hsum
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have hf := fun g (hg : g ∈ fs) => List.mem_cons_of_mem f hg
      rw [List.map_cons, parameterParity, parameterParity,
        ih (fun g hg => hφ g (hf g hg)) (fun g hg => hdeg g (hf g hg)),
        (hφ f List.mem_cons_self).1, List.map_map,
        show List.map ((fun g => parameterDegree L' g.2) ∘ φ) fs =
          fs.map fun g => parameterDegree L g.2 from
            List.map_congr_left fun g hg => hdeg g (hf g hg)]
  have hitems : (fs.map φ).filterMap
      (fun f => f.2.map fun a => (parameterDegree L' (some a), a.1)) =
      fs.filterMap fun f => f.2.map fun a => (parameterDegree L (some a), a.1) := by
    rw [List.filterMap_map]
    refine List.filterMap_congr fun f hf => ?_
    rw [Function.comp_apply, (hφ f hf).2, Option.map_map]
    refine congrArg (Option.map · f.2) (funext fun a => Prod.ext (hd a) ?_)
    simp
  unfold parameterSign
  rw [hpar, hsum, hitems]

variable (hincl : G'.incl = G.incl)

include hincl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A corresponding insertion at a boundary vertex lies at the same point. -/
theorem HaveSameForms.point_inr (b : Fin (boundaryCount G l)) (p : Fin (blockAt G l b).2.length)
    (x : Fin 0 → M) (y : Fin (boundaryCount G' l') → N) :
    (h.insertions τ (Sum.inr ⟨b, p⟩)).point x y =
      HalfEdge.point (V := V) (τ := τ) (l := l) x (y ∘ Fin.cast h.boundaryCount_eq.symm)
        (Sum.inr ⟨b, p⟩) := by
  show G'.incl _ = G.incl _
  rw [hincl]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of its position. -/
theorem HaveSameForms.pointDeriv_inr (b : Fin (boundaryCount G l))
    (p : Fin (blockAt G l b).2.length) (y : Fin (boundaryCount G' l') → N) :
    (h.insertions τ (Sum.inr ⟨b, p⟩)).pointDeriv y =
      (HalfEdge.pointDeriv (V := V) (τ := τ) (l := l) (y ∘ Fin.cast h.boundaryCount_eq.symm)
        (Sum.inr ⟨b, p⟩)).comp
        (configurationCast n 0 h.boundaryCount_eq) := by
  simp only [HalfEdge.pointDeriv, HaveSameForms.insertions]
  show (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) G'.incl _).comp _ = _
  rw [hincl]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The factors of corresponding graphs.** -/
theorem HaveSameForms.graphFactors_eq (hone : boundaryCount G l ≤ 1)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (x : Fin 0 → M) (y : Fin (boundaryCount G' l') → N) :
    graphFactors V G' τ l' (h.joins τ P) x y =
      (graphFactors V G τ l P x (y ∘ Fin.cast h.boundaryCount_eq.symm)).map fun f =>
        (HomForm.comp f.1 (configurationCast n 0 h.boundaryCount_eq),
          f.2.map (Fin.cast h.length_eq)) := by
  rw [graphFactors, graphFactors, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [vertexFactors, List.finRange_zero, List.map_nil, List.nil_append]
    rw [show List.finRange (boundaryCount G' l') = (List.finRange (boundaryCount G l)).map
        (Fin.cast h.boundaryCount_eq.symm) from
      List.ext_getElem (by simp [h.boundaryCount_eq]) fun i _ _ => by simp]
    refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
    refine List.map_congr_left fun b _ => Prod.ext ?_ (congrArg some (h.boundaryPositions_get b))
    refine (congrArg (fun a => (boundaryForm (G := G') a _).comp _)
      (h.boundaryPositions_get b)).trans ?_
    rw [h.boundary]
    rfl
  · rw [h.insertionList_eq, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun g _ => ?_
    obtain ⟨a, ha⟩ := exists_leaf_of_isGraph hP hone g
    simp only [Function.comp_apply, HalfEdge.factor, h.joins_apply, ha, Sum.map_inr,
      h.field_insertions]
    rcases g with ⟨v, -⟩ | ⟨b, p⟩
    · exact v.elim0
    refine congrArg some (Prod.ext ?_ rfl)
    refine (congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) => f.comp
      (HalfEdge.pointDeriv y (h.insertions τ (Sum.inr ⟨b, p⟩)))) (h.residual a _)).trans ?_
    rw [h.point_inr hincl b p x y, h.pointDeriv_inr hincl b p y]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Corresponding integrands agree.** -/
theorem HaveSameForms.graphIntegrand_eq (hone : boundaryCount G l ≤ 1)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (x : Fin 0 → M) (y : Fin (boundaryCount G' l') → N)
    (w : Fin (0 * (n + 1) + boundaryCount G' l' * n) →
      ConfigurationVector n 0 (boundaryCount G' l')) :
    graphIntegrand V G' τ l' (h.joins τ P) x y w =
      graphIntegrand V G τ l P x (y ∘ Fin.cast h.boundaryCount_eq.symm)
        (configurationCast n 0 h.boundaryCount_eq ∘ w ∘
          Fin.cast (by rw [h.boundaryCount_eq])) := by
  have hrank : HalfEdge.rank (h.joins τ P) ∘ h.insertions τ = HalfEdge.rank P := funext fun g => by
    obtain ⟨a, ha⟩ := exists_leaf_of_isGraph hP hone g
    simp only [Function.comp_apply, HalfEdge.rank, h.joins_apply, ha, Sum.map_inr,
      h.position_insertions, h.boundaryCount_eq]
  have hdim : 0 * (n + 1) + boundaryCount G l * n = 0 * (n + 1) + boundaryCount G' l' * n := by
    rw [h.boundaryCount_eq]
  rw [graphIntegrand, graphIntegrand, h.actionOrder_eq, hrank, h.graphFactors_eq hincl hone hP,
    parameterSign_map h.length_eq h.degree _ _ (fun f _ => ⟨rfl, rfl⟩), List.map_map]
  refine congrArg₂ (fun (d : ℕ) (z : ℝ) => (((sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
    parameterSign (graphFactors V G τ l P x (y ∘ Fin.cast h.boundaryCount_eq.symm)) d : ℤˣ) : ℤ) :
      ℂ) * (z : ℂ)) hdim.symm ?_
  rw [show (Prod.fst ∘ fun f : Factor n 0 (boundaryCount G l) l.length =>
      (HomForm.comp f.1 (configurationCast n 0 h.boundaryCount_eq),
        f.2.map (Fin.cast h.length_eq))) =
        (fun f => HomForm.comp f (configurationCast n 0 h.boundaryCount_eq)) ∘ Prod.fst from rfl,
    wedgeValue_congr_cast _ hdim w, ← List.map_map, ← wedgeValue_map_comp]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- **The states of matching lists agree to order zero.** -/
theorem coeff_zero_feynmanState_eq_of_haveSameForms
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (hone : boundaryCount G l ≤ 1) :
    PowerSeries.coeff 0 (feynmanState V G' oM oN l') =
      PowerSeries.coeff 0 (feynmanState V G oM oN l) := by
  classical
  rw [coeff_feynmanState, coeff_feynmanState]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
  refine (Finset.sum_equiv (h.joins τ) (fun P => ?_) fun P hP => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.isGraph_iff hone]
  · have hP := (Finset.mem_filter.1 hP).2
    have hedge : edgeCount V G' τ l' (h.joins τ P) = edgeCount V G τ l P := by
      unfold edgeCount
      congr 1
      refine (Finset.card_equiv (h.insertions τ) fun g => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.joins_apply]
      rcases P g with u | u <;> rfl
    have hint : configurationIntegral oM oN (graphIntegrand V G' τ l' (h.joins τ P)) =
        configurationIntegral oM oN (graphIntegrand V G τ l P) := by
      rw [← configurationIntegral_cast oM oN h.boundaryCount_eq (graphIntegrand V G τ l P)]
      exact congrArg _ (funext fun x => funext fun y => funext fun w =>
        h.graphIntegrand_eq hincl hone hP x y w)
    simp only [graphWeight, hint, hedge,
      ← (finCongr h.boundaryCount_eq.symm).prod_comp
        fun b => blockConstant n (blockAt G' l' b).1 (blockAt G' l' b).2.length,
      ← (finCongr h.boundaryCount_eq.symm).sum_comp
        fun b => ((blockAt G' l' b).2.length : ℤ), finCongr_apply, h.blockAt_eq]

end QuantisationTheory.BVBFV
