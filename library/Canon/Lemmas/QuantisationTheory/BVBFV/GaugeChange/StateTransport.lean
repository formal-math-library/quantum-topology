/-
The state sees only the propagator and the forms of the variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.VertexFreeTransport

/-!
# Gauge data with one propagator and matching lists

For two gauge data on one boundary map with one propagator, the states on matching lists agree to
every order: the graphs, their signs and their integrands correspond.

## Main results

* `QuantisationTheory.BVBFV.HaveSameForms.graphIntegrand_eq_of_eta`
* `QuantisationTheory.BVBFV.feynmanState_eq_of_haveSameForms`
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
  {k : ℕ} {τ : Fin k → V.Monomial}
  (h : HaveSameForms l l')

include h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Insertions may be joined alike. -/
theorem HaveSameForms.canJoin_iff (g u : HalfEdge V G τ l) :
    (h.insertions τ g).CanJoin (h.insertions τ u) ↔ g.CanJoin u := by
  simp only [HalfEdge.CanJoin, h.field_insertions]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => ?_
  rcases g with g | g <;> rcases u with u | u <;> simp [HaveSameForms.insertions]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Graphs correspond to graphs, with any number of vertices. -/
theorem HaveSameForms.isGraph_joins_iff (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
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
    · obtain ⟨e', hj⟩ := hP.1 _ _ ((hinl g u).2 e)
      exact ⟨(hinl u g).1 e', (h.canJoin_iff g u).1 hj⟩
    · obtain ⟨g', hg, hu⟩ := hP.2.2 (Fin.cast h.length_eq a) ((h.block a).trans ha)
      obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      exact ⟨g, (hinr g a).1 hg, fun u eu => (h.insertions τ).injective (hu _ ((hinr u a).2 eu))⟩
  · intro hP
    refine ⟨fun g' u' e => ?_, fun g' a' e => ?_, fun a' ha => ?_⟩
    · obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      obtain ⟨u, rfl⟩ := (h.insertions τ).surjective u'
      obtain ⟨e', hj⟩ := hP.1 g u ((hinl g u).1 e)
      exact ⟨(hinl u g).2 e', (h.canJoin_iff g u).2 hj⟩
    · obtain ⟨g, rfl⟩ := (h.insertions τ).surjective g'
      obtain ⟨a, rfl⟩ := (finCongr h.length_eq).surjective a'
      exact (h.canBeLeaf_iff g a).2 (hP.2.1 g a ((hinr g a).1 e))
    · obtain ⟨a, rfl⟩ := (finCongr h.length_eq).surjective a'
      obtain ⟨g, hg, hu⟩ := hP.2.2 a ((h.block a).symm.trans ha)
      refine ⟨h.insertions τ g, (hinr g a).2 hg, fun u' eu => ?_⟩
      obtain ⟨u, rfl⟩ := (h.insertions τ).surjective u'
      rw [hu u ((hinr u a).1 eu)]

variable (hincl : G'.incl = G.incl)

include hincl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A corresponding insertion lies at the same point. -/
theorem HaveSameForms.point_insertions (g : HalfEdge V G τ l) (x : Fin k → M)
    (y : Fin (boundaryCount G' l') → N) :
    (h.insertions τ g).point x y =
      g.point x (y ∘ Fin.cast h.boundaryCount_eq.symm) := by
  rcases g with g | g
  · rfl
  · show G'.incl _ = G.incl _
    rw [hincl]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of the position of a corresponding insertion. -/
theorem HaveSameForms.pointDeriv_insertions (g : HalfEdge V G τ l)
    (y : Fin (boundaryCount G' l') → N) :
    (h.insertions τ g).pointDeriv y =
      (g.pointDeriv (y ∘ Fin.cast h.boundaryCount_eq.symm)).comp
        (configurationCast n k h.boundaryCount_eq) := by
  rcases g with g | g
  · rfl
  · show (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) G'.incl _).comp _ = _
    rw [hincl]
    rfl

variable (heta : G'.eta = G.eta)

include heta

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factors of corresponding graphs, with any bulk vertices. -/
theorem HaveSameForms.graphFactors_eq_of_eta
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G' l') → N) :
    graphFactors V G' τ l' (h.joins τ P) x y =
      (graphFactors V G τ l P x (y ∘ Fin.cast h.boundaryCount_eq.symm)).map fun f =>
        (HomForm.comp f.1 (configurationCast n k h.boundaryCount_eq),
          f.2.map (Fin.cast h.length_eq)) := by
  rw [graphFactors, graphFactors, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [vertexFactors, List.map_append]
    refine congrArg₂ (· ++ ·) (Eq.trans ?_ (List.map_map ..).symm) ?_
    · rfl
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
    simp only [Function.comp_apply, HalfEdge.factor, h.joins_apply, h.field_insertions]
    rcases P g with u | a
    · rcases g.field with i | i <;> simp only [Sum.map_inl, Option.map_some, Option.map_none]
      refine congrArg some (Prod.ext ?_ rfl)
      rw [HalfEdge.edgeForm, HalfEdge.edgeForm, h.point_insertions hincl g x y,
        h.point_insertions hincl u x y, h.pointDeriv_insertions hincl g y,
        h.pointDeriv_insertions hincl u y, heta]
      rfl
    · simp only [Sum.map_inr, Option.map_some]
      refine congrArg some (Prod.ext ?_ rfl)
      refine (congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) => f.comp
        (HalfEdge.pointDeriv y (h.insertions τ g))) (h.residual a _)).trans ?_
      rw [h.point_insertions hincl g x y, h.pointDeriv_insertions hincl g y]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Corresponding integrands agree**, with any bulk vertices. -/
theorem HaveSameForms.graphIntegrand_eq_of_eta
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G' l') → N)
    (w : Fin (k * (n + 1) + boundaryCount G' l' * n) →
      ConfigurationVector n k (boundaryCount G' l')) :
    graphIntegrand V G' τ l' (h.joins τ P) x y w =
      graphIntegrand V G τ l P x (y ∘ Fin.cast h.boundaryCount_eq.symm)
        (configurationCast n k h.boundaryCount_eq ∘ w ∘
          Fin.cast (by rw [h.boundaryCount_eq])) := by
  have hrank : HalfEdge.rank (h.joins τ P) ∘ h.insertions τ = HalfEdge.rank P := funext fun g => by
    simp only [Function.comp_apply, HalfEdge.rank, h.joins_apply, h.field_insertions,
      h.boundaryCount_eq]
    rcases P g with u | u <;> rcases g.field with i | i <;>
      simp [h.position_insertions]
  have hdim : k * (n + 1) + boundaryCount G l * n = k * (n + 1) + boundaryCount G' l' * n := by
    rw [h.boundaryCount_eq]
  rw [graphIntegrand, graphIntegrand, h.actionOrder_eq, hrank,
    h.graphFactors_eq_of_eta hincl heta P,
    parameterSign_map h.length_eq h.degree _ _ (fun f _ => ⟨rfl, rfl⟩), List.map_map]
  refine congrArg₂ (fun (d : ℕ) (z : ℝ) => (((sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
    parameterSign (graphFactors V G τ l P x (y ∘ Fin.cast h.boundaryCount_eq.symm)) d : ℤˣ) : ℤ) :
      ℂ) * (z : ℂ)) hdim.symm ?_
  rw [show (Prod.fst ∘ fun f : Factor n k (boundaryCount G l) l.length =>
      (HomForm.comp f.1 (configurationCast n k h.boundaryCount_eq),
        f.2.map (Fin.cast h.length_eq))) =
        (fun f => HomForm.comp f (configurationCast n k h.boundaryCount_eq)) ∘ Prod.fst from rfl,
    wedgeValue_congr_cast _ hdim w, ← List.map_map, ← wedgeValue_map_comp]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
omit hincl heta [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Corresponding graphs have the same constant and power of `ħ`. -/
theorem HaveSameForms.graphConstant_eq
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    graphConstant (h.joins τ P) = graphConstant P ∧
      graphExponent (h.joins τ P) = graphExponent P := by
  classical
  have hedge : edgeCount V G' τ l' (h.joins τ P) = edgeCount V G τ l P := by
    unfold edgeCount
    congr 1
    refine (Finset.card_equiv (h.insertions τ) fun g => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.joins_apply]
    rcases P g with u | u <;> rfl
  simp only [graphConstant, graphExponent, hedge,
    ← (finCongr h.boundaryCount_eq.symm).prod_comp
      fun b => blockConstant n (blockAt G' l' b).1 (blockAt G' l' b).2.length,
    ← (finCongr h.boundaryCount_eq.symm).sum_comp
      fun b => ((blockAt G' l' b).2.length : ℤ), finCongr_apply, h.blockAt_eq, and_self]

/-- **The states of matching lists agree** for gauge data with one propagator. -/
theorem feynmanState_eq_of_haveSameForms :
    feynmanState V G' oM oN l' = feynmanState V G oM oN l := by
  classical
  ext1 K
  rw [coeff_feynmanState, coeff_feynmanState]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun σ _ => ?_)
  refine (Finset.sum_equiv (h.joins σ) (fun P => ?_) fun P _ => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.isGraph_joins_iff]
  · rw [graphWeight_eq, graphWeight_eq, (h.graphConstant_eq P).1, (h.graphConstant_eq P).2,
      ← configurationIntegral_cast oM oN h.boundaryCount_eq (graphIntegrand V G σ l P)]
    exact congrArg (fun z => hbarMonomial (graphConstant P * z) _)
      (congrArg _ (funext fun x => funext fun y => funext fun w =>
        (h.graphIntegrand_eq_of_eta hincl heta P x y w).symm))

end QuantisationTheory.BVBFV
