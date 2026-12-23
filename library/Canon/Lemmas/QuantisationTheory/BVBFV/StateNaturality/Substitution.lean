/-
The state under a change of residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.StateTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Entry

/-!
# The state is natural in the residual coordinates

Let two gauge data have one boundary map and one propagator, and let a linear map of degree zero
send each composite field to itself and each residual variable of the first to variables of the
second of its component, side and degree, with forms adding up to its own.  Then the state of the
first is that of the second composed with the map, and its integrals converge if those of the
second do.

The comparison takes place in gauge data that contain the variables of both.

## Main definitions

* `QuantisationTheory.BVBFV.PreservesForms`: a map of variables that keeps their kinds and forms.

## Main results

* `QuantisationTheory.BVBFV.PreservesForms.feynmanState_map`
* `QuantisationTheory.BVBFV.comap_feynmanState_of_formSums`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G G'' H : GaugeData n M N}

/-- A map of variables that keeps their words, sides, degrees and forms. -/
structure PreservesForms (e : (G.variables ι).Point → (H.variables ι).Point) : Prop where
  /-- The boundary maps are one. -/
  incl : H.incl = G.incl
  /-- The propagators are one. -/
  eta : H.eta = G.eta
  /-- Composite fields keep their words. -/
  block : ∀ z, CompositeIndex.block? (e z).1 = CompositeIndex.block? z.1
  /-- The parameters keep their degrees. -/
  degree : ∀ z, (H.variables ι).degree (e z).1 = (G.variables ι).degree z.1
  /-- Residual coordinates keep component and side. -/
  leaf : ∀ z b i, (∃ r, (e z).1 = Sum.inl (b, i, r)) ↔ ∃ r, z.1 = Sum.inl (b, i, r)
  /-- Residual fields keep their forms. -/
  residual : ∀ z x, residualForm (G := H) (l := [e z]) 0 x = residualForm (G := G) (l := [z]) 0 x
  /-- Composite fields keep their forms. -/
  boundary : ∀ z y, boundaryForm (G := H) (l := [e z]) 0 y = boundaryForm (G := G) (l := [z]) 0 y

variable {e : (G.variables ι).Point → (H.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A list and its image match. -/
theorem PreservesForms.haveSameForms (he : PreservesForms e) (l : List (G.variables ι).Point) :
    HaveSameForms l (l.map e) := by
  have hget : ∀ a : Fin l.length,
      (l.map e).get (Fin.cast (List.length_map (as := l) e).symm a) = e (l.get a) := fun a => by simp
  refine ⟨(List.length_map e).symm, fun a => ?_, fun a => ?_, fun a b i => ?_, fun a x => ?_,
    fun a y => ?_⟩
  · exact (congrArg (fun z : (H.variables ι).Point => CompositeIndex.block? z.1) (hget a)).trans
      (he.block _)
  · exact (congrArg (fun z : (H.variables ι).Point => (H.variables ι).degree z.1) (hget a)).trans
      (he.degree _)
  · rw [hget]
    exact he.leaf _ b i
  · rw [residualForm_congr (l := [e (l.get a)]) (a := 0) (hget a), he.residual]
    exact (residualForm_congr (l := [l.get a]) (a := 0) (l' := l) (a' := a) rfl x).symm
  · rw [boundaryForm_congr (l := [e (l.get a)]) (a := 0) (hget a), he.boundary]
    exact (boundaryForm_congr (l := [l.get a]) (a := 0) (l' := l) (a' := a) rfl y).symm

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The state on an image is the state on the list. -/
theorem PreservesForms.feynmanState_map (he : PreservesForms e)
    (l : List (G.variables ι).Point) :
    feynmanState V H oM oN (l.map e) = feynmanState V G oM oN l :=
  feynmanState_eq_of_haveSameForms (he.haveSameForms l) he.incl he.eta oM oN

/-- The integrals on an image converge exactly if those on the list do. -/
theorem PreservesForms.convergesAt_map (he : PreservesForms e)
    (l : List (G.variables ι).Point) :
    ConvergesAt V H oM oN (l.map e) ↔ ConvergesAt V G oM oN l := by
  have h := he.haveSameForms l
  refine forall_congr' fun k => forall_congr' fun τ => ?_
  refine (Equiv.forall_congr (h.joins τ) (fun {P} => ?_)).symm
  rw [h.isGraph_joins_iff, funext fun x => funext fun y => funext fun w =>
      h.graphIntegrand_eq_of_eta he.incl he.eta P x y w,
    isConfigurationIntegrable_cast oM oN h.boundaryCount_eq]

/-- **The state is natural in the residual coordinates**: for embeddings of the variables of both
gauge data into common ones and a linear map whose images have forms adding up. -/
theorem comap_feynmanState_of_formSums
    {eL : (G.variables ι).Point → (H.variables ι).Point} (heL : PreservesForms eL)
    {eR : (G''.variables ι).Point → (H.variables ι).Point} (heR : PreservesForms eR)
    (L : GradedMap (G.variables ι) (G''.variables ι) 0)
    (hL : ∀ x, (∃ y, L.apply x = [y] ∧ eR y = eL x) ∨
      CompositeIndex.block? x.1 = none ∧ (∀ y ∈ L.apply x, IsSameKind (eR y) (eL x)) ∧
        IsFormSum (eL x) fun j => eR ((L.apply x).get j))
    (hconv : FeynmanStateConverges V G'' oM oN) :
    FeynmanStateConverges V G oM oN ∧
      comap L (feynmanState V G'' oM oN) = feynmanState V G oM oN := by
  have key : ∀ (l : List (G.variables ι).Point) (pre : List (G''.variables ι).Point),
      ConvergesAt V H oM oN (pre.map eR ++ l.map eL) ∧
        feynmanState V H oM oN (pre.map eR ++ l.map eL) =
          comap L (fun m => feynmanState V H oM oN (pre.map eR ++ m.map eR)) l := by
    intro l
    induction l with
    | nil =>
      intro pre
      refine ⟨?_, by simp⟩
      rw [List.map_nil, List.append_nil, heR.convergesAt_map]
      exact fun k τ P hP => hconv k τ pre P hP
    | cons x l ih =>
      intro pre
      have hins : ∀ y : (G''.variables ι).Point,
          insertion y (fun m => feynmanState V H oM oN (pre.map eR ++ m.map eR)) =
            fun m => feynmanState V H oM oN ((pre ++ [y]).map eR ++ m.map eR) :=
        fun y => funext fun m => by simp [insertion]
      have hlist : ∀ y : (G''.variables ι).Point,
          (pre ++ [y]).map eR ++ l.map eL = pre.map eR ++ eR y :: l.map eL :=
        fun y => by simp
      rw [comap_cons, List.map_cons]
      simp only [hins, ← (ih _).2, hlist]
      rcases hL x with ⟨y, hy, hyx⟩ | ⟨hx, hk, hform⟩
      · rw [hy, List.map_singleton, List.sum_singleton, ← hyx]
        exact ⟨hlist y ▸ (ih (pre ++ [y])).1, rfl⟩
      · obtain ⟨hc, hs⟩ := feynmanState_eq_sum_of_isFormSum (oM := oM) (oN := oN)
          (pre.map eR) (l.map eL) ((heL.block x).trans hx) (fun j => hk _ (List.get_mem _ j))
          hform fun j => hlist ((L.apply x).get j) ▸ (ih (pre ++ [(L.apply x).get j])).1
        refine ⟨hc, hs.trans ?_⟩
        rw [← List.sum_ofFn]
        refine congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
  refine ⟨fun k τ l P hP => ?_, funext fun l => ?_⟩
  · have h := (key l []).1
    rw [List.map_nil, List.nil_append, heL.convergesAt_map] at h
    exact h k τ P hP
  · have h := (key l []).2
    simp only [List.map_nil, List.nil_append, heL.feynmanState_map, heR.feynmanState_map] at h
    exact h.symm

end QuantisationTheory.BVBFV
