/-
Graphs that cross between the pieces of a disjoint union.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionLocality
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductValue
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.PairForms
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionForms

/-!
# What vanishes between the pieces of a disjoint union

The propagator of a union space vanishes between the pieces and the variables of one piece have
forms vanishing on the other, so the integrand of a graph vanishes as soon as an edge, a leaf or
a boundary vertex crosses.

## Main results

* `QuantisationTheory.BVBFV.Union.propagator_left_right`, `propagator_right_left`
* `QuantisationTheory.BVBFV.Union.residualForm_eq_zero_right`, `boundaryForm_eq_zero_right`
* `QuantisationTheory.BVBFV.Union.graphIntegrand_eq_zero_of_edge`,
  `graphIntegrand_eq_zero_of_leaf`, `graphIntegrand_eq_zero_of_vertex`
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV.ProductValue

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

section Graph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point} {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {x : Fin k → M} {y : Fin (boundaryCount G l) → N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An integrand with a vanishing factor vanishes. -/
theorem graphIntegrand_eq_zero_of_factor {f : Factor n k (boundaryCount G l) l.length}
    (hf : f ∈ graphFactors V G τ l P x y) (h0 : f.1.2 = 0)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w = 0 := by
  rw [graphIntegrand, QuantisationTheory.BVBFV.Union.wedgeValue_eq_zero_of_mem
    (List.mem_map.2 ⟨f, hf, rfl⟩) h0, Complex.ofReal_zero, mul_zero]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every insertion is listed. -/
theorem mem_insertionList_all (g : HalfEdge V G τ l) : g ∈ insertionList V G τ l := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · exact List.mem_append_left _ (List.mem_flatMap.2
      ⟨v, List.mem_finRange _, List.mem_map.2 ⟨p, List.mem_finRange _, rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.2
      ⟨b, List.mem_finRange _, List.mem_map.2 ⟨p, List.mem_finRange _, rfl⟩⟩)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An edge between points where the propagator vanishes in both orders. -/
theorem graphIntegrand_eq_zero_of_edge (hP : IsGraph V G τ l P) {g g' : HalfEdge V G τ l}
    (he : P g = Sum.inl g')
    (h : G.eta (g.point x y, g'.point x y) = 0) (h' : G.eta (g'.point x y, g.point x y) = 0)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w = 0 := by
  have key : ∀ u u' : HalfEdge V G τ l, P u = Sum.inl u' → (∃ i, u.field = Sum.inl i) →
      G.eta (u.point x y, u'.point x y) = 0 → graphIntegrand V G τ l P x y w = 0 := by
    rintro u u' hu ⟨i, hi⟩ h0
    refine graphIntegrand_eq_zero_of_factor (f := (u.edgeForm x y u', none))
      (List.mem_append_right _ (List.mem_filterMap.2 ⟨u, mem_insertionList_all u, ?_⟩)) ?_ w
    · simp only [HalfEdge.factor, hu, hi]
    · show ContinuousAlternatingMap.compContinuousLinearMap _ _ = 0
      rw [h0]
      exact ContinuousAlternatingMap.ext fun v => rfl
  rcases (hP.1 g g' he).2.1 with ⟨i, hi, -⟩ | ⟨i, -, hi⟩
  · exact key g g' he ⟨i, hi⟩ h
  · exact key g' g (hP.1 g g' he).1 ⟨i, hi⟩ h'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A leaf at a point where its residual field vanishes. -/
theorem graphIntegrand_eq_zero_of_leaf {g : HalfEdge V G τ l} {a : Fin l.length}
    (he : P g = Sum.inr a) (h : (residualForm a (g.point x y)).2 = 0)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w = 0 := by
  refine graphIntegrand_eq_zero_of_factor (f := (⟨(residualForm a (g.point x y)).1,
      (residualForm a (g.point x y)).2.compContinuousLinearMap (g.pointDeriv y)⟩, some a))
    (List.mem_append_right _ (List.mem_filterMap.2 ⟨g, mem_insertionList_all g, ?_⟩)) ?_ w
  · simp only [HalfEdge.factor, he]
  · show ContinuousAlternatingMap.compContinuousLinearMap _ _ = 0
    rw [h]
    exact ContinuousAlternatingMap.ext fun v => rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary vertex at a point where its field vanishes. -/
theorem graphIntegrand_eq_zero_of_vertex {b : Fin (boundaryCount G l)}
    (h : (boundaryForm ((boundaryPositions G l).get b) (y b)).2 = 0)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w = 0 := by
  refine graphIntegrand_eq_zero_of_factor (f := (⟨(boundaryForm ((boundaryPositions G l).get b) (y b)).1,
      (boundaryForm ((boundaryPositions G l).get b) (y b)).2.compContinuousLinearMap
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
      some ((boundaryPositions G l).get b)))
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨b, List.mem_finRange _, rfl⟩))) ?_ w
  show ContinuousAlternatingMap.compContinuousLinearMap _ _ = 0
  rw [h]
  exact ContinuousAlternatingMap.ext fun v => rfl

end Graph

section Union

variable {n : ℕ} {ι : Type} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  [IsEmpty G.S] {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂} {W : ResidualSpace P}
  {r : W.Res ≃ W₁.Res ⊕ W₂.Res} (hW : IsUnionSpace G W₁ W₂ W r)

include hW

/-- The propagator vanishes from the first piece to the second. -/
theorem propagator_left_right (a : P₁.M) (b : P₂.M) :
    W.propagator ((G.fold ∘ Sum.inl) a, (G.fold ∘ Sum.inr) b) = 0 :=
  eq_zero_of_pullback_apply_eq_zero (f := Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inr))
    (x := (a, b)) (surjective_mfderiv_prodMap G.contMDiff_fold_inl G.contMDiff_fold_inr
      (bijective_mfderiv_left G a).surjective (bijective_mfderiv_right G b).surjective)
    (congrFun hW.2.2.2.2.2.2.2.1 (a, b))

/-- The propagator vanishes from the second piece to the first. -/
theorem propagator_right_left (a : P₁.M) (b : P₂.M) :
    W.propagator ((G.fold ∘ Sum.inr) b, (G.fold ∘ Sum.inl) a) = 0 :=
  eq_zero_of_pullback_apply_eq_zero (f := Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl))
    (x := (b, a)) (surjective_mfderiv_prodMap G.contMDiff_fold_inr G.contMDiff_fold_inl
      (bijective_mfderiv_right G b).surjective (bijective_mfderiv_left G a).surjective)
    (congrFun hW.2.2.2.2.2.2.2.2 (b, a))

variable {l : List (W.gaugeData.variables ι).Point} (a : Fin l.length)

/-- The residual field of a coordinate of the first piece vanishes on the second. -/
theorem residualForm_eq_zero_right
    (h : IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G (l.get a)) (b : P₂.M) :
    (residualForm (G := W.gaugeData) a ((G.fold ∘ Sum.inr) b)).2 = 0 := by
  unfold residualForm
  generalize hz : l.get a = z
  rw [hz] at h
  obtain ⟨⟨c, i, s⟩ | _, v⟩ := z
  · have hs : (r s).isLeft = true := h
    obtain ⟨s', hs'⟩ := Sum.isLeft_iff.1 hs
    have hsurj := (bijective_mfderiv_right G b).surjective
    cases c
    · have e := (hW.2.2.2.1 s).2 b
      rw [hs', Sum.elim_inl] at e
      have hp := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      exact (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ =>
        (show ℝ from v) • z) (eq_zero_of_pullback_apply_eq_zero hsurj hp)).trans
          (ContinuousAlternatingMap.ext fun _ => mul_zero _)
    · have e := (hW.2.2.1 s).2 b
      rw [hs', Sum.elim_inl] at e
      have hp := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      exact (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ =>
        (show ℝ from v) • z) (eq_zero_of_pullback_apply_eq_zero hsurj hp)).trans
          (ContinuousAlternatingMap.ext fun _ => mul_zero _)
  · rfl

/-- The residual field of a coordinate of the second piece vanishes on the first. -/
theorem residualForm_eq_zero_left
    (h : IsOfPiece Sum.isRight (fun s => (r s).isRight) G (l.get a)) (b : P₁.M) :
    (residualForm (G := W.gaugeData) a ((G.fold ∘ Sum.inl) b)).2 = 0 := by
  unfold residualForm
  generalize hz : l.get a = z
  rw [hz] at h
  obtain ⟨⟨c, i, s⟩ | _, v⟩ := z
  · have hs : (r s).isRight = true := h
    obtain ⟨s', hs'⟩ := Sum.isRight_iff.1 hs
    have hsurj := (bijective_mfderiv_left G b).surjective
    cases c
    · have e := (hW.2.2.2.1 s).1 b
      rw [hs', Sum.elim_inr] at e
      have hp := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      exact (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ =>
        (show ℝ from v) • z) (eq_zero_of_pullback_apply_eq_zero hsurj hp)).trans
          (ContinuousAlternatingMap.ext fun _ => mul_zero _)
    · have e := (hW.2.2.1 s).1 b
      rw [hs', Sum.elim_inr] at e
      have hp := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      exact (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ =>
        (show ℝ from v) • z) (eq_zero_of_pullback_apply_eq_zero hsurj hp)).trans
          (ContinuousAlternatingMap.ext fun _ => mul_zero _)
  · rfl

omit hW

/-- A composite field of the first piece vanishes on the boundary of the second. -/
theorem boundaryForm_eq_zero_right
    (h : IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G (l.get a)) (y : P₂.N) :
    (boundaryForm (G := W.gaugeData) a (boundaryRight G y)).2 = 0 := by
  unfold boundaryForm
  generalize hz : l.get a = z
  rw [hz] at h
  obtain ⟨_ | ⟨inA, I, q⟩, v⟩ := z
  · rfl
  · exact h (boundaryRight G y) (by rw [outer_boundaryRight]; rfl)

/-- A composite field of the second piece vanishes on the boundary of the first. -/
theorem boundaryForm_eq_zero_left
    (h : IsOfPiece Sum.isRight (fun s => (r s).isRight) G (l.get a)) (y : P₁.N) :
    (boundaryForm (G := W.gaugeData) a (boundaryLeft G y)).2 = 0 := by
  unfold boundaryForm
  generalize hz : l.get a = z
  rw [hz] at h
  obtain ⟨_ | ⟨inA, I, q⟩, v⟩ := z
  · rfl
  · exact h (boundaryLeft G y) (by rw [outer_boundaryLeft]; rfl)

end Union

end QuantisationTheory.BVBFV.Union
