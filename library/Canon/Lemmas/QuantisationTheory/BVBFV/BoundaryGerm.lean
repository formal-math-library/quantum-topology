/-
The boundary operator of a propagator depends only on its germ at the boundary.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.FaceGerm

/-!
# The germ of a propagator at the boundary

A boundary face is a limit of values of the propagator at distinct points that move to one point
of the boundary.  So two forms that agree off the diagonal near every such pair have the same
boundary operator and the same master equation, without any smoothness.

## Main results

* `QuantisationTheory.BVBFV.BoundaryGerm.boundaryFaceForm_congr`: the form of a face.
* `QuantisationTheory.BVBFV.BoundaryGerm.boundaryOperator_congr`: the boundary operator.
* `QuantisationTheory.BVBFV.BoundaryGerm.masterOperator_congr`: the operator of the master equation.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3
-- the fields and points of insertions agree for two propagators only by unfolding their matchers
set_option smartUnfolding false

noncomputable section

namespace QuantisationTheory.BVBFV.BoundaryGerm

variable {n : ℕ} {P : PolarisedManifold n}

/-- Two forms on pairs of points agree off the diagonal near each point of the diagonal of the
boundary. -/
def AgreeNearBoundary (η η' : P.PairForm n) : Prop :=
  ∀ y : P.N, ∀ᶠ z in 𝓝 (P.incl y, P.incl y), z.1 ≠ z.2 → η z = η' z

section Faces

variable {k' : ℕ} {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
  {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)} {η η' : P.PairForm n}
  (hincl : G.incl = P.incl) (hPj : IsJoining V G τ S Pj) (hη : AgreeNearBoundary η η')

include hincl hPj hη

/-- At small positive scales the two forms give the same integrand of a collapse. -/
theorem eventually_integrand_eq {q : ℕ} (y : P.N) (v : Fin q → EuclideanSpace ℝ (Fin n))
    {u : ConfigurationVector n k' (boundaryCount G S)}
    (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      boundaryFaceIntegrand V { G with eta := η } S τ Pj y v t u =
        boundaryFaceIntegrand V { G with eta := η' } S τ Pj y v t u := by
  have hedge : ∀ h : HalfEdge V G τ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h', Pj h = some h' →
      η (h.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2,
          h'.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2) =
        η' (h.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2,
          h'.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2) := by
    intro h
    rcases hh : Pj h with _ | h'
    · exact .of_forall fun t g hg => by simp at hg
    have hpair : Tendsto (fun t => (collapseMap y G t h.vertex ((0 : EuclideanSpace ℝ (Fin n)), u),
        collapseMap y G t h'.vertex ((0 : EuclideanSpace ℝ (Fin n)), u))) (𝓝[>] (0 : ℝ))
        (𝓝 (P.incl y, P.incl y)) :=
      (tendstoWithDeriv_collapse (y := y) hincl hu.1 h.vertex).1.prodMk_nhds
        (tendstoWithDeriv_collapse (y := y) hincl hu.1 h'.vertex).1
    filter_upwards [hpair.eventually (hη y),
      eventually_collapseMap_ne hincl hu (y := y) ((hPj h h' hh).2.vertex_ne)] with t ht hne g hg
    obtain rfl : h' = g := Option.some_injective _ hg
    have hpt : ∀ g : HalfEdge V G τ S,
        g.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2 =
          collapseMap y G t g.vertex ((0 : EuclideanSpace ℝ (Fin n)), u) := fun g => by
      rw [HalfEdge.point_eq]
      rcases g.vertex with v | b
      · rfl
      · simp [configurationPoint, collapseMap, FaceGraph.movingPoint, hincl]
    rw [hpt, hpt]
    exact ht hne
  filter_upwards [eventually_all.2 hedge] with t ht
  unfold boundaryFaceIntegrand internalFactors
  refine congrArg (fun L : List (Factor n (k' + 1) (boundaryCount G S) S.length) => wedgeValue
    (L.map fun f => (⟨f.1.1, f.1.2.compContinuousLinearMap (collapseDeriv G y t (0, u))⟩ :
      HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))))
    (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i))) (congrArg₂ (· ++ ·) rfl ?_)
  refine List.filterMap_congr fun h _ => ?_
  rcases hh : Pj h with _ | h'
  · rfl
  · rcases hf : HalfEdge.field (G := { G with eta := η }) h with i | i <;>
      simp only [show HalfEdge.field (G := { G with eta := η' }) h = _ from hf]
    on_goal 2 => rfl
    exact congrArg some (Prod.ext (sigma_comp_congr
      (congrArg (Sigma.mk (β := fun q => (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ) n) (ht h _ hh)) rfl) rfl)

omit hincl hPj hη in
/-- The sign of the parameters of a collapse does not see the propagator. -/
theorem internalParity_congr (y : P.N) :
    internalParity V { G with eta := η } S τ Pj y =
      internalParity V { G with eta := η' } S τ Pj y := by
  unfold internalParity internalFactors
  rw [parameterSign_eq_dataSign, parameterSign_eq_dataSign, List.map_append, List.map_append,
    List.map_filterMap, List.map_filterMap]
  refine congrArg (dataSign _) (congrArg₂ (· ++ ·) rfl (List.filterMap_congr fun h _ => ?_))
  rcases Pj h with _ | h'
  · rfl
  · rcases hf : HalfEdge.field (G := { G with eta := η }) h with i | i <;>
      simp only [show HalfEdge.field (G := { G with eta := η' }) h = _ from hf] <;> rfl

/-- **The form of a boundary face depends only on the germ off the diagonal.** -/
theorem boundaryFaceForm_congr (inA : Bool) (oN : Manifold.Orientation (𝓡 n) P.N) :
    boundaryFaceForm V { G with eta := η } S τ Pj oN inA =
      boundaryFaceForm V { G with eta := η' } S τ Pj oN inA := by
  funext y
  unfold boundaryFaceForm
  congr 1
  refine congrArg formOfValues (funext fun v => congrArg₂ (· * ·)
    (congrArg (fun s : ℤˣ => (((sortingSign (actionOrder V G τ S
        (collapsedRank V G τ S Pj HalfEdge.position)) * s : ℤˣ) : ℤ) : ℝ) *
      relativeSign oN y (k' + boundaryCount G S)) (internalParity_congr y)) ?_)
  refine setIntegral_congr_fun isOpen_relativeDomain.measurableSet fun u hu => ?_
  exact congrArg lim (Filter.map_congr (eventually_integrand_eq hincl hPj hη y v hu))

end Faces

section Operators

variable {ι : Type} [Fintype ι] {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
  {η η' : P.PairForm n} (hincl : G.incl = P.incl) (hη : AgreeNearBoundary η η')
  (oN : Manifold.Orientation (𝓡 n) P.N)

include hincl hη

omit [Fintype ι] in
/-- The terms of `Ω_pert` agree. -/
theorem collapseTerm_congr (k' : ℕ) (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) : collapseTerm V { G with eta := η } oN k' F l =
      collapseTerm V { G with eta := η' } oN k' F l := by
  classical
  unfold collapseTerm
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A _ =>
    Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_congr ?_ fun Pj hP => ?_
  · rfl
  have hj : IsJoining V G τ (((List.finRange l.length).filter fun a => a ∈ A).map l.get) Pj :=
    ((@Finset.mem_filter _ _ (_) _ _).1 hP).2.1
  exact congrArg (fun σ => _ * collapsedValue G oN inA _ _ σ F _)
    (boundaryFaceForm_congr hincl hj hη inA oN)

omit [Fintype ι] in
/-- **The boundary operator depends only on the germ of the propagator.** -/
theorem boundaryOperator_congr (F : List (G.variables ι).Point → StateRing) :
    boundaryOperator V { G with eta := η } oN F = boundaryOperator V { G with eta := η' } oN F := by
  have h0 : ∀ (l pre : List (G.variables ι).Point),
      boundaryDeRhamAux { G with eta := η } F pre l =
        boundaryDeRhamAux { G with eta := η' } F pre l := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      exact fun pre => congrArg₂ (· + ·) rfl (ih _)
  funext l
  refine congrArg₂ (· + ·) (congrArg (_ * ·) (h0 l [])) ?_
  unfold perturbativeBoundaryOperator
  refine congrArg PowerSeries.mk (funext fun K => Finset.sum_congr rfl fun k' _ => ?_)
  exact congrArg _ (collapseTerm_congr hincl hη oN k' F l)

/-- The operator of the master equation depends only on the germ. -/
theorem masterOperator_congr (F : List (G.variables ι).Point → StateRing) :
    masterOperator V { G with eta := η } oN F = masterOperator V { G with eta := η' } oN F :=
  congrArg₂ (· + ·) rfl (boundaryOperator_congr hincl hη oN F)

omit hincl hη in
/-- Operators with equal values have the same formal images. -/
theorem isFormalImage_congr {W : GradedSpace}
    {T T' : (List W.Point → StateRing) → List W.Point → StateRing} (h : ∀ F, T F = T' F)
    (F F' : List W.Point → LaurentSeries ℂ) : IsFormalImage T F F' ↔ IsFormalImage T' F F' := by
  rw [show T = T' from funext h]

end Operators

end QuantisationTheory.BVBFV.BoundaryGerm

end
