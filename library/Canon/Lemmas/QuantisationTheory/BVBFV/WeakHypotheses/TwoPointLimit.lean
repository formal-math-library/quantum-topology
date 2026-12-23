/-
The limit of the integrand of two collapsing points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdge

/-!
# The integrand at the collapse of two points

`BVBFV.hiddenFaceIntegral_eq_edgeForms` gives the integral over the directions of two colliding
points.  Here the limit itself is computed at each direction, as the integrability of sums over
subgraphs needs.

## Main results

* `QuantisationTheory.BVBFV.limUnder_hiddenFaceIntegrand_two`: **the limit at a direction.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **The limit of the product of two points at a direction**: the coefficients and the limit
forms of the edges. -/
theorem limUnder_hiddenFaceIntegrand_two {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsEdgeLimit G p α) {τ : Fin (0 + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (ends : HalfEdge V G τ ([] : List (G.variables ι).Point) → Fin (0 + 2) × Fin (0 + 2))
    (hends : ∀ g ∈ (insertionList V G τ ([] : List (G.variables ι).Point)).filter
      (isInternalHead Q), (ends g).1 ≠ (ends g).2 ∧ ∃ a b, g = Sum.inl ⟨(ends g).1, a⟩ ∧
        Q g = some (Sum.inl ⟨(ends g).2, b⟩))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) {ε : ℝ} (hε : ε ≠ 0)
    (u : ConfigurationVector n 0 1) :
    (limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q p ε v t u) =
      wedgeValue ([V.coeffAt (τ 0) p, V.coeffAt (τ 1) p].map
          (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
          ((insertionList V G τ ([] : List (G.variables ι).Point)).filter (isInternalHead Q)).map
            fun g => interiorEdgeForm α ε u (ends g))
          (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i)) := by
  let e : Fin (0 + 2) ⊕ Fin 0 ≃ Fin (0 + 2) := Equiv.sumEmpty _ _
  let H : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      HomForm (InteriorSpace n 0) :=
    Sum.elim (Sum.elim (fun i => (V.coeffAt (τ i) p).comp (ContinuousLinearMap.fst ℝ _ _))
      fun b => b.elim0) fun g => interiorEdgeForm α ε u (ends g)
  let F := fun (t : ℝ) (a : GraphSlot V G (fun i => τ (e (Sum.inl i)))
      ([] : List (G.variables ι).Point)) => (⟨slotDegree (innerTarget e (τ := τ) Q) a,
    innerFormAt e Q (interiorPoints p ε t (0, u)) (interiorPointsDeriv p ε t u) a⟩ :
      HomForm (InteriorSpace n 0))
  have hF : ∀ a ∈ innerFactorSlots e (τ := τ) Q, TendstoFactor (𝓝[>] 0) (F · a) (H a) := by
    intro a ha
    simp only [innerFactorSlots, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩
    · exact tendstoFactor_mk (((tendstoWithDeriv_interiorPoints hp ε u i).tendsto_pullback
        (((V.isSmooth _ p).continuousOn _ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin p))).congr fun _ => rfl)
    · obtain ⟨hne, a, b, -, hQg⟩ := hends g hg
      have hu : u ∈ interiorDomain (n := n) (j := 0) ε :=
        interiorDomain_two_eq_univ hε ▸ mem_univ u
      refine ⟨n, _, _, hα ε u (ends g).1 (ends g).2 (hu.ne hne), rfl,
        Eventually.of_forall fun t => ?_⟩
      show (⟨insertionDegree (innerTarget e (τ := τ) Q g),
        (insertionFormAt (interiorPoints p ε t (0, u))
          (fun b : Fin (boundaryCount G ([] : List (G.variables ι).Point)) => b.elim0) g
          (innerTarget e (τ := τ) Q g)).compContinuousLinearMap
            (interiorPointsDeriv p ε t u)⟩ : HomForm (InteriorSpace n 0)) = _
      rw [show innerTarget e (τ := τ) Q g = Sum.inl (Sum.inl ⟨(ends g).2, b⟩) from
        congrArg Sum.inl (congrArg (Option.getD · g) hQg)]
      obtain ⟨a', b', hga, -⟩ := (hends g hg).2
      generalize (ends g).1 = d at a' hga ⊢
      subst hga
      rfl
  refine ((tendsto_wedgeValue_map _ hF _).congr fun t =>
    (hiddenFaceIntegrand_eq e (τ := τ) (Q := Q) p ε v t u).symm).limUnder_eq.trans ?_
  refine congrArg (wedgeValue · _) ?_
  exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (List.map_map.trans rfl))

end QuantisationTheory.BVBFV
