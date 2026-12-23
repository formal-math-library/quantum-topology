/-
The fibre of a collapse for an interaction with constant coefficients.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces

/-!
# Fibre integrands with constant coefficients

For an interaction whose coefficients are constant functions the limit of the integrand of a
collapse at an interior point is the product of the constants with the product of the limit forms
of the edges.

## Main definitions

* `QuantisationTheory.BVBFV.Union.joinEdges`: the vertices of the internal edges, `A`-end first.

## Main results

* `QuantisationTheory.BVBFV.Union.limUnder_hiddenFaceIntegrand`: **the limit.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι}

/-- The vertex of an insertion of a subgraph without boundary vertices. -/
def insertionVertex {k : ℕ} {τ : Fin k → V.Monomial}
    (h : HalfEdge V G τ ([] : List (G.variables ι).Point)) : Fin k :=
  Sum.elim (fun g => g.1) (fun g => (g.1 : Fin 0).elim0) h

/-- The vertices of the internal edges of a subgraph, `A`-end first, in order. -/
def joinEdges {k : ℕ} (τ : Fin k → V.Monomial)
    (Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))) : List (Fin k × Fin k) :=
  (insertionList V G τ ([] : List (G.variables ι).Point)).filterMap fun h =>
    match Q h, h.field with
    | some h', Sum.inl _ => some (insertionVertex h, insertionVertex h')
    | _, _ => none

/-- Internal edges join distinct vertices. -/
theorem joinEdges_loopless {k : ℕ} {τ : Fin k → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ [] Q) : ∀ e ∈ joinEdges τ Q, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨h, -, he⟩ := List.mem_filterMap.1 he
  rcases hh : Q h with _ | h'
  · rw [hh] at he; simp at he
  rw [hh] at he
  rcases hf : h.field with i | i <;> rw [hf] at he
  · obtain rfl : (insertionVertex h, insertionVertex h') = e := Option.some.inj he
    rcases h with g | g
    swap
    · exact (g.1 : Fin 0).elim0
    rcases h' with g' | g'
    swap
    · exact (g'.1 : Fin 0).elim0
    exact (hQ _ _ hh).2.2 g g' rfl rfl
  · simp at he

/-- **The limit of the integrand of a collapse** for constant coefficients. -/
theorem limUnder_hiddenFaceIntegrand {j : ℕ} {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    {τ : Fin (j + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ [] Q) {x : P.M} {ε : ℝ} {u : ConfigurationVector n j 1}
    (hu : u ∈ interiorDomain ε)
    {β : Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ}
    (hlim : ∀ a b, interiorRelative ε u a ≠ interiorRelative ε u b →
      Tendsto (fun t =>
        (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
          from G.eta (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
          ).compContinuousLinearMap
          ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
              (0, u)).prod
          (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
              (0, u))))
        (𝓝[>] 0) (𝓝 (β (a, b))))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q x ε v t u) =
      ((List.finRange (j + 2)).map fun w => c (τ w)).prod *
        wedgeValue ((joinEdges τ Q).map fun e => (⟨n, β e⟩ : HomForm (InteriorSpace n j)))
          (Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
            fun i => (0, interiorFrame n j i)) := by
  classical
  set es := joinEdges τ Q with hes
  let η : ℝ → Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ := fun t e =>
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
      from G.eta (interiorPoints x ε t (0, u) e.1, interiorPoints x ε t (0, u) e.2)
      ).compContinuousLinearMap
      ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z e.1)
          (0, u)).prod
      (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z e.2) (0, u)))
  have hfactor : ∀ t : ℝ,
      ((internalFactors V G τ ([] : List (G.variables ι).Point) Q
        (interiorPoints x ε t (0, u)) (fun b => b.elim0)).map fun f =>
        (⟨f.1.1, f.1.2.compContinuousLinearMap
          ((ContinuousLinearMap.pi fun w =>
            (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z w)
                (0, u))).prod 0)⟩ : HomForm (InteriorSpace n j))) =
      ((List.finRange (j + 2)).map fun w =>
        (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (InteriorSpace n j) (Fin 0) (c (τ w))⟩ :
          HomForm (InteriorSpace n j))) ++ es.map fun e => ⟨n, η t e⟩ := by
    intro t
    rw [internalFactors, List.map_append]
    congr 1
    · rw [vertexFactors, List.map_append, List.map_map]
      refine (List.append_nil _).trans (List.map_congr_left fun w _ => ?_)
      simp only [Function.comp_apply]
      refine (congrArg (fun z : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
        ((z.comp ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _))).comp
          (((ContinuousLinearMap.pi fun w =>
            (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z w)
                (0, u))).prod 0) : InteriorSpace n j →L[ℝ]
            ConfigurationVector n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point)))))
        (hc (τ w) (interiorPoints x ε t (0, u) w))).trans ?_
      exact Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun _ => rfl))
    · rw [hes, joinEdges, List.map_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun h _ => ?_
      rcases Q h with _ | g
      · rfl
      · rcases h with h | h
        swap
        · exact (h.1 : Fin 0).elim0
        rcases g with g | g
        swap
        · exact (g.1 : Fin 0).elim0
        rcases (HalfEdge.field (G := G) (Sum.inl h)) with i | i <;> rfl
  refine Tendsto.limUnder_eq ?_
  have hval : ∀ t, hiddenFaceIntegrand V G τ Q x ε v t u =
      ((List.finRange (j + 2)).map fun w => c (τ w)).prod *
        wedgeValue (es.map fun e => (⟨n, η t e⟩ : HomForm (InteriorSpace n j)))
          (Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
            fun i => (0, interiorFrame n j i)) := fun t => by
    rw [← wedgeValue_constants_append, ← hfactor]
    rfl
  simp only [hval]
  refine Tendsto.const_mul _ ?_
  let A : ℝ → Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ := fun t e =>
    if e ∈ es then η t e else 0
  let A₀ : Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ := fun e =>
    if e ∈ es then β e else 0
  have hA : Tendsto A (𝓝[>] 0) (𝓝 A₀) := by
    refine tendsto_pi_nhds.2 fun e => ?_
    by_cases he : e ∈ es
    · simp only [A, A₀, if_pos he]
      exact hlim e.1 e.2 (hu.ne (joinEdges_loopless hQ e he))
    · simp only [A, A₀, if_neg he]
      exact tendsto_const_nhds
  have hcont := continuousOn_wedgeValue (V := InteriorSpace n j) (s := univ) es (fun _ => n)
    (fun B : Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ => B)
    (fun e _ => (continuous_apply e).continuousOn)
    (fun _ => Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
      fun i => (0, interiorFrame n j i)) continuousOn_const
  have hlim' := ((continuousOn_univ.1 hcont).tendsto A₀).comp hA
  have h1 : ∀ t, es.map (fun e => (⟨n, η t e⟩ : HomForm (InteriorSpace n j))) =
      es.map fun e => ⟨n, A t e⟩ := fun t =>
    List.map_congr_left fun e he => by simp only [A, if_pos he]
  have h2 : es.map (fun e => (⟨n, β e⟩ : HomForm (InteriorSpace n j))) =
      es.map fun e => ⟨n, A₀ e⟩ := List.map_congr_left fun e he => by simp only [A₀, if_pos he]
  rw [h2]
  simp only [h1]
  exact hlim'

end QuantisationTheory.BVBFV.Union
