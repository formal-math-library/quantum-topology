/-
Trivalent ribbon graphs with three edges are classified by their cross product weight.
-/
import Canon.Combinatorics.RibbonThreeGraph
import Canon.Lemmas.RibbonThreeGraph.Penrose

/-!
# Trivalent ribbon graphs with three edges and their weights

A trivalent ribbon graph with three edges is the planar theta graph, the twisted theta graph or
the dumbbell, up to isomorphism, and these have the cross product weights `-6`, `6` and `0`. So
such a graph is connected, and its weight determines it up to isomorphism.

## Main results

* `FockGoncharov.TrivalentRibbonGraph.IsConnected.of_equiv`: connectedness passes along an
  isomorphism.
* `FockGoncharov.TrivalentRibbonGraph.isConnected_of_fin_three`: a trivalent ribbon graph with
  three edges is connected.
* `RibbonThreeGraph.ofFinThree`: a trivalent ribbon graph with three edges as a 3-graph.
* `RibbonThreeGraph.isIso_of_penrose_eq`: 3-graphs with three edges and the same weight are
  isomorphic.
-/

namespace FockGoncharov.TrivalentRibbonGraph

section Equiv

variable {E E' : Type*}

/-- Connectedness passes along a bijection of the half-edges that respects the edges and the
rotations. -/
theorem IsConnected.of_equiv {Γ : TrivalentRibbonGraph E} {Γ' : TrivalentRibbonGraph E'}
    (h : Γ'.IsConnected) (f : E × Bool ≃ E' × Bool) (hf : ∀ d, f (otherEnd d) = otherEnd (f d))
    (hrot : ∀ d, f (Γ.rot d) = Γ'.rot (f d)) : Γ.IsConnected := by
  obtain ⟨⟨e'⟩, hpath⟩ := h
  refine ⟨⟨(f.symm (e', false)).1⟩, fun d d' => ?_⟩
  have key := Relation.ReflTransGen.lift (r := fun a b => b = Γ'.rot a ∨ b = otherEnd a)
    (p := fun a b => b = Γ.rot a ∨ b = otherEnd a) f.symm (fun a b hab => ?_) (f d) (f d')
    (hpath (f d) (f d'))
  · simpa only [Function.onFun, Equiv.symm_apply_apply] using key
  · rcases hab with rfl | rfl
    · refine Or.inl ((Equiv.symm_apply_eq f).2 ?_)
      rw [hrot, Equiv.apply_symm_apply]
    · refine Or.inr ((Equiv.symm_apply_eq f).2 ?_)
      rw [hf, Equiv.apply_symm_apply]

end Equiv

/-- A trivalent ribbon graph with three edges is connected. -/
theorem isConnected_of_fin_three (Γ : TrivalentRibbonGraph (Fin 3)) : Γ.IsConnected := by
  obtain ⟨f, hf, h | h | h⟩ := exists_equiv_of_fin_three Γ
  · exact planarTheta_isConnected.of_equiv f hf h
  · exact twistedTheta_isConnected.of_equiv f hf h
  · exact dumbbell_isConnected.of_equiv f hf h

/-- A trivalent ribbon graph with three edges and weight `-6` is the planar theta graph, up to
isomorphism. -/
theorem exists_equiv_planarTheta (Γ : TrivalentRibbonGraph (Fin 3)) (hΓ : Γ.penrose = -6) :
    ∃ f : Equiv.Perm (Fin 3 × Bool), (∀ d, f (otherEnd d) = otherEnd (f d)) ∧
      ∀ d, f (Γ.rot d) = planarTheta.rot (f d) := by
  obtain ⟨f, hf, h | h | h⟩ := exists_equiv_of_fin_three Γ
  · exact ⟨f, hf, h⟩
  · have := Γ.penrose_eq_of_equiv twistedTheta f hf h
    rw [hΓ, penrose_twistedTheta] at this
    exact absurd this (by decide)
  · have := Γ.penrose_eq_of_equiv dumbbell f hf h
    rw [hΓ, penrose_dumbbell] at this
    exact absurd this (by decide)

/-- A trivalent ribbon graph with three edges and weight `6` is the twisted theta graph, up to
isomorphism. -/
theorem exists_equiv_twistedTheta (Γ : TrivalentRibbonGraph (Fin 3)) (hΓ : Γ.penrose = 6) :
    ∃ f : Equiv.Perm (Fin 3 × Bool), (∀ d, f (otherEnd d) = otherEnd (f d)) ∧
      ∀ d, f (Γ.rot d) = twistedTheta.rot (f d) := by
  obtain ⟨f, hf, h | h | h⟩ := exists_equiv_of_fin_three Γ
  · have := Γ.penrose_eq_of_equiv planarTheta f hf h
    rw [hΓ, penrose_planarTheta] at this
    exact absurd this (by decide)
  · exact ⟨f, hf, h⟩
  · have := Γ.penrose_eq_of_equiv dumbbell f hf h
    rw [hΓ, penrose_dumbbell] at this
    exact absurd this (by decide)

/-- A trivalent ribbon graph with three edges and weight `0` is the dumbbell, up to
isomorphism. -/
theorem exists_equiv_dumbbell (Γ : TrivalentRibbonGraph (Fin 3)) (hΓ : Γ.penrose = 0) :
    ∃ f : Equiv.Perm (Fin 3 × Bool), (∀ d, f (otherEnd d) = otherEnd (f d)) ∧
      ∀ d, f (Γ.rot d) = dumbbell.rot (f d) := by
  obtain ⟨f, hf, h | h | h⟩ := exists_equiv_of_fin_three Γ
  · have := Γ.penrose_eq_of_equiv planarTheta f hf h
    rw [hΓ, penrose_planarTheta] at this
    exact absurd this (by decide)
  · have := Γ.penrose_eq_of_equiv twistedTheta f hf h
    rw [hΓ, penrose_twistedTheta] at this
    exact absurd this (by decide)
  · exact ⟨f, hf, h⟩

/-- The weight of a trivalent ribbon graph with three edges is `-6`, `6` or `0`. -/
theorem penrose_fin_three (Γ : TrivalentRibbonGraph (Fin 3)) :
    Γ.penrose = -6 ∨ Γ.penrose = 6 ∨ Γ.penrose = 0 := by
  obtain ⟨f, hf, h | h | h⟩ := exists_equiv_of_fin_three Γ
  · exact Or.inl ((Γ.penrose_eq_of_equiv planarTheta f hf h).trans penrose_planarTheta)
  · exact Or.inr (Or.inl ((Γ.penrose_eq_of_equiv twistedTheta f hf h).trans penrose_twistedTheta))
  · exact Or.inr (Or.inr ((Γ.penrose_eq_of_equiv dumbbell f hf h).trans penrose_dumbbell))

/-- Reversing the cyclic order at the vertex of the half-edges `(e, true)` of the planar theta
graph gives the twisted theta graph. -/
theorem planarTheta_reverseAt : planarTheta.reverseAt (0, true) = twistedTheta := by
  have h : ∀ d, (planarTheta.reverseAt (0, true)).rot d = twistedTheta.rot d := by decide
  have h' : (planarTheta.reverseAt (0, true)).rot = twistedTheta.rot := Equiv.ext h
  revert h'
  generalize planarTheta.reverseAt (0, true) = Γ
  rcases Γ with ⟨r, h1, h2⟩
  rintro rfl
  rfl

/-- The two ends of an edge of the planar theta graph lie at different vertices. -/
theorem not_sameCycle_planarTheta : ∀ d : Fin 3 × Bool,
    ¬planarTheta.rot.SameCycle d (otherEnd d) := by
  decide +kernel

/-- The two ends of an edge of the twisted theta graph lie at different vertices. -/
theorem not_sameCycle_twistedTheta : ∀ d : Fin 3 × Bool,
    ¬twistedTheta.rot.SameCycle d (otherEnd d) := by
  decide +kernel

/-- The graph `H` of the IHX relation at an edge of the planar theta graph has the weight of
the dumbbell. -/
theorem penrose_planarTheta_ihxH : (planarTheta.ihxH (0, false)).penrose = 0 := by
  decide +kernel

/-- The graph `X` of the IHX relation at an edge of the planar theta graph has the weight of
the twisted theta graph. -/
theorem penrose_planarTheta_ihxX : (planarTheta.ihxX (0, false)).penrose = 6 := by
  decide +kernel

/-- The graph `H` of the IHX relation at an edge of the twisted theta graph has the weight of
the twisted theta graph. -/
theorem penrose_twistedTheta_ihxH : (twistedTheta.ihxH (0, false)).penrose = 6 := by
  decide +kernel

/-- The graph `X` of the IHX relation at an edge of the twisted theta graph has the weight of
the dumbbell. -/
theorem penrose_twistedTheta_ihxX : (twistedTheta.ihxX (0, false)).penrose = 0 := by
  decide +kernel

end FockGoncharov.TrivalentRibbonGraph

namespace RibbonThreeGraph

open FockGoncharov

/-- A trivalent ribbon graph with three edges, as a 3-graph. -/
def ofFinThree (Γ : TrivalentRibbonGraph (Fin 3)) : RibbonThreeGraph (Fin 3) :=
  ⟨Γ, fun _ => Γ.isConnected_of_fin_three⟩

/-- Two 3-graphs with three edges and the same cross product weight are isomorphic. -/
theorem isIso_of_penrose_eq (G G' : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph.penrose = G'.toTrivalentRibbonGraph.penrose) : G.IsIso G' := by
  have key : ∀ (Γ₀ : TrivalentRibbonGraph (Fin 3)) (f f' : Equiv.Perm (Fin 3 × Bool)),
      (∀ d, f (otherEnd d) = otherEnd (f d)) → (∀ d, f (G.rot d) = Γ₀.rot (f d)) →
      (∀ d, f' (otherEnd d) = otherEnd (f' d)) → (∀ d, f' (G'.rot d) = Γ₀.rot (f' d)) →
      G.IsIso G' := by
    intro Γ₀ f f' hf hr hf' hr'
    refine ⟨f.trans f'.symm, fun d => ?_, fun d => ?_⟩
    · change f'.symm (f (otherEnd d)) = otherEnd (f'.symm (f d))
      rw [Equiv.symm_apply_eq, hf', Equiv.apply_symm_apply, hf]
    · change f'.symm (f (G.rot d)) = G'.rot (f'.symm (f d))
      rw [Equiv.symm_apply_eq, hr', Equiv.apply_symm_apply, hr]
  rcases G.toTrivalentRibbonGraph.penrose_fin_three with h1 | h1 | h1
  · obtain ⟨f, hf, hr⟩ := G.toTrivalentRibbonGraph.exists_equiv_planarTheta h1
    obtain ⟨f', hf', hr'⟩ := G'.toTrivalentRibbonGraph.exists_equiv_planarTheta (h ▸ h1)
    exact key _ f f' hf hr hf' hr'
  · obtain ⟨f, hf, hr⟩ := G.toTrivalentRibbonGraph.exists_equiv_twistedTheta h1
    obtain ⟨f', hf', hr'⟩ := G'.toTrivalentRibbonGraph.exists_equiv_twistedTheta (h ▸ h1)
    exact key _ f f' hf hr hf' hr'
  · obtain ⟨f, hf, hr⟩ := G.toTrivalentRibbonGraph.exists_equiv_dumbbell h1
    obtain ⟨f', hf', hr'⟩ := G'.toTrivalentRibbonGraph.exists_equiv_dumbbell (h ▸ h1)
    exact key _ f f' hf hr hf' hr'

end RibbonThreeGraph
