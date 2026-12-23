/-
Trivial loops of a link diagram on a surface: removing components, counting the loops.
-/
import Canon.Skein.DiagramSkein
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.Surface.Curve

/-!
# Trivial loops of a link diagram on a surface

In the skein module a trivial loop of a link diagram is a connected component of its curves
that carries no crossing and is a simple closed curve contractible in the surface.  The results
of this file do not use what "trivial" means: here a trivial loop is a component without
crossings that has a given property `T` of subsets of the surface, and the results that follow
the loops along an isotopy assume that `T` is invariant under isotopy
(`Skein.SurfaceDiagram.IsotopyInvariant`).  The loop removal and the multicurves of
`Canon.Skein.DiagramSkein` are the case `T = Surface.IsContractibleCurve`
(`Skein.SurfaceDiagram.isLoopRemoval_iff`).

This file shows that a set of components without crossings can be removed from a diagram,
defines the diagram `strip T D` without the trivial loops of `D`, and follows the set
`loops T D` of trivial loops through isotopies and through the removal of one loop.

## Main definitions

* `Skein.SurfaceDiagram.IsLoopRemovalOf T D D'`: the diagram `D'` is `D` without one component,
  which carries no crossing and has the property `T`.
* `Skein.SurfaceDiagram.IsMulticurveOf T D`: the diagram `D` has no crossing and no component
  with the property `T`.
* `Skein.SurfaceDiagram.loops T D`: the set of trivial loops of the diagram `D`.
* `Skein.SurfaceDiagram.strip T D`: the diagram `D` with all its trivial loops removed.

## Main results

* `Skein.SurfaceDiagram.exists_carrier_eq_diff_sUnion`: removing components without crossings
  from a diagram gives a diagram.
* `Skein.SurfaceDiagram.isMulticurveOf_iff`: a multicurve is a diagram without crossings and
  without trivial loops; `Skein.SurfaceDiagram.isMulticurveOf_strip`.
* `Skein.SurfaceDiagram.IsotopicB.strip`, `Skein.SurfaceDiagram.IsotopicB.ncard_loops`: isotopic
  diagrams have isotopic strips and the same number of trivial loops.
* `Skein.SurfaceDiagram.IsLoopRemovalOf.strip_eq`,
  `Skein.SurfaceDiagram.IsLoopRemovalOf.ncard_loops`,
  `Skein.SurfaceDiagram.exists_isLoopRemovalOf`: removing one trivial loop.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-! ### Removing components without crossings -/

/-- Removing from a link diagram a set of connected components that carry no crossing gives a
link diagram with the same marked corners. -/
theorem exists_carrier_eq_diff_sUnion [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {S : Set (Set F)}
    (hS : ∀ C ∈ S, ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p)
    (hc : ∀ C ∈ S, Disjoint C D.crossings) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier \ ⋃₀ S ∧ D'.mark = D.mark := by
  have hK := exists_isCrossingAt_of_local_model D
  refine ⟨⟨D.carrier \ ⋃₀ S, D.mark, isCompact_diff_sUnion D.isCompact_carrier hK hS, ?_, ?_,
    fun p hp hb => D.end_mem p hp.1 hb⟩, rfl, rfl⟩
  · intro p hp
    obtain ⟨U, hU, hpU, hUeq⟩ := exists_isOpen_diff_sUnion hK hS hp
    rcases D.local_model p hp.1 with h | h | h
    · exact Or.inl ((isArcAt_congr hU hpU hUeq).2 h)
    · exact Or.inr (Or.inl ((isCrossingAt_congr hU hpU hUeq _).2 h))
    · exact Or.inr (Or.inr ((isEndAt_congr hU hpU hUeq).2 h))
  · intro p hp
    refine D.mark_eq p fun hcr => hp ?_
    have hpS : p ∉ ⋃₀ S := by
      rintro ⟨C, hC, hpC⟩
      exact Set.disjoint_left.1 (hc C hC) hpC hcr
    obtain ⟨U, hU, hpU, hUeq⟩ := exists_isOpen_diff_sUnion hK hS ⟨hcr.mem, hpS⟩
    exact (isCrossingAt_congr hU hpU hUeq _).2 hcr

/-- A link diagram and the diagram obtained from it by removing a set of connected components
that carry no crossing have the same crossings. -/
theorem crossings_eq_of_carrier_eq_diff_sUnion [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} {S : Set (Set F)}
    (hS : ∀ C ∈ S, ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p)
    (hc : ∀ C ∈ S, Disjoint C D.crossings) (hcar : D'.carrier = D.carrier \ ⋃₀ S)
    (hm : D'.mark = D.mark) : D'.crossings = D.crossings := by
  have hK := exists_isCrossingAt_of_local_model D
  ext p
  change IsCrossingAt D'.carrier p (D'.mark p) ↔ IsCrossingAt D.carrier p (D.mark p)
  rw [hcar, hm]
  constructor
  · intro h
    obtain ⟨U, hU, hpU, hUeq⟩ := exists_isOpen_diff_sUnion hK hS h.mem
    exact (isCrossingAt_congr hU hpU hUeq _).1 h
  · intro h
    have hpS : p ∉ ⋃₀ S := by
      rintro ⟨C, hC, hpC⟩
      exact Set.disjoint_left.1 (hc C hC) hpC h
    obtain ⟨U, hU, hpU, hUeq⟩ := exists_isOpen_diff_sUnion hK hS ⟨h.mem, hpS⟩
    exact (isCrossingAt_congr hU hpU hUeq _).2 h

/-! ### Loops singled out by a property of subsets -/

/-- The property `T` of subsets of the surface is invariant under isotopy: the time-one map of
an isotopy of the surface, given as a diffeomorphism of `ℝ × F` that preserves the time, carries
the sets with the property `T` to sets with the property `T`, and only those. -/
def IsotopyInvariant (T : Set F → Prop) : Prop :=
  ∀ (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (h1 : ∀ x, (Φ x).1 = x.1) (C : Set F), T (timeMap Φ.toHomeomorph h1 1 '' C) ↔ T C

/-- Being a contractible simple closed curve is invariant under isotopy. -/
theorem isotopyInvariant_isContractibleCurve :
    IsotopyInvariant (F := F) Surface.IsContractibleCurve :=
  fun _ _ C => Surface.isContractibleCurve_image_homeomorph _ C

/-- The link diagram `D'` is the link diagram `D` without one of its connected components, which
carries no crossing and has the property `T`; the marked corners are those of `D`. -/
def IsLoopRemovalOf [IsManifold (𝓡∂ 2) ∞ F] (T : Set F → Prop) (D D' : SurfaceDiagram B) : Prop :=
  ∃ p ∈ D.carrier, T (connectedComponentIn D.carrier p) ∧
    Disjoint (connectedComponentIn D.carrier p) D.crossings ∧
    D'.carrier = D.carrier \ connectedComponentIn D.carrier p ∧ D'.mark = D.mark

/-- Removing a trivial loop, as in the skein module, is removing a component without crossings
that is a contractible simple closed curve. -/
theorem isLoopRemoval_iff [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} :
    D.IsLoopRemoval D' ↔ IsLoopRemovalOf Surface.IsContractibleCurve D D' :=
  Iff.rfl

/-- The link diagram `D` has no crossing and none of its connected components has the
property `T`.  For `T = Surface.IsContractibleCurve` this is `D.IsMulticurve`. -/
def IsMulticurveOf [IsManifold (𝓡∂ 2) ∞ F] (T : Set F → Prop) (D : SurfaceDiagram B) : Prop :=
  D.crossings = ∅ ∧ ∀ p ∈ D.carrier, ¬ T (connectedComponentIn D.carrier p)

variable (T : Set F → Prop)

/-! ### The trivial loops and the stripped diagram -/

/-- The trivial loops of a link diagram: its connected components that have the property `T`
and carry no crossing. -/
def loops [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : Set (Set F) :=
  {C | ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p ∧ T C ∧ Disjoint C D.crossings}

/-- A trivial loop of a link diagram is one of its connected components. -/
theorem exists_eq_connectedComponentIn_of_mem_loops [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    ∀ C ∈ loops T D, ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p :=
  fun _ ⟨p, hp, hC, _⟩ => ⟨p, hp, hC⟩

/-- A trivial loop of a link diagram carries no crossing. -/
theorem disjoint_crossings_of_mem_loops [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    ∀ C ∈ loops T D, Disjoint C D.crossings :=
  fun _ ⟨_, _, _, _, hC⟩ => hC

/-- The component of a point of a link diagram is a trivial loop exactly when it has the
property `T` and carries no crossing. -/
theorem connectedComponentIn_mem_loops_iff [IsManifold (𝓡∂ 2) ∞ F]
    {D : SurfaceDiagram B} {p : F} (hp : p ∈ D.carrier) :
    connectedComponentIn D.carrier p ∈ loops T D ↔
      T (connectedComponentIn D.carrier p) ∧
        Disjoint (connectedComponentIn D.carrier p) D.crossings :=
  ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨p, hp, rfl, h⟩⟩

/-- A link diagram has finitely many trivial loops. -/
theorem finite_loops [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : (loops T D).Finite :=
  (finite_components D.isCompact_carrier (exists_isCrossingAt_of_local_model D)).subset
    (exists_eq_connectedComponentIn_of_mem_loops T D)

/-- The trivial loops of a link diagram can all be removed. -/
theorem exists_strip [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier \ ⋃₀ loops T D ∧ D'.mark = D.mark :=
  exists_carrier_eq_diff_sUnion D (exists_eq_connectedComponentIn_of_mem_loops T D)
    (disjoint_crossings_of_mem_loops T D)

/-- The link diagram with all its trivial loops removed. -/
noncomputable def strip [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : SurfaceDiagram B :=
  (exists_strip T D).choose

/-- The curves of the strip of a link diagram are its curves outside its trivial loops. -/
theorem carrier_strip [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    (strip T D).carrier = D.carrier \ ⋃₀ loops T D :=
  (exists_strip T D).choose_spec.1

/-- The strip of a link diagram has the marked corners of the diagram. -/
theorem mark_strip [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : (strip T D).mark = D.mark :=
  (exists_strip T D).choose_spec.2

/-- Removing the trivial loops does not change the crossings. -/
theorem crossings_strip [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) : (strip T D).crossings = D.crossings :=
  crossings_eq_of_carrier_eq_diff_sUnion (exists_eq_connectedComponentIn_of_mem_loops T D)
    (disjoint_crossings_of_mem_loops T D) (carrier_strip T D) (mark_strip T D)

/-- A multicurve is a link diagram without crossings and without trivial loops. -/
theorem isMulticurveOf_iff [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} :
    IsMulticurveOf T D ↔ D.crossings = ∅ ∧ loops T D = ∅ := by
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨hc, Set.eq_empty_iff_forall_notMem.2 ?_⟩
    rintro C ⟨p, hp, rfl, hC, -⟩
    exact hl p hp hC
  · rintro ⟨hc, hl⟩
    refine ⟨hc, fun p hp hC => ?_⟩
    have h : connectedComponentIn D.carrier p ∈ loops T D :=
      (connectedComponentIn_mem_loops_iff T hp).2 ⟨hC, by rw [hc]; exact disjoint_empty _⟩
    rw [hl] at h
    exact h

/-- A link diagram without crossings becomes a multicurve when its trivial loops are removed. -/
theorem isMulticurveOf_strip [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} (h : D.crossings = ∅) :
    IsMulticurveOf T (strip T D) := by
  refine ⟨by rw [crossings_strip, h], fun p hp hC => ?_⟩
  rw [carrier_strip] at hp hC
  rw [connectedComponentIn_diff_sUnion (exists_eq_connectedComponentIn_of_mem_loops T D) hp] at hC
  exact hp.2 ⟨_, (connectedComponentIn_mem_loops_iff T hp.1).2
    ⟨hC, by rw [h]; exact disjoint_empty _⟩, mem_connectedComponentIn hp.1⟩

/-- A link diagram without trivial loops is its own strip. -/
theorem strip_eq_self [IsManifold (𝓡∂ 2) ∞ F]
    {D : SurfaceDiagram B} (h : loops T D = ∅) : strip T D = D :=
  ext' (by rw [carrier_strip, h, sUnion_empty, sdiff_empty]) (mark_strip T D)

/-! ### Images under homeomorphisms, isotopy -/

/-- A homeomorphism of the surface that preserves the property `T` and carries a link diagram
to another carries the trivial loops of the first to those of the second. -/
theorem IsImage.loops_eq [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₜ F) (hφ : ∀ C, T (φ '' C) ↔ T C) {D D' : SurfaceDiagram B}
    (h : IsImage φ D D') : loops T D' = (fun C => φ '' C) '' loops T D := by
  have hφ' : ∀ C, T (φ.symm '' C) ↔ T C := fun C => by
    rw [← hφ (φ.symm '' C), ← image_comp, φ.self_comp_symm, image_id]
  have key : ∀ (ψ : F ≃ₜ F), (∀ C, T (ψ '' C) ↔ T C) → ∀ {D₁ D₂ : SurfaceDiagram B},
      IsImage ψ D₁ D₂ → ∀ C ∈ loops T D₁, ψ '' C ∈ loops T D₂ := by
    rintro ψ hψ D₁ D₂ h₁ C ⟨p, hp, rfl, hC, hd⟩
    refine ⟨ψ p, h₁.1 ▸ mem_image_of_mem ψ hp, ?_, (hψ _).2 hC, ?_⟩
    · rw [← h₁.1, connectedComponentIn_image_homeomorph]
    · rw [h₁.crossings_eq ψ]
      exact (Set.disjoint_image_iff ψ.injective).2 hd
  apply Subset.antisymm
  · intro C hC
    refine ⟨φ.symm '' C, key φ.symm hφ' (h.symm φ) C hC, ?_⟩
    change φ '' (φ.symm '' C) = C
    rw [← image_comp, φ.self_comp_symm, image_id]
  · rintro _ ⟨C, hC, rfl⟩
    exact key φ hφ h C hC

/-- A homeomorphism of the surface that preserves the property `T` and carries a link diagram
to another carries the strip of the first to the strip of the second. -/
theorem IsImage.strip [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₜ F) (hφ : ∀ C, T (φ '' C) ↔ T C) {D D' : SurfaceDiagram B}
    (h : IsImage φ D D') : IsImage φ (strip T D) (strip T D') := by
  refine ⟨?_, fun p N hN => ?_⟩
  · rw [carrier_strip, carrier_strip, image_sdiff φ.injective, h.1, h.loops_eq T φ hφ,
      image_sUnion]
  · rw [mark_strip] at hN ⊢
    exact h.2 p N hN

variable {T}

/-- Isotopic link diagrams have isotopic strips. -/
theorem IsotopicB.strip [IsManifold (𝓡∂ 2) ∞ F]
    (hT : IsotopyInvariant T) {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    (strip T D).IsotopicB (strip T D') := by
  obtain ⟨Φ, h1, h0, hB, him⟩ := h
  exact ⟨Φ, h1, h0, hB, IsImage.strip T (timeMap Φ.toHomeomorph h1 1) (hT Φ h1) him⟩

/-- Isotopic link diagrams have the same number of trivial loops. -/
theorem IsotopicB.ncard_loops [IsManifold (𝓡∂ 2) ∞ F]
    (hT : IsotopyInvariant T) {D D' : SurfaceDiagram B}
    (h : D.IsotopicB D') : (loops T D).ncard = (loops T D').ncard := by
  obtain ⟨Φ, h1, h0, hB, him⟩ := h
  rw [IsImage.loops_eq T (timeMap Φ.toHomeomorph h1 1) (hT Φ h1) him]
  exact (Set.ncard_image_of_injective _
    (timeMap Φ.toHomeomorph h1 1).injective.image_injective).symm

/-! ### Removing one trivial loop -/

/-- Removing a trivial loop does not change the crossings. -/
theorem IsLoopRemovalOf.crossings_eq [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : IsLoopRemovalOf T D D') :
    D'.crossings = D.crossings := by
  obtain ⟨p, hp, -, hd, hcar, hm⟩ := h
  refine crossings_eq_of_carrier_eq_diff_sUnion (S := {connectedComponentIn D.carrier p}) ?_ ?_
    (by rw [sUnion_singleton]; exact hcar) hm
  · rintro C rfl
    exact ⟨p, hp, rfl⟩
  · rintro C rfl
    exact hd

/-- When a trivial loop `C` is removed from a link diagram, the trivial loops of the diagram are
`C` and the trivial loops of the new diagram. -/
theorem IsLoopRemovalOf.exists_loops_eq_insert [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    (h : IsLoopRemovalOf T D D') :
    ∃ C, C ∉ loops T D' ∧ loops T D = insert C (loops T D') ∧ D'.carrier = D.carrier \ C := by
  have hcr := h.crossings_eq
  obtain ⟨p, hp, hC, hd, hcar, -⟩ := h
  have hS : ∀ C' ∈ ({connectedComponentIn D.carrier p} : Set (Set F)),
      ∃ q ∈ D.carrier, C' = connectedComponentIn D.carrier q := by
    rintro C' rfl
    exact ⟨p, hp, rfl⟩
  have hcomp : ∀ q ∈ D.carrier \ connectedComponentIn D.carrier p,
      connectedComponentIn D'.carrier q = connectedComponentIn D.carrier q := by
    intro q hq
    have := connectedComponentIn_diff_sUnion hS (q := q) (by rwa [sUnion_singleton])
    rwa [sUnion_singleton, ← hcar] at this
  refine ⟨connectedComponentIn D.carrier p, ?_, ?_, hcar⟩
  · rintro ⟨q, hq, hCq, -⟩
    have hq' := hq
    rw [hcar] at hq'
    have : q ∈ connectedComponentIn D'.carrier q := mem_connectedComponentIn hq
    rw [← hCq] at this
    exact hq'.2 this
  · ext C'
    constructor
    · rintro ⟨q, hq, rfl, hCq, hdq⟩
      by_cases hqC : q ∈ connectedComponentIn D.carrier p
      · exact Or.inl (connectedComponentIn_eq hqC).symm
      · refine Or.inr ⟨q, by rw [hcar]; exact ⟨hq, hqC⟩, (hcomp q ⟨hq, hqC⟩).symm, hCq, ?_⟩
        rw [hcr]
        exact hdq
    · rintro (rfl | ⟨q, hq, rfl, hCq, hdq⟩)
      · exact ⟨p, hp, rfl, hC, hd⟩
      · rw [hcar] at hq
        rw [hcr] at hdq
        exact ⟨q, hq.1, hcomp q hq, hCq, hdq⟩

/-- Removing a trivial loop does not change the strip of a link diagram. -/
theorem IsLoopRemovalOf.strip_eq [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : IsLoopRemovalOf T D D') :
    strip T D = strip T D' := by
  obtain ⟨C, -, hl, hcar⟩ := h.exists_loops_eq_insert
  obtain ⟨-, -, -, -, -, hm⟩ := h
  refine ext' ?_ ?_
  · rw [carrier_strip, carrier_strip, hl, sUnion_insert, hcar, sdiff_sdiff]
  · rw [mark_strip, mark_strip, hm]

/-- Removing a trivial loop lowers the number of trivial loops by one. -/
theorem IsLoopRemovalOf.ncard_loops [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : IsLoopRemovalOf T D D') :
    (loops T D).ncard = (loops T D').ncard + 1 := by
  obtain ⟨C, hC, hl, -⟩ := h.exists_loops_eq_insert
  rw [hl, Set.ncard_insert_of_notMem hC (finite_loops T D')]

/-- A trivial loop of a link diagram can be removed. -/
theorem exists_isLoopRemovalOf [IsManifold (𝓡∂ 2) ∞ F]
    {D : SurfaceDiagram B} (h : (loops T D).Nonempty) :
    ∃ D' : SurfaceDiagram B, IsLoopRemovalOf T D D' := by
  obtain ⟨C, p, hp, rfl, hC, hd⟩ := h
  obtain ⟨D', hcar, hm⟩ := exists_carrier_eq_diff_sUnion D
    (S := {connectedComponentIn D.carrier p}) (by rintro C rfl; exact ⟨p, hp, rfl⟩)
    (by rintro C rfl; exact hd)
  exact ⟨D', p, hp, hC, hd, by rw [hcar, sUnion_singleton], hm⟩

end SurfaceDiagram

end Skein
