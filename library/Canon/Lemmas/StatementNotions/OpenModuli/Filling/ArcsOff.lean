/-
Arcs off disjoint strips.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Segments

/-!
# Arcs off disjoint strips

Disjoint arcs cut a surface into pieces. If two arcs in these pieces have the same class in the
surface, their ends are in the same segments of the boundary, or they are parallel to one of the
arcs that cut the surface, provided that no piece has one segment.

## Main results

* `StatementNotions.OpenModuli.joinedIn_or_joinedIn_of_mk_eq_mk`
-/

open Topology Set Manifold
open scoped unitInterval ContDiff

noncomputable section

universe u

namespace StatementNotions.OpenModuli

/-- The components of a surface have simply connected covers. -/
theorem exists_isCoveringMap_component {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (x₀ : S) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (q : X → S), SimplyConnectedSpace X ∧
      IsCoveringMap q ∧ range q = connectedComponent x₀ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  let V : TopologicalSpace.Opens S := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1
    (V.isOpen.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)
  have := V.isOpen.locallyPathConnectedSpace
  obtain ⟨X, _, p, hp, hps, hX⟩ :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2)
      V).exists_isCoveringMap_simplyConnectedSpace
  refine ⟨X, inferInstance, fun x => p x, hX, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ V
    · exact (IsEvenlyCovered.subtypeVal_comp _ V.isOpen (hp ⟨x, hx⟩)).to_isEvenlyCovered_preimage
    · exact (IsEvenlyCovered.of_preimage_eq_empty Empty (U := (connectedComponent x₀)ᶜ)
        (isClosed_connectedComponent.isOpen_compl.mem_nhds hx)
        (eq_empty_of_forall_notMem fun y hy => hy (p y).2)).to_isEvenlyCovered_preimage
  · exact (range_comp Subtype.val p).trans (by rw [hps.range_eq, image_univ, Subtype.range_coe]; rfl)

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] [Finite ι] {κ : ι → Strip S} {δ : I}

/-- **Arcs off disjoint strips.** Two arcs of one class that avoid disjoint arcs have their ends in
the same segments of the boundary, or they are parallel to one of these arcs. -/
theorem joinedIn_or_joinedIn_of_mk_eq_mk (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')
    {γ γ' : Arcs ((𝓡∂ 2).boundary S)} (h : (.mk γ : ArcClass ((𝓡∂ 2).boundary S)) = .mk γ')
    (hγ : ∀ t, γ.1 t ∉ ⋃ i, range (κ i).arc.1) (hγ' : ∀ t, γ'.1 t ∉ ⋃ i, range (κ i).arc.1)
    (hmono : ∀ i, (κ i).arc.1 0 ∈ connectedComponent (γ.1 0) → ∀ s ∈ ({-1 / 2, 1 / 2} : Set ℝ),
      ¬ JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1)
        ((κ i).toFun (stripPoint δ (s, 0))) ((κ i).toFun (stripPoint δ (s, 1)))) :
    (JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) (γ.1 0) (γ'.1 0) ∧
      JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) (γ.1 1) (γ'.1 1)) ∨
    ∃ i, ∃ s ∈ ({-1 / 2, 1 / 2} : Set ℝ), ∃ t ∈ ({0, 1} : Set ℝ), ∃ t' ∈ ({0, 1} : Set ℝ),
      JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) (γ.1 0)
        ((κ i).toFun (stripPoint δ (s, t))) ∧
      JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) (γ.1 1)
        ((κ i).toFun (stripPoint δ (s, t'))) := by
  obtain ⟨X, _, q, hX, hq, hqr⟩ := exists_isCoveringMap_component (γ.1 0)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have := hq.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨Γ⟩ : Joined γ γ' := Quotient.exact h
  let H : C(I × I, S) := ⟨fun z => (Γ z.1).1 z.2, by fun_prop⟩
  obtain ⟨x₀, hx₀⟩ := hqr.ge (mem_connectedComponent (x := γ.1 0))
  obtain ⟨f, hf, -⟩ := hq.exists_path_lifts γ.1 x₀ hx₀.symm
  let L := hq.liftHomotopy H f fun t => by simp [H, ← hf]
  have hL : ∀ s t, q (L (s, t)) = (Γ s).1 t := fun s t =>
    congrFun (hq.liftHomotopy_lifts _ _ _) (s, t)
  have h0 : ∀ t, q (L (0, t)) = γ.1 t := fun t => by rw [hL, Γ.source]
  have h1 : ∀ t, q (L (1, t)) = γ'.1 t := fun t => by rw [hL, Γ.target]
  have hreg : ∀ (r : I), (∀ t, q (L (r, t)) ∉ ⋃ i, range (κ i).arc.1) →
      connectedComponentIn (regions q id κ) (L (r, 0)) =
        connectedComponentIn (regions q id κ) (L (r, 1)) := fun r hr =>
    connectedComponentIn_eq_of_isPreconnected (isPreconnected_range (f := fun t => L (r, t))
      (by fun_prop)) (range_subset_iff.2 fun t => ⟨_, hr t, rfl⟩) (mem_range_self 0)
      (mem_range_self 1)
  have hseg : ∀ (r t : I), (∀ t, q (L (r, t)) ∉ ⋃ i, range (κ i).arc.1) → (t = 0 ∨ t = 1) →
      L (r, t) ∈ segments q id κ := fun r t hr ht =>
    ⟨_, ⟨by rw [hL]; rcases ht with rfl | rfl; exacts [(Γ r).2.1, (Γ r).2.2], hr t⟩, rfl⟩
  have hjoin : ∀ t : I, (t = 0 ∨ t = 1) →
      JoinedIn (q ⁻¹' (id '' (𝓡∂ 2).boundary S)) (L (0, t)) (L (1, t)) := fun t ht =>
    ⟨⟨⟨fun r => L (r, t), by fun_prop⟩, rfl, rfl⟩, fun r => ⟨_, by
      rcases ht with rfl | rfl; exacts [(Γ r).2.1, (Γ r).2.2], (hL r t).symm⟩⟩
  have hγ0 : ∀ t, q (L (0, t)) ∉ ⋃ i, range (κ i).arc.1 := fun t => h0 t ▸ hγ t
  have hγ1 : ∀ t, q (L (1, t)) ∉ ⋃ i, range (κ i).arc.1 := fun t => h1 t ▸ hγ' t
  have hmono' : ∀ (l : StripLift q id κ δ) ε,
      ¬ JoinedIn (segments q id κ) (l.corner ε false) (l.corner ε true) := fun l ε h => by
    refine hmono l.1 ?_ _ (by cases ε <;> simp) (joinedIn_of_segments hq .id h (l.2.2 _) (l.2.2 _))
    rw [← hqr]
    exact ⟨l.2.1 (0, 0), by rw [l.2.2, StripLift.arc_projIcc]; simp⟩
  by_cases hne : connectedComponentIn (regions q id κ) (L (0, 0)) =
      connectedComponentIn (regions q id κ) (L (1, 0))
  · have key : ∀ t : I, (t = 0 ∨ t = 1) → connectedComponentIn (regions q id κ) (L (0, t)) =
        connectedComponentIn (regions q id κ) (L (1, t)) →
          JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) (γ.1 t) (γ'.1 t) := by
      intro t ht h
      obtain ⟨w, hw⟩ := exists_isWalk hq .id hδ hκ (x := ⟨_, hseg 0 t hγ0 ht⟩)
        (y := ⟨_, hseg 1 t hγ1 ht⟩) (hjoin t ht)
      have h2 := (hasSides hq .id hδ hκ hmono').eq_of_region_eq hw h
      exact joinedIn_of_segments hq .id (h2 ▸ mem_pathComponentIn_self (hseg 1 t hγ1 ht) :) (h0 t)
        (h1 t)
    exact .inl ⟨key 0 (.inl rfl) hne,
      key 1 (.inr rfl) ((hreg 0 hγ0).symm.trans (hne.trans (hreg 1 hγ1)))⟩
  · obtain ⟨l, ε, t, t', h2, h3⟩ := exists_joinedIn_corner_of_ne hq .id hδ hκ hmono'
      (x := ⟨_, hseg 0 0 hγ0 (.inl rfl)⟩) (y := ⟨_, hseg 0 1 hγ0 (.inr rfl)⟩)
      (x' := ⟨_, hseg 1 0 hγ1 (.inl rfl)⟩) (y' := ⟨_, hseg 1 1 hγ1 (.inr rfl)⟩)
      (hjoin 0 (.inl rfl)) (hjoin 1 (.inr rfl)) (hreg 0 hγ0) (hreg 1 hγ1) hne
    exact .inr ⟨l.1, _, by cases ε <;> simp, _, by cases t <;> simp, _, by cases t' <;> simp,
      joinedIn_of_segments hq .id h2 (h0 0) (l.2.2 _), joinedIn_of_segments hq .id h3 (h0 1)
        (l.2.2 _)⟩

end StatementNotions.OpenModuli
