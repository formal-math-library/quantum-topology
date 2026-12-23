/-
Composites of coloured cobordisms with other base points.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Step

/-!
# Composites of coloured cobordisms with other base points

A composite of coloured cobordisms has a base point of the surface between them in each closed
component that meets this surface and the graph.  Which one is taken does not matter: a push of the
base point to another one conjugates the coloured graph in this component.

## Main results

* `Supplements.GraphHQFT.exists_composite`: there is a composite with any other base points, on
  the same manifold with the same graph, and it represents the same morphism.
-/

open Set Topology TopologicalSpace CategoryTheory MonoidalCategory TensorCat RibbonGraphB
  FundamentalGroup
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}

/-- The same base points give the same `G`-graph. -/
theorem Basing.toGGraph_eq {Q : GGraph X x} {h : Q.mapClass.Rep} (B : Basing Q h)
    (hB : B.points = Q.points) : B.graph.toGGraph = Q := by
  have key : ∀ p h₁ h₂ h₃, p = Q.points →
      (MappedGraph.ofMap Q.graph p h₁ h₂ h.1.1 h₃).toGGraph = Q := by
    rintro _ _ _ _ rfl
    exact congrArg (fun m => { Q with mapClass := m }) h.2
  exact key _ _ _ _ hB

/-- A composite with the same base points. -/
theorem exists_composite_of_eq {Q : ColouredCobordism L N} (K : P.Composite R Q)
    (B : Basing Q.toXGraph K.gluedMap) (hB : B.points = Q.points) :
    ∃ v e₀ e₁, ∃ K' : P.Composite R ⟨⟨B.graph.toGGraph, v⟩, e₀, e₁⟩,
      K'.toManifoldGluing = K.toManifoldGluing ∧
        Q.SameMorphism ⟨⟨B.graph.toGGraph, v⟩, e₀, e₁⟩ := by
  have key : ∀ P' : GGraph X x, P' = Q.toXGraph → ∃ v e₀ e₁, ∃ K' : P.Composite R ⟨⟨P', v⟩, e₀, e₁⟩,
      HEq K'.toManifoldGluing K.toManifoldGluing ∧ Q.SameMorphism ⟨⟨P', v⟩, e₀, e₁⟩ := by
    rintro _ rfl
    exact ⟨_, _, _, K, HEq.rfl, .refl _⟩
  obtain ⟨v, e₀, e₁, K', h, h'⟩ := key _ (B.toGGraph_eq hB)
  exact ⟨v, e₀, e₁, K', eq_of_heq h, h'⟩

/-- **Composites with other base points.**  The base points of the surface along which a composite
is glued can be chosen in any way, and the morphism stays the same. -/
theorem exists_composite (hφ : HasPushes φ) {Q : ColouredCobordism L N} (K : P.Composite R Q)
    (B : Basing Q.toXGraph K.gluedMap)
    (hB : ∃ p ⊆ (K.j₀ ∘ P.target.toFun) '' M.basepoints,
      B.points = K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ p) :
    ∃ v e₀ e₁, ∃ K' : P.Composite R ⟨⟨B.graph.toGGraph, v⟩, e₀, e₁⟩,
      K'.toManifoldGluing = K.toManifoldGluing ∧
        Q.SameMorphism ⟨⟨B.graph.toGGraph, v⟩, e₀, e₁⟩ := by
  induction hn : (Q.points \ B.points).ncard generalizing Q with
  | zero =>
    have h : Q.points ⊆ B.points :=
      sdiff_eq_empty.1 ((ncard_eq_zero (Q.finite_points.subset sdiff_subset)).1 hn)
    refine exists_composite_of_eq K B (subset_antisymm (fun p hp => ?_) h)
    obtain ⟨-, hb, w, hw, hs⟩ := B.point_mem p hp
    have hc := connectedComponent_eq hw
    obtain ⟨q, ⟨hq, hqw⟩, -⟩ := Q.existsUnique_point w hs (hc ▸ hb)
    exact eq_of_mem_points (P := B.graph.toGGraph) hp (h hq) (hc ▸ hqw) ▸ hq
  | succ n ih =>
    obtain ⟨p, hp, hpB⟩ : (Q.points \ B.points).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨hpΓ, hpb, w, hw, hwΓ⟩ := Q.point_mem p hp
    have hc := connectedComponent_eq hw
    obtain ⟨p', ⟨hp', hpw⟩, -⟩ := B.existsUnique_point w hwΓ (hc ▸ hpb)
    have hpp : p' ∈ connectedComponent p := hc ▸ hpw
    have hpQ : p' ∉ Q.points := fun h => hpB (eq_of_mem_points hp h hpp ▸ hp')
    let B₁ : Basing Q.toXGraph K.gluedMap :=
      { points := Q.points \ {p} ∪ {p'}
        point_mem := by
          rintro q (hq | rfl)
          exacts [Q.point_mem q hq.1, B.point_mem q hp']
        existsUnique_point y hy hb := by
          obtain ⟨q, ⟨hq, hqy⟩, -⟩ := Q.existsUnique_point y hy hb
          have hqc := connectedComponent_eq hqy
          by_cases hqp : q = p
          · subst hqp
            refine ⟨p', ⟨.inr rfl, hqc ▸ hpp⟩, ?_⟩
            rintro q' ⟨hq' | rfl, hqy'⟩
            · exact (hq'.2 (eq_of_mem_points hp hq'.1 (hqc ▸ hqy'))).elim
            · rfl
          · refine ⟨q, ⟨.inl ⟨hq, hqp⟩, hqy⟩, ?_⟩
            rintro q' ⟨hq' | rfl, hqy'⟩
            · exact eq_of_mem_points hq hq'.1 (hqc ▸ hqy')
            · have h := (connectedComponent_eq hqy').trans (connectedComponent_eq hpp).symm
              exact (hqp (eq_of_mem_points hp hq (h ▸ hqy))).elim
        map_eq := by
          rintro q (hq | hq | hq)
          exacts [K.gluedMap.1.2 q (.inl hq), K.gluedMap.1.2 q (.inr hq.1),
            B.map_eq q (.inr (hq ▸ hp'))] }
    obtain ⟨v₁, ⟨s⟩⟩ := B₁.exists_shift
    obtain ⟨e₀, e₁, he₀, he₁, h₁⟩ := exists_keepsEnd s hφ hp (p' := p') (.inr rfl) hpp rfl
    have hB₁ : ∃ b ⊆ (K.j₀ ∘ P.target.toFun) '' M.basepoints,
        Q.points \ {p} ∪ {p'} = K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ b := by
      obtain ⟨a, ha, hQ⟩ := K.points_eq
      obtain ⟨b, hb, hB⟩ := hB
      have hpA : p ∉ K.j₀ '' P.points ∪ K.j₁ '' R.points := fun h => hpB (hB ▸ .inl h)
      have hpb' : p' ∈ b := (hB ▸ hp').resolve_left fun h => hpQ (hQ ▸ .inl h)
      have key : ∀ A a : Set Q.space.W, p ∉ A → (A ∪ a) \ {p} ∪ {p'} = A ∪ (a \ {p} ∪ {p'}) :=
        fun A a h => by rw [union_sdiff_distrib, sdiff_singleton_eq_self h, union_assoc]
      exact ⟨a \ {p} ∪ {p'}, union_subset (sdiff_subset.trans ha)
        (singleton_subset_iff.2 (hb hpb')), (congrArg (· \ {p} ∪ {p'}) hQ).trans (key _ _ hpA)⟩
    obtain ⟨v, e₀', e₁', K', hK', h₂⟩ := ih (s.composite K he₀ he₁ hB₁)
      ⟨B.points, B.point_mem, B.existsUnique_point, B.map_eq⟩ hB <| by
        have h : (Q.points \ {p} ∪ {p'}) \ B.points = (Q.points \ B.points) \ {p} := by
          rw [union_sdiff_distrib, Set.sdiff_sdiff_comm,
            sdiff_eq_empty.2 (singleton_subset_iff.2 hp'), union_empty]
        refine (congrArg ncard h).trans ?_
        rw [ncard_sdiff_singleton_of_mem (s := Q.points \ B.points) ⟨hp, hpB⟩, hn,
          Nat.add_sub_cancel]
    exact ⟨v, e₀', e₁', K', hK', .trans _ _ _ h₁ h₂⟩

end Supplements.GraphHQFT

end
