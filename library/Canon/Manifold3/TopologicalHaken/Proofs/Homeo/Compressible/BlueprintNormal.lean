/-
Normal blueprints: stars at hubs, without balls at the leaves.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintStars

/-!
# Normal blueprints

A built manifold with connected colours is built from a blueprint whose pairs are stars at given
hubs, with loops there, after leaves that bound balls are removed.  Parts that are balls of
different labels are disjoint, and each has a connected boundary.

## Main results

* `LowDimensionalTopology.Blueprint.exists_normal`.
-/

open AlgebraicTopology Set Topology Function Metric
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.Blueprint

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K]
  {P : Blueprint K V ι} {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}

/-- A part that is a ball is connected. -/
theorem IsBallPart.isPreconnected {b : V} {B : Set K} (h : P.IsBallPart b B) :
    IsPreconnected B := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  refine isPreconnected_iff_preconnectedSpace.2 ⟨?_⟩
  exact image_univ_of_surjective e.symm.surjective ▸
    isPreconnected_univ.image _ e.symm.continuous.continuousOn

/-- A ball part that meets another is in it, so they have one label. -/
theorem IsBallPart.disjoint (hP : P.IsProper) {a b : V} {A B : Set K} (ha : P.IsBallPart a A)
    (hb : P.IsBallPart b B) (hab : a ≠ b) : Disjoint A B := by
  rw [disjoint_left]
  intro x hxA hxB
  have hsub : A ⊆ B := ha.isPreconnected.subset_isClopen hb.isClopen ⟨x, hxA, hxB⟩
  obtain ⟨y, hy⟩ := (hP.isConnected a).nonempty
  have hy' := ha.vert_eq.ge hy
  exact disjoint_left.1 (hP.isColouring.disjoint hab) hy (hb.vert_eq.le ⟨hsub hy'.1, hy'.2⟩)

/-- A point in a ball part has its component there. -/
theorem IsBallPart.mem_of_connectedComponent {b : V} {B : Set K} (h : P.IsBallPart b B) {x : K}
    (hx : (connectedComponent x ∩ P.vert b).Nonempty) : x ∈ B := by
  obtain ⟨y, hy, hyb⟩ := hx
  exact isPreconnected_connectedComponent.subset_isClopen h.isClopen
    ⟨y, hy, (h.vert_eq.ge hyb).1⟩ mem_connectedComponent

variable [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite ι]

/-- **The normal blueprint.** -/
theorem exists_normal (hS : Slides hX O col) (hA : Absorbs hX O col) (hP : P.IsProper)
    (hc : IsBoundaryColouring col) (hcon : ∀ j, IsPreconnected (col j))
    (hb : P.IsBuilt hX O col) (hub : ι → V)
    (hhub : ∀ v, P.colour (hub (P.colour v)) = P.colour v) (B : V → Set K) (S : Finset V)
    (hball : ∀ b ∈ S, b ≠ hub (P.colour b) ∧ P.IsBallPart b (B b))
    (hhubS : ∀ v, hub (P.colour v) ∉ S) :
    ∃ (K₁ V₁ : Type) (_ : TopologicalSpace K₁) (_ : Finite V₁) (P₁ : Blueprint K₁ V₁ ι)
      (j : C(K₁, K)) (w : V₁ → V) (L : Multiset V), P₁.IsProper ∧ P₁.IsBuilt hX O col ∧
      IsPart P P₁ j w B S ∧ (∀ v ∈ L, v = hub (P.colour v)) ∧
      P₁.edges.map (Prod.map w w) =
        ((Finset.univ.filter fun v => v ≠ hub (P.colour v) ∧ v ∉ S).val.map fun v =>
          (hub (P.colour v), v)) + L.map (fun v => (v, v)) ∧
      ∀ i, (Finset.univ.filter fun v => v ≠ hub (P.colour v) ∧ P.colour v = i).card +
          L.countP (fun v => P.colour v = i) = P.edges.countP fun e => P.colour e.1 = i := by
  obtain ⟨L, hL, hP', hb', hcount⟩ := exists_stars hS hP hc hcon hb hub hhub
  obtain ⟨K₁, V₁, hK₁, hV₁, P₁, j, w, hP₁, hb₁, hpart, he⟩ := exists_isPart
    (P := { P with edges := EdgeSlides.stars P.colour hub + L.map fun v => (v, v) })
    hA hP' hb' hub L hL rfl B S
    (fun b h => ⟨(hball b h).1, (hball b h).2.isClopen, (hball b h).2.nonempty_homeomorph,
      (hball b h).2.vert_eq⟩)
    hhubS fun a ha b hb hab => (hball a ha).2.disjoint hP (hball b hb).2 hab
  refine ⟨K₁, V₁, hK₁, hV₁, P₁, j, w, L, hP₁, hb₁,
    ⟨hpart.isOpenEmbedding, hpart.range_eq, hpart.injective, hpart.range_label, hpart.vert_eq,
      hpart.colour_eq, hpart.sign⟩, hL, ?_, hcount⟩
  rw [he, Multiset.filter_add, EdgeSlides.stars, Multiset.filter_map, ← Finset.filter_val,
    Finset.filter_filter]
  refine congrArg₂ (· + ·) rfl (Multiset.filter_eq_self.2 fun e he => ?_)
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 he
  exact fun h => hhubS v (hL v hv ▸ h)

omit [Finite ι] in
/-- Vertices other than the hub of a used colour are one fewer. -/
theorem card_nonhub_add_one (hub : ι → V) (hhub : ∀ v, P.colour (hub (P.colour v)) = P.colour v)
    {i : ι} {a : V} (ha : P.colour a = i) :
    (Finset.univ.filter fun v => v ≠ hub (P.colour v) ∧ P.colour v = i).card + 1 =
      (Finset.univ.filter fun v => P.colour v = i).card := by
  have hm : hub i ∈ Finset.univ.filter fun v => P.colour v = i := by simp [← ha, hhub]
  rw [← Finset.card_erase_add_one hm]
  refine congrArg (· + 1) (congrArg Finset.card (Finset.ext fun v => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h2 ▸ h1, h2⟩⟩

end LowDimensionalTopology.Blueprint
