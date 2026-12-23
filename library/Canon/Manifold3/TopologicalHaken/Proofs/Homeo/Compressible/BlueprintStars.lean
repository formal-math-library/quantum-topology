/-
Built manifolds with stars at the hubs of the colours.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintAbsorb
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintLinks

/-!
# Stars at the hubs

If bands slide, a built manifold with connected colours is built with stars at any hubs of the
colours and loops there.  If it is connected and all labels of one colour bound balls, all its
labels have that colour.

## Main results

* `LowDimensionalTopology.Blueprint.exists_stars`, `LowDimensionalTopology.Blueprint.IsBuilt.colour_eq_of_balls`.
-/

open AlgebraicTopology Set Topology Function
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.Blueprint

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K]
  {P : Blueprint K V ι} {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}

/-- Bands slide: what is built is built with a reversed or slid pair. -/
abbrev Slides (hX : IsTopologicalManifoldWithBoundary 3 X)
    (O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop)
    (col : ι → Set X) : Prop :=
  ∀ (K V : Type) [TopologicalSpace K] [Finite V] (P : Blueprint K V ι) (G' : Multiset (V × V)),
    P.IsProper → P.IsBuilt hX O col → EdgeSlides.Step P.edges G' →
      { P with edges := G' }.IsBuilt hX O col

/-- Pairs of one colour keep a blueprint proper. -/
theorem IsProper.withEdges (hP : P.IsProper) {G : Multiset (V × V)}
    (hG : EdgeSlides.IsColoured P.colour G) : ({ P with edges := G } : Blueprint K V ι).IsProper :=
  ⟨hP.compactSpace, hP.isManifold, hP.isOrientation, hP.isColouring, hP.isConnected, hG⟩

variable [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- The pairs in stars and loops, by colour. -/
theorem countP_stars_add (c : V → ι) (hub : ι → V) (hhub : ∀ v, c (hub (c v)) = c v)
    (L : Multiset V) (j : ι) :
    (EdgeSlides.stars c hub + L.map fun v => (v, v)).countP (fun e => c e.1 = j) =
      (Finset.univ.filter fun v => v ≠ hub (c v) ∧ c v = j).card + L.countP fun v => c v = j := by
  rw [Multiset.countP_add, EdgeSlides.stars, Multiset.countP_map, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  congr 1
  rw [Multiset.countP_eq_card_filter, ← Finset.filter_val, Finset.card_val, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
  simp [hhub]

variable [Finite ι]

/-- **The pairs slide to stars at the hubs.** -/
theorem exists_stars (hS : Slides hX O col) (hP : P.IsProper) (hc : IsBoundaryColouring col)
    (hcon : ∀ j, IsPreconnected (col j)) (hb : P.IsBuilt hX O col) (hub : ι → V)
    (hhub : ∀ v, P.colour (hub (P.colour v)) = P.colour v) :
    ∃ L : Multiset V, (∀ v ∈ L, v = hub (P.colour v)) ∧
      ({ P with edges := EdgeSlides.stars P.colour hub + L.map fun v => (v, v) } :
        Blueprint K V ι).IsProper ∧
      ({ P with edges := EdgeSlides.stars P.colour hub + L.map fun v => (v, v) } :
        Blueprint K V ι).IsBuilt hX O col ∧
      ∀ j, (Finset.univ.filter fun v => v ≠ hub (P.colour v) ∧ P.colour v = j).card +
          L.countP (fun v => P.colour v = j) = P.edges.countP fun e => P.colour e.1 = j := by
  obtain ⟨L, hL, hsteps⟩ := EdgeSlides.exists_reflTransGen_stars hub P.edges hP.colour_eq
    fun a => hb.linked hP hc hcon (hhub a).symm
  suffices ∀ G, Relation.ReflTransGen EdgeSlides.Step P.edges G →
      EdgeSlides.IsColoured P.colour G ∧
        ({ P with edges := G } : Blueprint K V ι).IsBuilt hX O col ∧
        ∀ j, G.countP (fun e => P.colour e.1 = j) = P.edges.countP fun e => P.colour e.1 = j by
    obtain ⟨h1, h2, h3⟩ := this _ hsteps
    exact ⟨L, hL, hP.withEdges h1, h2,
      fun j => (countP_stars_add P.colour hub hhub L j).symm.trans (h3 j)⟩
  intro G hG
  induction hG with
  | refl => exact ⟨hP.colour_eq, hb, fun j => rfl⟩
  | @tail G' G'' _ hs ih =>
    exact ⟨hs.isColoured ih.1,
      hS K V { P with edges := G' } G'' (hP.withEdges ih.1) ih.2.1 hs,
      fun j => (hs.countP_eq ih.1 j).trans (ih.2.2 j)⟩

omit [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite ι] in
/-- **If the labels of one colour bound balls, every label has it.** -/
theorem IsBuilt.colour_eq_of_balls [Finite V] [PreconnectedSpace X] (hP : P.IsProper)
    (hb : P.IsBuilt hX O col) {j : ι} {B : V → Set K}
    (hB : ∀ v, P.colour v = j → P.IsBallPart v (B v)) {a : V} (ha : P.colour a = j) (b : V) :
    P.colour b = j := by
  obtain ⟨D, φ, g, -, -, hedges, hends⟩ := hb
  have := hP.compactSpace
  have := hX.t2Space
  have hcol : ∀ i, P.colour (g i).1 = P.colour (g i).2 := fun i =>
    hP.colour_eq _ (hedges ▸ Multiset.mem_map_of_mem g (Finset.mem_univ i))
  let U : Set K := ⋃ v : {v // P.colour v = j}, B v.1
  have hU : IsClopen U := isClopen_iUnion_of_finite fun v => (hB v.1 v.2).isClopen
  have hUv : ∀ {v : V} {x : K}, x ∈ P.vert v → (x ∈ U ↔ P.colour v = j) := by
    intro v x hx
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨⟨v, h⟩, ((hB v h).vert_eq.ge hx).1⟩⟩
    obtain ⟨⟨w, hw⟩, hxw⟩ := mem_iUnion.1 h
    have hxw' : x ∈ P.vert w :=
      (hB w hw).vert_eq.le ⟨hxw, hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨v, hx⟩)⟩
    exact (by_contra fun hne => disjoint_left.1 (hP.isColouring.disjoint hne) hxw' hx : w = v) ▸ hw
  -- the part of the space over these balls, and the rest
  let S : Set K → (ι → Prop) → Set X := fun A p => (fun x => (φ x : X)) '' A ∪
    ⋃ i : {i : Fin D.num // p (P.colour (g i).1)}, D.band '' ({i.1} ×ˢ (univ ×ˢ Icc (-1) 1))
  have hS : ∀ {A}, IsClosed A → ∀ p, IsClosed (S A p) := fun hA p =>
    ((hA.isCompact.image (continuous_subtype_val.comp φ.continuous)).isClosed).union
      (isClosed_iUnion_of_finite fun i => ((isCompact_singleton.prod
        (isCompact_univ.prod isCompact_Icc)).image D.isOpenEmbedding.continuous).isClosed)
  -- a point of a closed band in the core is an end, and its label has the colour of the band
  have hband : ∀ {i z t x}, t ∈ Icc (-1 : ℝ) 1 → D.band (i, z, t) = φ x →
      (x ∈ U ↔ P.colour (g i).1 = j) := by
    intro i z t x ht e
    have h1 : |t| = 1 := (abs_le.2 ht).antisymm (D.band_mem_core_iff.1 (e ▸ (φ x).2))
    rcases (abs_eq zero_le_one).1 h1 with rfl | rfl
    · obtain ⟨y, hy, hy'⟩ := hends i z true
      rw [if_pos rfl] at hy hy'
      rw [← φ.injective (Subtype.ext (hy'.trans e)), hUv hy]
    · obtain ⟨y, hy, hy'⟩ := hends i z false
      simp only [Bool.false_eq_true, if_false] at hy hy'
      rw [← φ.injective (Subtype.ext (hy'.trans e)), hUv hy, hcol]
  by_contra hbj
  have hcover : ∀ y, y ∈ S U (· = j) ∪ S Uᶜ (· ≠ j) := fun y => by
    by_cases hy : y ∈ D.core
    · by_cases hu : φ.symm ⟨y, hy⟩ ∈ U
      · exact Or.inl (Or.inl ⟨_, hu, by simp⟩)
      · exact Or.inr (Or.inl ⟨_, hu, by simp⟩)
    · obtain ⟨⟨i, z, t⟩, ht, rfl⟩ := not_not.1 hy
      have hI : (i, z, t) ∈ ({i} : Set (Fin D.num)) ×ˢ ((univ : Set CylinderPush.Disc) ×ˢ
          Icc (-1 : ℝ) 1) := ⟨rfl, trivial, abs_le.1 (le_of_lt (show |t| < 1 from ht))⟩
      by_cases hi : P.colour (g i).1 = j
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, _, hI, rfl⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, _, hI, rfl⟩))
  obtain ⟨x, hx⟩ := (hP.isConnected a).nonempty
  obtain ⟨x', hx'⟩ := (hP.isConnected b).nonempty
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := X))
    _ _ (hS hU.isClosed (· = j)) (hS hU.compl.isClosed (· ≠ j)) (fun y _ => hcover y)
    ⟨_, trivial, Or.inl ⟨x, (hUv hx).2 ha, rfl⟩⟩
    ⟨_, trivial, Or.inl ⟨x', fun h => hbj ((hUv hx').1 h), rfl⟩⟩
  rcases hy with ⟨u, hu, e⟩ | hy <;> rcases hy' with ⟨u', hu', e'⟩ | hy'
  · exact hu' (φ.injective (Subtype.ext (e.trans e'.symm)) ▸ hu)
  · obtain ⟨⟨i, hi⟩, ⟨i', z, t⟩, ⟨hi', -, ht⟩, e'⟩ := mem_iUnion.1 hy'
    obtain rfl : i' = i := hi'
    exact hi ((hband ht (e'.trans e.symm)).1 hu)
  · obtain ⟨⟨i, hi⟩, ⟨i', z, t⟩, ⟨hi', -, ht⟩, e⟩ := mem_iUnion.1 hy
    obtain rfl : i' = i := hi'
    exact hu' ((hband ht (e.trans e'.symm)).2 hi)
  · obtain ⟨⟨i, hi⟩, ⟨i', z, t⟩, ⟨hi', -, -⟩, e⟩ := mem_iUnion.1 hy
    obtain ⟨⟨k, hk⟩, ⟨k', z', t'⟩, ⟨hk', -, -⟩, e'⟩ := mem_iUnion.1 hy'
    obtain rfl : i' = i := hi'
    obtain rfl : k' = k := hk'
    have hik : i' = k' := congrArg Prod.fst (D.isOpenEmbedding.injective (e.trans e'.symm))
    exact hk (hik ▸ hi)

end LowDimensionalTopology.Blueprint
