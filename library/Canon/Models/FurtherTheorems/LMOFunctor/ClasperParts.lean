/-
The connected components of a graph clasper are graph claspers.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.Pieces

/-!
# The parts of a graph clasper

The leaves, disk-leaves, nodes and edges of a graph clasper that lie in a union of connected
components of its surface form a graph clasper.  Its solid tori are those of the edges in it.

## Main definitions and results

* `FurtherTheorems.ClasperComponents.IsComponentUnion`: unions of connected components.
* `FurtherTheorems.ClasperComponents.part`: the part of a graph clasper in such a union.
* `FurtherTheorems.ClasperComponents.exists_isSurgeryTube_part`: its solid tori.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.ClasperComponents

open Clasper

variable {nl nd nn ne nl' nd' nn' ne' : ℕ}

/-- The constituents of a part of a decomposed surface among those of the surface. -/
def partConstituent (a : Fin nl' → Fin nl) (b : Fin nd' → Fin nd) (c : Fin nn' → Fin nn) :
    Fin nl' ⊕ Fin nd' ⊕ Fin nn' → Fin nl ⊕ Fin nd ⊕ Fin nn :=
  Sum.map a (Sum.map b c)

/-- The places of a part of a decomposed surface among those of the surface. -/
def partPlace (a : Fin nl' → Fin nl) (b : Fin nd' → Fin nd) (c : Fin nn' → Fin nn) :
    Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  Sum.map a (Sum.map b (Prod.map c id))

variable {a : Fin nl' → Fin nl} {b : Fin nd' → Fin nd} {c : Fin nn' → Fin nn} {d : Fin ne' → Fin ne}

/-- The constituent at a place of a part. -/
theorem endConstituent_partPlace (x : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3) :
    endConstituent (partPlace a b c x) = partConstituent a b c (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The slot of a place of a part. -/
theorem endSlot_partPlace (x : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3) :
    endSlot (partPlace a b c x) = endSlot x := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The chart domain of a constituent of a part. -/
theorem chartDomain_partConstituent (x : Fin nl' ⊕ Fin nd' ⊕ Fin nn') :
    chartDomain (partConstituent a b c x) = chartDomain x := by
  rcases x with l | d | v <;> rfl

/-- The places at a constituent of a part are places of the part. -/
theorem exists_partPlace {X : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {y : Fin nl' ⊕ Fin nd' ⊕ Fin nn'}
    (h : endConstituent X = partConstituent a b c y) : ∃ x, X = partPlace a b c x := by
  rcases X with l | d | ⟨v, k⟩ <;> rcases y with l' | d' | v' <;>
    simp only [endConstituent, partConstituent, Sum.map_inl, Sum.map_inr, id_eq, reduceCtorEq,
      Sum.inl.injEq, Sum.inr.injEq] at h
  · exact ⟨.inl l', by rw [h]; rfl⟩
  · exact ⟨.inr (.inl d'), by rw [h]; rfl⟩
  · exact ⟨.inr (.inr (v', k)), by rw [show v = c v' from h]; rfl⟩

/-- Distinct constituents of a part are distinct. -/
theorem partConstituent_injective (ha : Injective a) (hb : Injective b) (hc : Injective c) :
    Injective (partConstituent a b c) :=
  Sum.map_injective.2 ⟨ha, Sum.map_injective.2 ⟨hb, hc⟩⟩

/-- Distinct places of a part are distinct. -/
theorem partPlace_injective (ha : Injective a) (hb : Injective b) (hc : Injective c) :
    Injective (partPlace a b c) :=
  Sum.map_injective.2 ⟨ha, Sum.map_injective.2 ⟨hb, hc.prodMap injective_id⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The charts of a part of a decomposed surface, which holds with an edge the constituents at its
ends and with a constituent the edges at it, form an atlas. -/
theorem IsAtlas.part (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (ha : Injective a) (hb : Injective b) (hc : Injective c) (hd : Injective d)
    {ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool}
    (he : ∀ x, ends (partPlace a b c x) = (d (ends' x).1, (ends' x).2)) :
    IsAtlas o γ (leaf ∘ a) (diskLeaf ∘ b) (node ∘ c) (edge ∘ d) ends' (twist ∘ d)
      (χ ∘ partConstituent a b c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun x => ?_, fun x p hp => ?_, fun l => h3 _, fun l => h4 _, fun v => h5 _, fun x => ?_,
    fun x x' p p' hp hp' => ?_, fun l => h8 _, fun v => h9 _, fun l => h10 _⟩
  · rw [← chartDomain_partConstituent (a := a) (b := b) (c := c)]
    exact h1 _
  · rw [← chartDomain_partConstituent (a := a) (b := b) (c := c)] at hp
    exact h2 _ p hp
  · have := h6 (partPlace a b c x)
    rw [he, endConstituent_partPlace, endSlot_partPlace] at this
    exact this
  · rw [← chartDomain_partConstituent (a := a) (b := b) (c := c)] at hp hp'
    refine (h7 _ _ p p' hp hp').trans
      (or_congr (and_congr_left' (partConstituent_injective ha hb hc).eq_iff) ⟨?_, ?_⟩)
    · rintro ⟨X, Y, hXY, e, hX, hY, q, hq, e1, e2⟩
      obtain ⟨x, rfl⟩ := exists_partPlace hX
      obtain ⟨y, rfl⟩ := exists_partPlace hY
      rw [endConstituent_partPlace] at hX hY
      rw [he, he] at e
      rw [endSlot_partPlace] at e1
      rw [endSlot_partPlace, he] at e2
      exact ⟨x, y, fun e => hXY (e ▸ rfl), hd e, partConstituent_injective ha hb hc hX,
        partConstituent_injective ha hb hc hY, q, hq, e1, e2⟩
    · rintro ⟨x, y, hxy, e, rfl, rfl, q, hq, e1, e2⟩
      refine ⟨partPlace a b c x, partPlace a b c y, (partPlace_injective ha hb hc).ne hxy, ?_,
        endConstituent_partPlace x, endConstituent_partPlace y, q, hq, ?_, ?_⟩
      · rw [he, he, e]
      · rw [endSlot_partPlace, e1]
      · rw [endSlot_partPlace, he, e2]
        rfl


omit [TopologicalSpace M] in
/-- The charts of a part lie among those of the surface, and so do the solid tori. -/
theorem part_charts {κ : Fin ne × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool}
    (he : ∀ x, ends (partPlace a b c x) = (d (ends' x).1, (ends' x).2)) :
    (⋃ x, (χ ∘ partConstituent a b c) x '' chartDomain x) ⊆ ⋃ x, χ x '' chartDomain x ∧
      ∀ x t w, ‖w‖ ≤ 1 → κ (d (ends' x).1, (ends' x).2) (t, w) =
        (χ ∘ partConstituent a b c) (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  refine ⟨iUnion_subset fun x => ?_, fun x t w hw => ?_⟩
  · rw [← chartDomain_partConstituent (a := a) (b := b) (c := c)]
    exact subset_iUnion (fun y => χ y '' chartDomain y) _
  · have := hκ (partPlace a b c x) t w hw
    rw [he, endConstituent_partPlace, endSlot_partPlace] at this
    exact this

/-- The leaf, disk-leaf or node of a number. -/
def piece (leaf : Fin nl → Set M) (diskLeaf : Fin nd → Set M) (node : Fin nn → Set M) :
    Fin nl ⊕ Fin nd ⊕ Fin nn → Set M :=
  Sum.elim leaf (Sum.elim diskLeaf node)

/-- The piece of a constituent is the image of the standard piece under its chart. -/
theorem piece_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : piece leaf diskLeaf node c = χ c '' stdPiece c := by
  rcases c with l | d | v
  exacts [h.2.2.1 l, h.2.2.2.1 d, h.2.2.2.2.1 v]

/-- A constituent is connected and not empty. -/
theorem isConnected_piece (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsConnected (piece leaf diskLeaf node c) := by
  rw [piece_eq h]
  have hc : IsConnected (stdPiece c) := by
    rcases c with l | d | v
    · exact ⟨⟨_, zero_one_mem_stdAnnulus⟩, isPreconnected_stdAnnulus⟩
    · exact ⟨⟨_, zero_one_mem_stdDisc⟩, convex_stdDisc.isPreconnected⟩
    · exact ⟨⟨_, zero_one_mem_stdDisc⟩, convex_stdDisc.isPreconnected⟩
  exact hc.image _ ((h.1 c).continuousOn.mono (stdPiece_subset_chartDomain c))

/-- An edge is connected and not empty. -/
theorem isConnected_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : IsConnected (edge (ends x).1) := by
  rw [h.2.2.2.2.2.1 x]
  exact (IsConnected.image ⟨⟨_, two_mem_stdBand⟩, convex_stdBand.isPreconnected⟩ _
    (contDiff_slotRot _).continuous.continuousOn).image _
      ((h.1 _).continuousOn.mono (slotRot_image_stdBand_subset_chartDomain x))

/-- An edge meets the constituents at its ends. -/
theorem piece_inter_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (piece leaf diskLeaf node (endConstituent x) ∩ edge (ends x).1).Nonempty := by
  rw [piece_eq h, h.2.2.2.2.2.1 x]
  refine ⟨χ (endConstituent x) (slotRot (endSlot x) (0, 2)), ⟨_, ?_, rfl⟩,
    ⟨_, ⟨_, two_mem_stdBand, rfl⟩, rfl⟩⟩
  have := slotRot_two_mem_stdAnnulus (endSlot x)
  rcases x with l | d | ⟨v, k⟩
  exacts [this, this.1, this.1]


/-- The set `K` is a union of connected components of `S`. -/
def IsComponentUnion (S K : Set M) : Prop :=
  K ⊆ S ∧ ∀ T ⊆ S, IsPreconnected T → (T ∩ K).Nonempty → T ⊆ K

/-- The numbers of the sets `s i` that lie in `K`. -/
def inside {n : ℕ} (s : Fin n → Set M) (K : Set M) (i : Fin (Nat.card {i // s i ⊆ K})) : Fin n :=
  ((Finite.equivFin {i // s i ⊆ K}).symm i).1

omit [TopologicalSpace M] in
/-- The numbering is injective. -/
theorem inside_injective {n : ℕ} (s : Fin n → Set M) (K : Set M) : Injective (inside s K) :=
  Subtype.val_injective.comp (Equiv.injective _)

omit [TopologicalSpace M] in
/-- The numbered sets lie in `K`. -/
theorem inside_subset {n : ℕ} (s : Fin n → Set M) (K : Set M) (i : Fin (Nat.card {i // s i ⊆ K})) :
    s (inside s K i) ⊆ K :=
  ((Finite.equivFin {i // s i ⊆ K}).symm i).2

omit [TopologicalSpace M] in
/-- Every set in `K` is numbered. -/
theorem exists_inside {n : ℕ} {s : Fin n → Set M} {K : Set M} {i : Fin n} (h : s i ⊆ K) :
    ∃ j, inside s K j = i :=
  ⟨Finite.equivFin {i // s i ⊆ K} ⟨i, h⟩, by rw [inside, Equiv.symm_apply_apply]⟩

/-- An edge lies in a union of components exactly when the constituents at its ends do. -/
theorem edge_subset_iff (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S K : Set M}
    (hS : S = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)
    (hK : IsComponentUnion S K) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    edge (ends x).1 ⊆ K ↔ piece leaf diskLeaf node (endConstituent x) ⊆ K := by
  have h1 : piece leaf diskLeaf node (endConstituent x) ⊆ S := by
    rw [hS]
    rcases x with l | d | ⟨v, k⟩
    · exact fun p hp => Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨l, hp⟩)))
    · exact fun p hp => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hp⟩)))
    · exact fun p hp => Or.inl (Or.inr (mem_iUnion.2 ⟨v, hp⟩))
  have h2 : edge (ends x).1 ⊆ S := by
    rw [hS]
    exact fun p hp => Or.inr (mem_iUnion.2 ⟨_, hp⟩)
  obtain ⟨z, hz, hz'⟩ := piece_inter_edge h x
  exact ⟨fun he => hK.2 _ h1 (isConnected_piece h _).isPreconnected ⟨z, hz, he hz'⟩,
    fun hp => hK.2 _ h2 (isConnected_edge h _).isPreconnected ⟨z, hz', hp hz⟩⟩

/-- The incidences of a union of components. -/
theorem exists_partEnds (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S K : Set M}
    (hS : S = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)
    (hK : IsComponentUnion S K) :
    ∃ ends' : Fin (Nat.card {l // leaf l ⊆ K}) ⊕ Fin (Nat.card {d // diskLeaf d ⊆ K}) ⊕
        Fin (Nat.card {v // node v ⊆ K}) × Fin 3 ≃ Fin (Nat.card {e // edge e ⊆ K}) × Bool,
      ∀ x, ends (partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x) =
        (inside edge K (ends' x).1, (ends' x).2) := by
  have hin : ∀ x, ∃ j, inside edge K j =
      (ends (partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x)).1 := fun x =>
    exists_inside ((edge_subset_iff h hS hK _).2 (by
      rw [endConstituent_partPlace]
      rcases x with l | d | ⟨v, k⟩
      exacts [inside_subset leaf K l, inside_subset diskLeaf K d, inside_subset node K v]))
  choose j hj using hin
  have hinj : Injective fun x => (j x,
      (ends (partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x)).2) := fun x y e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine partPlace_injective (inside_injective _ _) (inside_injective _ _)
      (inside_injective _ _) (ends.injective (Prod.ext ?_ e2))
    rw [← hj, ← hj]
    exact congrArg _ e1
  refine ⟨Equiv.ofBijective _ ⟨hinj, fun ⟨i, t⟩ => ?_⟩, fun x => ?_⟩
  · have hX : piece leaf diskLeaf node (endConstituent (ends.symm (inside edge K i, t))) ⊆ K := by
      rw [← edge_subset_iff h hS hK, Equiv.apply_symm_apply]
      exact inside_subset edge K i
    have : ∃ x, ends.symm (inside edge K i, t) =
        partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x := by
      revert hX
      generalize ends.symm (inside edge K i, t) = X
      rcases X with l | d | ⟨v, k⟩ <;> intro hX
      · obtain ⟨l', rfl⟩ := exists_inside (s := leaf) hX
        exact ⟨.inl l', rfl⟩
      · obtain ⟨d', rfl⟩ := exists_inside (s := diskLeaf) hX
        exact ⟨.inr (.inl d'), rfl⟩
      · obtain ⟨v', rfl⟩ := exists_inside (s := node) hX
        exact ⟨.inr (.inr (v', k)), rfl⟩
    obtain ⟨x, hx⟩ := this
    have e : ends (partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x) =
        (inside edge K i, t) := by rw [← hx, Equiv.apply_symm_apply]
    have e2 := congrArg Prod.snd e
    exact ⟨x, Prod.ext (inside_injective edge K ((hj x).trans (congrArg Prod.fst e))) e2⟩
  · exact Prod.ext (hj x).symm rfl

/-- **A part of a graph clasper**: the pieces that lie in a union of components of its surface. -/
def part (G : GraphClasper o γ) (K : Set M) (hK : IsComponentUnion G.carrier K) :
    GraphClasper o γ where
  numLeaves := Nat.card {l // G.leaf l ⊆ K}
  numDiskLeaves := Nat.card {d // G.diskLeaf d ⊆ K}
  numNodes := Nat.card {v // G.node v ⊆ K}
  numEdges := Nat.card {e // G.edge e ⊆ K}
  leaf := G.leaf ∘ inside G.leaf K
  diskLeaf := G.diskLeaf ∘ inside G.diskLeaf K
  node := G.node ∘ inside G.node K
  edge := G.edge ∘ inside G.edge K
  exists_atlas' := by
    obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
    obtain ⟨ends', he⟩ := exists_partEnds h rfl hK
    exact ⟨ends', _, _, IsAtlas.part h (inside_injective _ _) (inside_injective _ _)
      (inside_injective _ _) (inside_injective _ _) he⟩

variable {G : GraphClasper o γ} {K : Set M} (hK : IsComponentUnion G.carrier K)

/-- The surface of a part is the union of components. -/
theorem carrier_part : (part G K hK).carrier = K := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro z (((hz | hz) | hz) | hz) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exacts [inside_subset _ _ i hi, inside_subset _ _ i hi, inside_subset _ _ i hi,
      inside_subset _ _ i hi]
  · have hsub := hK.2
    rcases hK.1 hz with ((hz' | hz') | hz') | hz' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    · obtain ⟨j, hj⟩ := exists_inside (s := G.leaf) (K := K) (i := i) (hsub _
        (G.leaf_subset_carrier i) (isConnected_piece h (.inl i)).isPreconnected ⟨z, hi, hz⟩)
      exact .inl (.inl (.inl (mem_iUnion.2 ⟨j, by rw [← hj] at hi; exact hi⟩)))
    · obtain ⟨j, hj⟩ := exists_inside (s := G.diskLeaf) (K := K) (i := i) (hsub _
        (G.diskLeaf_subset_carrier i) (G.isPreconnected_diskLeaf i) ⟨z, hi, hz⟩)
      exact .inl (.inl (.inr (mem_iUnion.2 ⟨j, by rw [← hj] at hi; exact hi⟩)))
    · obtain ⟨j, hj⟩ := exists_inside (s := G.node) (K := K) (i := i) (hsub _
        (G.node_subset_carrier i) (G.isPreconnected_node i) ⟨z, hi, hz⟩)
      exact .inl (.inr (mem_iUnion.2 ⟨j, by rw [← hj] at hi; exact hi⟩))
    · have hE := isConnected_edge h (ends.symm (i, false))
      rw [Equiv.apply_symm_apply] at hE
      obtain ⟨j, hj⟩ := exists_inside (s := G.edge) (K := K) (i := i) (hsub _
        (fun p hp => .inr (mem_iUnion.2 ⟨i, hp⟩)) hE.isPreconnected ⟨z, hi, hz⟩)
      exact .inr (mem_iUnion.2 ⟨j, by rw [← hj] at hi; exact hi⟩)


omit [TopologicalSpace M] in
/-- The constituents of the part in `K` lie in `K`. -/
theorem piece_partConstituent_subset (x : Fin (Nat.card {l // leaf l ⊆ K}) ⊕
      Fin (Nat.card {d // diskLeaf d ⊆ K}) ⊕ Fin (Nat.card {v // node v ⊆ K})) :
    piece leaf diskLeaf node
      (partConstituent (inside leaf K) (inside diskLeaf K) (inside node K) x) ⊆ K := by
  rcases x with l | d | v
  exacts [inside_subset leaf K l, inside_subset diskLeaf K d, inside_subset node K v]

/-- The charts of disjoint unions of components do not meet. -/
theorem disjoint_charts (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S K K' : Set M}
    (hS : S = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)
    (hK : IsComponentUnion S K) (hK' : IsComponentUnion S K') (hd : Disjoint K K') :
    Disjoint
      (⋃ x, (χ ∘ partConstituent (inside leaf K) (inside diskLeaf K) (inside node K)) x ''
        chartDomain x)
      (⋃ x, (χ ∘ partConstituent (inside leaf K') (inside diskLeaf K') (inside node K')) x ''
        chartDomain x) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨y, q, hq, e⟩ := mem_iUnion.1 hz'
  have hx := piece_partConstituent_subset (leaf := leaf) (diskLeaf := diskLeaf) (node := node) x
  have hy := piece_partConstituent_subset (leaf := leaf) (diskLeaf := diskLeaf) (node := node) y
  rw [← chartDomain_partConstituent (a := inside leaf K) (b := inside diskLeaf K)
    (c := inside node K)] at hp
  rw [← chartDomain_partConstituent (a := inside leaf K') (b := inside diskLeaf K')
    (c := inside node K')] at hq
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp hq).1 e.symm with ⟨e, -⟩ | ⟨X, Y, -, e, hX, hY, -⟩
  · obtain ⟨z, hz⟩ := (isConnected_piece h (partConstituent (inside leaf K) (inside diskLeaf K)
      (inside node K) x)).nonempty
    exact disjoint_left.1 hd (hx hz) (hy (e ▸ hz))
  · rw [← hX, ← edge_subset_iff h hS hK] at hx
    rw [← hY, ← edge_subset_iff h hS hK', ← e] at hy
    obtain ⟨z, hz⟩ := (isConnected_edge h X).nonempty
    exact disjoint_left.1 hd (hx hz) (hy hz)

/-- **The solid tori of the parts** of a graph clasper are those of their edges.  They lie in
neighbourhoods of the parts, which are disjoint for disjoint parts. -/
theorem exists_isSurgeryTube_part {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (h : G.IsSurgeryTube U κ) :
    ∃ V : Set M → Set M, (∀ K (hK : IsComponentUnion G.carrier K), V K ⊆ U ∧
        (part G K hK).IsSurgeryTube (V K) fun x => κ (inside G.edge K x.1, x.2)) ∧
      ∀ K K', IsComponentUnion G.carrier K → IsComponentUnion G.carrier K' → Disjoint K K' →
        Disjoint (V K) (V K') := by
  obtain ⟨ends, twist, χ, hχ, rfl, hκ⟩ := h
  refine ⟨fun K => ⋃ x, (χ ∘ partConstituent (inside G.leaf K) (inside G.diskLeaf K)
    (inside G.node K)) x '' chartDomain x, fun K hK => ?_, fun K K' hK hK' hd =>
      disjoint_charts hχ rfl hK hK' hd⟩
  obtain ⟨ends', he⟩ := exists_partEnds hχ rfl hK
  have h := part_charts hκ he
  exact ⟨h.1, ends', _, _, IsAtlas.part hχ (inside_injective _ _) (inside_injective _ _)
    (inside_injective _ _) (inside_injective _ _) he, rfl, h.2⟩

end FurtherTheorems.ClasperComponents
end
