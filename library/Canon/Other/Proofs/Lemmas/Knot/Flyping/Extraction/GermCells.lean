import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsImage
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface
import Canon.Other.Proofs.Lemmas.Knot.Flyping.MirrorCode
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Subsurface

/-!
# Cells that agree with two strips near the link

Two strips along closed polygons have, next to the polygons, no boundary but the polygons. So
when a homeomorphism carries cells onto cells whose white and black surfaces hold the two strips,
the polygons being the link, the surfaces are those strips near the link. Refined so that the
nodes are vertices, these are the cells of a germ along the link.

## Main definitions

* `Canon.Flyping.stripSurface`: the triangles of one strip.
* `Canon.Flyping.IsGermCells`: cells of two frames on the core of two strips.

## Main results

* `Canon.Flyping.exists_isGermCells`
-/

noncomputable section

namespace Canon.Flyping

open Set Filter TriangleSurface PLDisc Function
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] {Z : Finset (ι × Fin N)}
  [DecidableEq Space]

/-- The triangles of one of the strips. -/
def stripSurface (Z : Finset (ι × Fin N)) (p : ι → ℤ → Space) (S : Bool → ι → ℤ → Space)
    (c : Bool) : Finset (Finset Space) :=
  Finset.univ.image fun z : Bool × (ι × Fin N) =>
    (stripTriangle Z c z.1 z.2).image (stripVertices Z p S)

variable {p : ι → ℤ → Space} {S : Bool → ι → ℤ → Space}

theorem iUnion_stripSurface (c : Bool) :
    ⋃ t ∈ stripSurface Z p S c, convexHull ℝ (t : Set Space) = stripSpace Z p S c := by
  rw [stripSurface, Finset.set_biUnion_finset_image]
  simp [stripSpace]

omit [DecidableEq Space] [Fintype ι] [DecidableEq ι] in
/-- The two ends of an edge differ. -/
theorem stripEnd_ne (hN : Even N) (x : ι × Fin N) : stripOddEnd x ≠ stripEvenEnd x := by
  obtain ⟨i, n⟩ := x
  rw [← nodeOfInt_natCast n, (stripEnd_nodeOfInt hN i _).1, (stripEnd_nodeOfInt hN i _).2]
  intro h
  have h' := (even_nodeOfInt hN (oddNode ((n : ℕ) : ℤ))).symm.trans
    ((congrArg (fun m : ι × Fin N => Even (m.2 : ℕ)) h).to_iff.trans
      (even_nodeOfInt hN (evenNode ((n : ℕ) : ℤ))))
  rcases oddNode_evenNode ((n : ℕ) : ℤ) with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a, b, Int.even_add_one] at h' <;> tauto

omit [DecidableEq Space] [Fintype ι] [NeZero N] in
/-- The tips of one strip differ. -/
theorem stripTip_injective (c : Bool) : Injective (stripTip Z c) := by
  intro x y h
  cases c
  · simpa [stripTip] using h
  · by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z <;> simp [stripTip, hx, hy] at h <;> exact h

omit [DecidableEq Space] [Fintype ι] [NeZero N] in
/-- No tip is a node. -/
theorem stripTip_ne_node (c : Bool) (x y : ι × Fin N) : stripTip Z c x ≠ Sum.inl y := by
  cases c
  · simp [stripTip]
  · by_cases hx : x ∈ Z <;> simp [stripTip, hx]

variable (hN : Even N)
  (hΓ : IsStraightComplex (stripTriangles Z) (stripVertices Z p S))

include hN hΓ in
/-- The triangles of a strip are embedded. -/
theorem isEmbedded_stripSurface (c : Bool) : IsEmbedded (stripSurface Z p S c) id := by
  have hmem : ∀ t x, stripTriangle Z c t x ∈ stripTriangles Z := fun t x =>
    Finset.mem_image.2 ⟨(c, t, x), Finset.mem_univ _, rfl⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs t ht => ?_⟩
  · obtain ⟨⟨t, x⟩, -, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.card_image_of_injective _ hΓ.injective]
    cases t <;> simp [stripTriangle, stripEnd_ne hN x, (stripTip_ne_node c _ _).symm,
      (stripTip_injective c).ne_iff, (stripEnd_ne hN x).symm]
  · obtain ⟨⟨t, x⟩, -, rfl⟩ := Finset.mem_image.1 hs
    have h := (hΓ.independent _ (hmem t x)).range
    let f : ↥((stripTriangle Z c t x).image (stripVertices Z p S)) ↪
        ↥(range fun v : ↥(stripTriangle Z c t x) => stripVertices Z p S v) :=
      ⟨fun v => ⟨v.1, (Finset.mem_image.1 v.2).elim fun a ha => ⟨⟨a, ha.1⟩, ha.2⟩⟩,
        fun a b hab => Subtype.ext (congrArg (fun v => (v.1 : Space)) hab :)⟩
    exact h.comp_embedding f
  · obtain ⟨⟨a, x⟩, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨⟨b, y⟩, -, rfl⟩ := Finset.mem_image.1 ht
    rw [Set.image_id, Set.image_id, Set.image_id, ← Finset.image_inter _ _ hΓ.injective]
    simp only [Finset.coe_image]
    by_cases h : stripTriangle Z c a x = stripTriangle Z c b y
    · rw [h, Finset.inter_self, Set.inter_self]
    · simpa using hΓ.meet _ (hmem a x) _ (hmem b y) h

omit [DecidableEq Space] [Fintype ι] [DecidableEq ι] in
/-- On more than two nodes the two neighbours of a node differ. -/
theorem nodeOfInt_succ_ne_pred (hN2 : 2 < N) (k : ℤ) :
    nodeOfInt N (k + 1) ≠ nodeOfInt N (k - 1) := fun h => by
  have h' := congrArg (fun m : Fin N => ((m : ℕ) : ℤ)) h
  simp only [nodeOfInt_val] at h'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show k + 1 - (k - 1) = 2 by ring] at h'
  have := Int.le_of_dvd two_pos (Int.dvd_of_emod_eq_zero h')
  omega

variable (hN2 : 2 < N) (hp : ∀ i, Periodic (p i) (N : ℤ) ∧ ∀ c, Periodic (S c i) (N : ℤ))
  {P : Set Space} (hP : ∀ y, y ∈ P ↔ ∃ i, ∃ k : ℤ, y ∈ segment ℝ (p i k) (p i (k + 1)))

omit [DecidableEq Space] [Fintype ι] in
include hN hp in
/-- An edge of the core has a triangle of each strip. -/
theorem segment_subset_stripTriangle (c : Bool) (i : ι) (k : ℤ) :
    segment ℝ (p i k) (p i (k + 1)) ⊆
      convexHull ℝ (stripVertices Z p S '' stripTriangle Z c false (i, nodeOfInt N k)) := by
  rw [← convexHull_pair]
  refine convexHull_mono ?_
  rw [← apply_nodeOfInt (N := N) (hp i).1 k, ← apply_nodeOfInt (N := N) (hp i).1 (k + 1)]
  rintro _ (rfl | rfl)
  · refine ⟨.inl (i, nodeOfInt N k), ?_, rfl⟩
    rcases oddNode_evenNode k with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp [stripTriangle, stripEnd_nodeOfInt hN, a, b]
  · refine ⟨.inl (i, nodeOfInt N (k + 1)), ?_, rfl⟩
    rcases oddNode_evenNode k with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp [stripTriangle, stripEnd_nodeOfInt hN, a, b]

include hN hΓ hN2 hp hP in
/-- **The boundary of a strip near its core** is the core. -/
theorem eventually_boundary_stripSurface_subset (c : Bool) {x : Space} (hx : x ∈ P) :
    ∀ᶠ y in 𝓝 x, y ∈ (⋃ e ∈ boundary (stripSurface Z p S c), convexHull ℝ (e : Set Space)) →
      y ∈ P := by
  have hT := isEmbedded_stripSurface hN hΓ c
  have hnode : ∀ j n, stripVertices Z p S (.inl (j, nodeOfInt N n)) = p j n := fun j n =>
    apply_nodeOfInt (hp j).1 n
  have hclosed : ∀ e : (boundary (stripSurface Z p S c) : Finset (Finset Space)),
      IsClosed (convexHull ℝ ((e : Finset Space) : Set Space)) := fun e =>
    (Finset.finite_toSet _).isClosed_convexHull ℝ
  filter_upwards [eventually_mem_iUnion_iff hclosed x] with y hy hye
  obtain ⟨e₀, he₀, hy₀⟩ := mem_iUnion₂.1 hye
  obtain ⟨⟨e, he⟩, hxe, hye⟩ := hy.1 (mem_iUnion.2 ⟨⟨e₀, he₀⟩, hy₀⟩)
  suffices h : convexHull ℝ (e : Set Space) ⊆ P from h hye
  obtain ⟨i, k, hxk⟩ := (hP x).1 hx
  obtain ⟨he', hdeg⟩ := TriangleSurface.mem_boundary.1 he
  obtain ⟨he2, τ, hτ, heτ⟩ := mem_edges.1 he'
  have hne : p i k ≠ p i (k + 1) := by
    rw [← hnode, ← hnode]
    refine hΓ.injective.ne fun h => ?_
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have h' := congrArg (fun m : Fin N => Even (m : ℕ)) h
    rw [even_nodeOfInt hN, even_nodeOfInt hN, Int.even_add_one] at h'
    exact iff_not_self h'.to_iff
  set f : Finset Space := {p i k, p i (k + 1)} with hf
  have hfe : f ∈ edges (stripSurface Z p S c) := by
    refine mem_edges.2 ⟨Finset.card_pair hne, _,
      Finset.mem_image_of_mem _ (Finset.mem_univ (false, (i, nodeOfInt N k))), ?_⟩
    simp only [hf, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image]
    rcases oddNode_evenNode k with ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact ⟨⟨.inl (i, nodeOfInt N k), by simp [stripTriangle, stripEnd_nodeOfInt hN, a, b],
        hnode i k⟩, .inl (i, nodeOfInt N (k + 1)),
          by simp [stripTriangle, stripEnd_nodeOfInt hN, a, b], hnode i (k + 1)⟩
  have hxf : x ∈ convexHull ℝ (f : Set Space) := by
    rwa [hf, Finset.coe_pair, convexHull_pair]
  by_cases hef : e = f
  · rw [hef, hf, Finset.coe_pair, convexHull_pair]
    exact fun z hz => (hP z).2 ⟨i, k, hz⟩
  -- the point is a node and an end of the edge
  obtain ⟨hxe', hxf'⟩ := mem_of_mem_convexHull_inter he2 (Finset.card_pair hne) hef
    (hT.edge_inter he' hfe hxe hxf)
  obtain ⟨k₀, rfl⟩ : ∃ k₀, p i k₀ = x := by
    rcases Finset.mem_insert.1 hxf' with h | h
    exacts [⟨k, h.symm⟩, ⟨k + 1, (Finset.mem_singleton.1 h).symm⟩]
  obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) (p i k₀)
  have hepair : e = {p i k₀, w} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hxe', hw]) (by rw [he2, Finset.card_pair hwne.symm])).symm
  obtain ⟨⟨t, z⟩, -, rfl⟩ := Finset.mem_image.1 hτ
  have hin : (.inl (i, nodeOfInt N k₀) : StripVertex Z) ∈ stripTriangle Z c t z := by
    obtain ⟨u, hu, he⟩ := Finset.mem_image.1 (heτ hxe')
    rwa [hΓ.injective (he.trans (hnode i k₀).symm)] at hu
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (heτ hw)
  obtain ⟨hz, ht⟩ := eq_or_eq_of_mem_stripTriangle hN hin
  obtain ⟨k', hk', rfl⟩ : ∃ k', (k' = k₀ ∨ k' = k₀ - 1) ∧ z = (i, nodeOfInt N k') := by
    rcases hz with h | h
    exacts [⟨k₀, .inl rfl, h⟩, ⟨k₀ - 1, .inr rfl, h⟩]
  -- a second triangle at an edge to a tip
  have htwo : ∀ n, u = stripTip Z c (i, nodeOfInt N n) → ∀ t' t'' z' z'',
      stripTriangle Z c t' z' ≠ stripTriangle Z c t'' z'' →
      (∀ v ∈ ({.inl (i, nodeOfInt N k₀), stripTip Z c (i, nodeOfInt N n)} :
        Finset (StripVertex Z)), v ∈ stripTriangle Z c t' z' ∧ v ∈ stripTriangle Z c t'' z'') →
      False := by
    rintro n rfl t' t'' z' z'' hne' hboth
    have key : ∀ t' z', (∀ v ∈ ({.inl (i, nodeOfInt N k₀), stripTip Z c (i, nodeOfInt N n)} :
        Finset (StripVertex Z)), v ∈ stripTriangle Z c t' z') →
        (stripTriangle Z c t' z').image (stripVertices Z p S) ∈
          (stripSurface Z p S c).filter (e ⊆ ·) := fun t' z' h => by
      refine Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (t', z')), ?_⟩
      rw [hepair, ← hnode, ← Finset.image_singleton, ← Finset.image_insert]
      exact Finset.image_subset_image h
    exact hne' (Finset.image_injective hΓ.injective (Finset.card_le_one.1 hdeg.le _
      (key t' z' fun v hv => (hboth v hv).1) _ (key t'' z'' fun v hv => (hboth v hv).2)))
  obtain ⟨ho, he⟩ := stripEnd_nodeOfInt hN i k'
  -- the triangles on an edge differ
  have hpair : stripTriangle Z c false (i, nodeOfInt N k') ≠
      stripTriangle Z c true (i, nodeOfInt N k') := fun h => by
    have hm : (.inl (stripOddEnd (i, nodeOfInt N k')) : StripVertex Z) ∈
        stripTriangle Z c true (i, nodeOfInt N k') := h ▸ by simp [stripTriangle]
    simp [stripTriangle, (stripTip_ne_node c _ _).symm, stripEnd_ne hN] at hm
  have hnb : nodeOfInt N (k₀ + 1) ≠ nodeOfInt N (k₀ - 1) := nodeOfInt_succ_ne_pred hN2 k₀
  have hcore : ∀ n, (n = k₀ + 1 ∨ n = k₀ - 1) → u = .inl (i, nodeOfInt N n) →
      convexHull ℝ (e : Set Space) ⊆ P := by
    rintro n hn rfl
    rw [hepair, Finset.coe_pair, convexHull_pair, hnode]
    intro z hz
    rcases hn with rfl | rfl
    · exact (hP z).2 ⟨i, k₀, hz⟩
    · exact (hP z).2 ⟨i, k₀ - 1, by rwa [sub_add_cancel, segment_symm]⟩
  rcases Int.even_or_odd k₀ with hk | hk
  · -- an even node
    have hodd : ¬ Even (k₀ - 1) := by simpa [Int.even_sub_one] using hk
    have hev : evenNode k' = k₀ := by
      rcases hk' with rfl | rfl <;> simp [evenNode, hk, hodd]
    have hodn : oddNode k' = k₀ + 1 ∨ oddNode k' = k₀ - 1 := by
      rcases hk' with rfl | rfl <;> simp [oddNode, hk, hodd]
    have htip : u = stripTip Z c (i, nodeOfInt N (oddNode k')) →
        convexHull ℝ (e : Set Space) ⊆ P := fun h =>
      (htwo _ h false true _ _ hpair fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [stripTriangle, ho, he, hev]).elim
    have hspoke : u = stripTip Z c (i, nodeOfInt N k₀) →
        convexHull ℝ (e : Set Space) ⊆ P := fun h =>
      (htwo _ h true true (i, nodeOfInt N k₀) (i, nodeOfInt N (k₀ - 1)) (fun heq => by
        have hm : stripTip Z c (i, nodeOfInt N (k₀ + 1)) ∈
            stripTriangle Z c true (i, nodeOfInt N (k₀ - 1)) :=
          heq ▸ by simp [stripTriangle, stripEnd_nodeOfInt hN, oddNode, hk]
        simp [stripTriangle, stripEnd_nodeOfInt hN, evenNode, oddNode, hodd, stripTip_ne_node,
          (stripTip_injective c).eq_iff, hnb] at hm
        have h' := congrArg (fun m : Fin N => Even (m : ℕ)) hm
        simp [even_nodeOfInt hN, hk] at h'
        exact Int.not_even_iff_odd.2 h' hk) fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;>
          simp [stripTriangle, stripEnd_nodeOfInt hN, evenNode, hk, hodd]).elim
    cases t <;> simp only [stripTriangle, cond_false, cond_true, Finset.mem_insert,
      Finset.mem_singleton, ho, he, hev] at hu <;> rcases hu with h | h | h
    exacts [hcore _ hodn h, absurd (by rw [h, hnode]) hwne, htip h,
      absurd (by rw [h, hnode]) hwne, hspoke h, htip h]
  · -- an odd node
    have hk1 : ¬ Even k₀ := Int.not_even_iff_odd.2 hk
    have hev' : Even (k₀ - 1) := by simpa [Int.even_sub_one] using hk1
    obtain rfl : t = false := by
      cases t
      · rfl
      · exact absurd (ht rfl) hk1
    have hodn : oddNode k' = k₀ := by
      rcases hk' with rfl | rfl <;> simp [oddNode, hk1, hev']
    have hevn : evenNode k' = k₀ + 1 ∨ evenNode k' = k₀ - 1 := by
      rcases hk' with rfl | rfl <;> simp [evenNode, hk1, hev']
    simp only [stripTriangle, cond_false, Finset.mem_insert, Finset.mem_singleton, ho, he,
      hodn] at hu
    rcases hu with h | h | h
    · exact absurd (by rw [h, hnode]) hwne
    · exact hcore _ hevn h
    · refine (htwo _ h false false (i, nodeOfInt N k₀) (i, nodeOfInt N (k₀ - 1)) (fun heq => ?_)
        fun v hv => ?_).elim
      · have hm : (.inl (i, nodeOfInt N (k₀ + 1)) : StripVertex Z) ∈
            stripTriangle Z c false (i, nodeOfInt N (k₀ - 1)) :=
          heq ▸ by simp [stripTriangle, stripEnd_nodeOfInt hN, evenNode, hk1]
        simp [stripTriangle, stripEnd_nodeOfInt hN, evenNode, oddNode, hev',
          (stripTip_ne_node c _ _).symm, hnb] at hm
        have h' := congrArg (fun m : Fin N => Even (m : ℕ)) hm
        simp [even_nodeOfInt hN, hk1] at h'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;>
          simp [stripTriangle, stripEnd_nodeOfInt hN, oddNode, hk1, hev']

variable {C C' : Type*} {F : Frame C} {F' : Frame C'}

/-- The cells `A` and `B` of two frames have the core of the two strips as their link, the nodes
as vertices of their triangles and of the edges of the link of `A`, and near the core the white surface
of `B` is the carried strip and its black surface the companion. -/
structure IsGermCells (Z : Finset (ι × Fin N)) (p : ι → ℤ → Space) (S : Bool → ι → ℤ → Space)
    (A : FrameCells F Space) (B : FrameCells F' Space) : Prop where
  linkSet_eq : B.linkSet = A.linkSet
  core_iff : ∀ y, y ∈ A.linkSet ↔ ∃ i, ∃ k : ℤ, y ∈ segment ℝ (p i k) (p i (k + 1))
  full : ∀ t ∈ A.triangles, ∀ a ⊆ t,
    (a : Set Space) ⊆ A.linkSet → convexHull ℝ (a : Set Space) ⊆ A.linkSet
  full' : ∀ t ∈ B.triangles, ∀ a ⊆ t,
    (a : Set Space) ⊆ B.linkSet → convexHull ℝ (a : Set Space) ⊆ B.linkSet
  node_mem : ∀ i k, p i k ∈ vertices A.triangles ∧ p i k ∈ vertices B.whiteTriangles ∧
    p i k ∈ vertices B.mirror.whiteTriangles
  node_link : ∀ i m k,
    p i m ∈ ⋃ e ∈ chainEdges (A.link k) (A.linkLength k), convexHull ℝ (e : Set Space) →
      ∃ j ≤ A.linkLength k, A.link k j = p i m
  near_white : ∀ x ∈ A.linkSet, ∀ᶠ y in 𝓝 x,
    (∃ t ∈ B.whiteTriangles, y ∈ convexHull ℝ (t : Set Space)) ↔ y ∈ stripSpace Z p S true
  near_black : ∀ x ∈ A.linkSet, ∀ᶠ y in 𝓝 x,
    (∃ t ∈ B.mirror.whiteTriangles, y ∈ convexHull ℝ (t : Set Space)) ↔
      y ∈ stripSpace Z p S false

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- The white surface covers the white faces. -/
theorem FrameCells.iUnion_whiteTriangles (B : FrameCells F' Space) :
    ⋃ t ∈ B.whiteTriangles, convexHull ℝ (t : Set Space) =
      ⋃ k, ⋃ t ∈ B.white k, convexHull ℝ (t : Set Space) := by
  ext y
  simp only [mem_iUnion, FrameCells.mem_whiteTriangles, exists_prop]
  exact ⟨fun ⟨t, ⟨k, hk⟩, hy⟩ => ⟨k, t, hk, hy⟩, fun ⟨k, t, hk, hy⟩ => ⟨t, ⟨k, hk⟩, hy⟩⟩

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- The mirrored cells have the same link. -/
theorem FrameCells.linkSet_mirror (B : FrameCells F' Space) : B.mirror.linkSet = B.linkSet := by
  ext y
  simp only [FrameCells.linkSet, FrameCells.mirror, chainEdges_rev, mem_iUnion, exists_prop]
  constructor
  · exact fun ⟨k, e, he, hy⟩ => ⟨_, e, he, hy⟩
  · rintro ⟨k, e, he, hy⟩
    obtain ⟨l, rfl⟩ := F'.mirror.under.surjective k
    exact ⟨l, e, he, hy⟩

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- A vertex of the cells on the link is a vertex of the white surface. -/
theorem FrameCells.mem_vertices_whiteTriangles (B : FrameCells F' Space) {k : C' × Bool} {j : ℕ}
    (hj : j ≤ B.linkLength k) : B.link k j ∈ vertices B.whiteTriangles := by
  obtain ⟨e, he, hje⟩ := exists_mem_chainEdges (p := B.link k) (B.linkLength_pos k) hj
  obtain ⟨t, ht⟩ := Finset.card_pos.1 ((B.card_white_link k e he).symm ▸ Nat.one_pos)
  obtain ⟨htw, het⟩ := Finset.mem_filter.1 ht
  exact mem_vertices.2 ⟨t, FrameCells.mem_whiteTriangles.2 ⟨_, htw⟩, het hje⟩

include hN hΓ hN2 hp in
/-- **Cells of a germ.** When a piecewise affine homeomorphism carries the link of cells `B` onto
that of cells `A`, the core of the two strips, and the strips lie in the images of the white and
of the black faces, both can be refined to cells of the germ. -/
theorem exists_isGermCells (A : FrameCells F Space) (B : FrameCells F' Space)
    (hred : F'.IsReduced) (G : Space ≃ₜ Space) (hG : IsPiecewiseAffineOn G B.space)
    (hlink : G '' B.linkSet = A.linkSet)
    (hcore : ∀ y, y ∈ A.linkSet ↔ ∃ i, ∃ k : ℤ, y ∈ segment ℝ (p i k) (p i (k + 1)))
    (hwhite : stripSpace Z p S true ⊆ G '' ⋃ k, ⋃ t ∈ B.white k, convexHull ℝ (t : Set Space))
    (hblack : stripSpace Z p S false ⊆ G '' ⋃ k, ⋃ t ∈ B.black k, convexHull ℝ (t : Set Space)) :
    ∃ (A' : FrameCells F Space) (B' : FrameCells F' Space), A.IsImage id A' ∧
      B.IsImage G B' ∧ IsGermCells Z p S A' B' := by
  let M : Finset Space := Finset.univ.image fun z : ι × Fin N => p z.1 (z.2 : ℕ)
  have hM : ∀ i k, p i k ∈ M := fun i k =>
    Finset.mem_image.2 ⟨(i, nodeOfInt N k), Finset.mem_univ _, apply_nodeOfInt (hp i).1 k⟩
  have hMA : (M : Set Space) ⊆ A.linkSet := fun y hy => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hcore _).2 ⟨z.1, _, left_mem_segment ℝ _ _⟩
  obtain ⟨A', hA, hAfull, hAv, hAl⟩ := A.exists_refine_vertices M hMA
  obtain ⟨B₁, hB₁, -⟩ := B.exists_isImage G hG
  have hlink₁ : B₁.linkSet = A.linkSet := hB₁.linkSet_eq.trans hlink
  obtain ⟨B', hB₂, hBfull, -, hBl⟩ := B₁.exists_refine_vertices M (hlink₁.symm ▸ hMA)
  have hB : B.IsImage G B' := hB₁.comp hB₂
  have hA' : A'.linkSet = A.linkSet := by rw [hA.linkSet_eq, image_id]
  have hB' : B'.linkSet = A.linkSet := hB.linkSet_eq.trans hlink
  have hnear : ∀ {F'' : Frame C'} (T : FrameCells F'' Space) (c : Bool),
      F''.IsReduced → T.linkSet = A.linkSet →
      stripSpace Z p S c ⊆ ⋃ k, ⋃ t ∈ T.white k, convexHull ℝ (t : Set Space) →
      ∀ x ∈ A.linkSet, ∀ᶠ y in 𝓝 x,
        (∃ t ∈ T.whiteTriangles, y ∈ convexHull ℝ (t : Set Space)) ↔
          y ∈ stripSpace Z p S c := by
    intro F'' T c hred'' hlink'' hsub x hx
    obtain ⟨i, k, hxk⟩ := (hcore x).1 hx
    have hbd : (⋃ e ∈ boundary T.whiteTriangles, convexHull ℝ (e : Set Space)) = A.linkSet :=
      (FrameCells.boundary_space_whiteTriangles hred'').trans hlink''
    have h := FrameCells.isEmbedded_whiteTriangles.eventually_mem_iff_of_subset
      FrameCells.isSurface_whiteTriangles (isEmbedded_stripSurface hN hΓ c) (T := T.whiteTriangles)
      (fun t ht y hy => by
        rw [T.iUnion_whiteTriangles]
        exact hsub ((iUnion_stripSurface (p := p) (S := S) c).subset (mem_iUnion₂.2 ⟨t, ht, hy⟩)))
      (x := x) (by
        rw [iUnion_stripSurface]
        exact mem_iUnion.2 ⟨(false, (i, nodeOfInt N k)),
          segment_subset_stripTriangle hN hp c i k hxk⟩)
      ((eventually_boundary_stripSurface_subset hN hΓ hN2 hp hcore c hx).mono fun y hy h =>
        hbd.symm.subset (hy h))
    exact h.mono fun y hy => by simpa [iUnion_stripSurface] using hy
  have hvertex : ∀ i m, ∃ k, ∃ j ≤ B'.linkLength k, B'.link k j = p i m := fun i m => by
    have hx : p i m ∈ B'.linkSet := hB'.symm ▸ hMA (hM i m)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact ⟨k, hBl _ (hM i m) k hk⟩
  have hwhite' : stripSpace Z p S true ⊆
      ⋃ k, ⋃ t ∈ B'.white k, convexHull ℝ (t : Set Space) :=
    hwhite.trans_eq (by simp only [hB.white_space, image_iUnion])
  have hblack' : stripSpace Z p S false ⊆
      ⋃ k, ⋃ t ∈ B'.mirror.white k, convexHull ℝ (t : Set Space) :=
    hblack.trans_eq (by
      show _ = ⋃ k, ⋃ t ∈ B'.black k, convexHull ℝ (t : Set Space)
      simp only [hB.black_space, image_iUnion])
  refine ⟨A', B', hA, hB, ?_⟩
  refine
    { linkSet_eq := hB'.trans hA'.symm
      core_iff := fun y => by rw [hA']; exact hcore y
      full := hAfull
      full' := hBfull
      node_mem := fun i m => ?_
      node_link := fun i m k => hAl _ (hM i m) k
      near_white := fun x hx => hnear B' true hred hB' hwhite' x (hA'.subset hx)
      near_black := fun x hx =>
        hnear B'.mirror false hred.mirror (B'.linkSet_mirror.trans hB') hblack' x (hA'.subset hx) }
  · obtain ⟨k, j, hj, hjk⟩ := hvertex i m
    refine ⟨hAv (hM i m), hjk ▸ B'.mem_vertices_whiteTriangles hj, ?_⟩
    obtain ⟨l, rfl⟩ := F'.mirror.under.surjective k
    have := B'.mirror.mem_vertices_whiteTriangles (k := l) (Nat.sub_le _ j)
    simpa [FrameCells.mirror, Nat.sub_sub_self hj, hjk] using this

end Canon.Flyping
