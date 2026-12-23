/-
Tests for elementary discs, normal surfaces and normal coordinates.
-/
import Canon.NormalSurface.Basic
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.NormalSurface.HingedTetrahedra
import Canon.Lemmas.NormalSurface.DiscCut
import Canon.Lemmas.NormalSurface.VertexBound
import Canon.Lemmas.Checks.NormalSurface.DiscBoundary
import Canon.Lemmas.Checks.NormalSurface.DiscTypes
import Canon.Lemmas.FurtherNotions.NormalSurface.ElementaryDiscs
import Canon.Lemmas.FurtherNotions.NormalSurface.Flat
import Mathlib.Tactic

namespace TriangulationB

namespace NormalSurfaceSanity

open AbstractSimplicialComplex NormalSurface Set

variable {X : Type*} [TopologicalSpace X]

/-! ### Elementary discs -/

/-- An elementary disc of a tetrahedron lies in that tetrahedron. -/
theorem subset_simplex_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) : δ ⊆ T.simplex s.1 := by
  obtain ⟨φ, c, -, -, hface, -, -, rfl⟩ := h
  refine image_mono (preimage_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [← hface s.1 subset_rfl]
  exact ⟨x, hx.1, rfl⟩

/-- An elementary disc is compact. -/
theorem isCompact_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) : IsCompact δ := by
  obtain ⟨φ, c, hcont, -, hface, -, -, rfl⟩ := h
  have hsub : φ '' flatSection s.1 c ⊆ T.complex.stdRealization := by
    rintro _ ⟨x, hx, rfl⟩
    refine closedFace_subset_realization _ s.2.1 ?_
    rw [← hface s.1 subset_rfl]
    exact ⟨x, hx.1, rfl⟩
  exact isCompact_image_preimage T hsub
    ((isCompact_flatSection s.1 c).image_of_continuousOn (hcont.mono fun x hx => hx.1))

/-- An elementary disc meets the edge spanned by two vertices of its tetrahedron exactly when it
separates them: when one of them lies on the marked side of its type and the other does not. -/
theorem inter_simplex_pair_nonempty_iff {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) {u v : Fin T.numVertices} (hu : u ∈ s.1) (hv : v ∈ s.1)
    (huv : u ≠ v) :
    (δ ∩ T.simplex {u, v}).Nonempty ↔ (u ∈ discCut s.1 k ↔ v ∉ discCut s.1 k) := by
  obtain ⟨φ, c, -, hinj, hface, hneg, hpos, rfl⟩ := h
  have hsubuv : ({u, v} : Finset (Fin T.numVertices)) ⊆ s.1 := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv
  have hsub : φ '' flatSection s.1 c ∩ closedFace {u, v} ⊆ T.complex.stdRealization :=
    fun x hx => closedFace_subset_realization _ s.2.1 (closedFace_mono hsubuv hx.2)
  have hc : ∀ w ∈ s.1, (w ∈ discCut s.1 k → c w < 0) ∧ (w ∉ discCut s.1 k → 0 < c w) :=
    fun w hw => ⟨fun hw' => hneg w hw', fun hw' => hpos w (Finset.mem_sdiff.mpr ⟨hw, hw'⟩)⟩
  have hcu : c u ≠ 0 := by
    by_cases hd : u ∈ discCut s.1 k
    · exact ((hc u hu).1 hd).ne
    · exact ((hc u hu).2 hd).ne'
  have hcv : c v ≠ 0 := by
    by_cases hd : v ∈ discCut s.1 k
    · exact ((hc v hv).1 hd).ne
    · exact ((hc v hv).2 hd).ne'
  have key : (T.toHomeomorph '' (Subtype.val ⁻¹' (φ '' flatSection s.1 c)) ∩
      T.simplex {u, v}).Nonempty ↔ c u * c v < 0 := by
    rw [image_preimage_inter_simplex, image_preimage_nonempty_iff T hsub,
      image_flatSection_inter_pair_nonempty_iff hu hv huv hinj (hface _ hsubuv) hcu hcv]
  refine key.trans ?_
  by_cases hdu : u ∈ discCut s.1 k <;> by_cases hdv : v ∈ discCut s.1 k
  · have h1 := (hc u hu).1 hdu
    have h2 := (hc v hv).1 hdv
    exact ⟨fun hlt => absurd hlt (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h1.le h2.le)),
      fun hiff => absurd hdv (hiff.mp hdu)⟩
  · have h1 := (hc u hu).1 hdu
    have h2 := (hc v hv).2 hdv
    exact ⟨fun _ => ⟨fun _ => hdv, fun _ => hdu⟩, fun _ => mul_neg_of_neg_of_pos h1 h2⟩
  · have h1 := (hc u hu).2 hdu
    have h2 := (hc v hv).1 hdv
    exact ⟨fun _ => ⟨fun h => absurd h hdu, fun h => absurd hdv h⟩,
      fun _ => mul_neg_of_pos_of_neg h1 h2⟩
  · have h1 := (hc u hu).2 hdu
    have h2 := (hc v hv).2 hdv
    exact ⟨fun hlt => absurd hlt (not_lt.mpr (mul_nonneg h1.le h2.le)),
      fun hiff => absurd (hiff.mpr hdv) hdu⟩

/-- An elementary disc meets each edge of its tetrahedron in at most one point. -/
theorem inter_simplex_pair_subsingleton {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) {u v : Fin T.numVertices} (hu : u ∈ s.1) (hv : v ∈ s.1)
    (huv : u ≠ v) : (δ ∩ T.simplex {u, v}).Subsingleton := by
  obtain ⟨φ, c, -, hinj, hface, hneg, hpos, rfl⟩ := h
  have hsubuv : ({u, v} : Finset (Fin T.numVertices)) ⊆ s.1 := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv
  have hcu : c u ≠ 0 := by
    by_cases hd : u ∈ discCut s.1 k
    · exact (hneg u hd).ne
    · exact (hpos u (Finset.mem_sdiff.mpr ⟨hu, hd⟩)).ne'
  rw [image_preimage_inter_simplex]
  exact ((image_flatSection_inter_pair_subsingleton hu hv huv hinj (hface _ hsubuv)
    hcu).preimage Subtype.val_injective).image _

/-- A curvilinear triangle has three corners and a curvilinear quadrilateral four: an elementary
disc of a triangle type meets exactly three of the six edges of its tetrahedron, and one of a
quadrilateral type exactly four. -/
theorem ncard_edges_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) :
    {e : Finset (Fin T.numVertices) | e ⊆ s.1 ∧ e.card = 2 ∧ (δ ∩ T.simplex e).Nonempty}.ncard =
      if (k : ℕ) < 4 then 3 else 4 := by
  classical
  have key : ∀ k : Fin 7, ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))).filter
      fun p : Finset (Fin 4) => ∃ a ∈ p, ∃ b ∈ p, a.val ∈ cutRanks k ∧ b.val ∉ cutRanks k).card =
        if (k : ℕ) < 4 then 3 else 4 := by decide
  set f := s.1.orderEmbOfFin s.2.2 with hf
  have hset : {e : Finset (Fin T.numVertices) |
      e ⊆ s.1 ∧ e.card = 2 ∧ (δ ∩ T.simplex e).Nonempty} =
      (fun p : Finset (Fin 4) => p.map f.toEmbedding) ''
        ↑((Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))).filter
          fun p : Finset (Fin 4) => ∃ a ∈ p, ∃ b ∈ p, a.val ∈ cutRanks k ∧ b.val ∉ cutRanks k) := by
    ext e
    simp only [mem_image, Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨hes, he2, hne⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      have hu : u ∈ s.1 := hes (by simp)
      have hv : v ∈ s.1 := hes (by simp)
      obtain ⟨a, rfl⟩ := exists_orderEmbOfFin_eq s.2.2 hu
      obtain ⟨b, rfl⟩ := exists_orderEmbOfFin_eq s.2.2 hv
      have hab : a ≠ b := fun hab => huv (by rw [hab])
      have hsep := (inter_simplex_pair_nonempty_iff h hu hv huv).mp hne
      rw [orderEmbOfFin_mem_discCut, orderEmbOfFin_mem_discCut] at hsep
      refine ⟨{a, b}, ⟨Finset.card_pair hab, ?_⟩, by simp [hf]⟩
      by_cases ha : a.val ∈ cutRanks k
      · exact ⟨a, by simp, b, by simp, ha, hsep.mp ha⟩
      · exact ⟨b, by simp, a, by simp, by_contra fun hb => ha (hsep.mpr hb), ha⟩
    · rintro ⟨p, ⟨hp2, a, hap, b, hbp, ha, hb⟩, rfl⟩
      have hab : a ≠ b := fun hab => hb (hab ▸ ha)
      have hp : p = {a, b} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hap
          · rw [Finset.mem_singleton.mp hx]; exact hbp
        · rw [hp2, Finset.card_pair hab]
      subst hp
      have hu : f a ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 a
      have hv : f b ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 b
      have huv : f a ≠ f b := fun hEq => hab (f.injective hEq)
      have hmap : Finset.map f.toEmbedding {a, b} = {f a, f b} := by
        simp [Finset.map_insert]
      rw [hmap]
      refine ⟨?_, Finset.card_pair huv, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [Finset.mem_singleton.mp hx]; exact hv
      · refine (inter_simplex_pair_nonempty_iff h hu hv huv).mpr ?_
        rw [hf, orderEmbOfFin_mem_discCut, orderEmbOfFin_mem_discCut]
        exact ⟨fun _ => hb, fun _ => ha⟩
  rw [hset, Set.ncard_image_of_injective _ (Finset.map_injective f.toEmbedding),
    Set.ncard_coe_finset, key k]

/-- The type of an elementary disc is determined by the disc. -/
theorem eq_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k k' : Fin 7}
    {δ : Set X} (h : T.IsElementaryDisc s k δ) (h' : T.IsElementaryDisc s k' δ) : k = k' := by
  refine eq_of_separates_iff s.2.2 fun u hu v hv => ?_
  by_cases huv : u = v
  · subst huv
    simp
  · have h1 := inter_simplex_pair_nonempty_iff h hu hv huv
    have h2 := inter_simplex_pair_nonempty_iff h' hu hv huv
    have h3 := h1.symm.trans h2
    tauto

/-- An elementary disc is not empty. -/
theorem nonempty_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) : δ.Nonempty := by
  obtain ⟨u, hu, hud⟩ := exists_mem_discCut s.2.2 k
  obtain ⟨v, hv, hvd⟩ := exists_notMem_discCut s.2.2 k
  have huv : u ≠ v := fun e => hvd (e ▸ hud)
  exact ((inter_simplex_pair_nonempty_iff h hu hv huv).mpr ⟨fun _ => hvd, fun _ => hud⟩).mono
    inter_subset_left

/-- An elementary disc does not pass through the vertices of its tetrahedron. -/
theorem inter_simplex_singleton_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) {v : Fin T.numVertices} (hv : v ∈ s.1) :
    δ ∩ T.simplex {v} = ∅ := by
  obtain ⟨φ, c, -, hinj, hface, hneg, hpos, rfl⟩ := h
  have hcv : c v ≠ 0 := by
    by_cases hd : v ∈ discCut s.1 k
    · exact (hneg v hd).ne
    · exact (hpos v (Finset.mem_sdiff.mpr ⟨hv, hd⟩)).ne'
  rw [image_preimage_inter_simplex, closedFace_singleton]
  have hno := single_notMem_image_flatSection hv hinj
    (hface _ (Finset.singleton_subset_iff.mpr hv)) hcv
  rw [eq_empty_iff_forall_notMem]
  rintro _ ⟨x, hx, rfl⟩
  have h1 : x.1 ∈ φ '' flatSection s.1 c := hx.1
  have h2 : x.1 = Pi.single v 1 := hx.2
  rw [h2] at h1
  exact hno h1

/-- An elementary disc is connected. -/
theorem isPreconnected_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) : IsPreconnected δ := by
  obtain ⟨φ, c, hcont, -, hface, -, -, rfl⟩ := h
  have hsub : φ '' flatSection s.1 c ⊆ T.complex.stdRealization := by
    rintro _ ⟨x, hx, rfl⟩
    refine closedFace_subset_realization _ s.2.1 ?_
    rw [← hface s.1 subset_rfl]
    exact ⟨x, hx.1, rfl⟩
  exact isPreconnected_image_preimage T hsub
    ((convex_flatSection s.1 c).isPreconnected.image _ (hcont.mono fun x hx => hx.1))

/-! ### Pieces -/

/-- A nonempty connected set has one piece, itself. -/
theorem pieces_of_isPreconnected {A : Set X} (hA : IsPreconnected A) (hne : A.Nonempty) :
    pieces A = {A} :=
  setOf_connectedComponentIn_eq_singleton hA hne

/-- The empty set has no pieces. -/
theorem pieces_empty : pieces (∅ : Set X) = ∅ := by
  ext δ
  simp [pieces]

/-- A set is the union of its pieces. -/
theorem sUnion_pieces (A : Set X) : ⋃₀ pieces A = A := by
  ext x
  constructor
  · rintro ⟨δ, ⟨y, hy, rfl⟩, hx⟩
    exact connectedComponentIn_subset A y hx
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- The pieces of a set are pairwise disjoint: two pieces that meet are equal. -/
theorem eq_of_mem_pieces_of_inter_nonempty {A δ δ' : Set X} (h : δ ∈ pieces A)
    (h' : δ' ∈ pieces A) (hne : (δ ∩ δ').Nonempty) : δ = δ' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  obtain ⟨z, hz, hz'⟩ := hne
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- The pieces of a finite union of closed connected sets, of which any two that meet are equal:
the nonempty members. -/
theorem pieces_sUnion {P : Set (Set X)} (hP : P.Finite) (hclosed : ∀ C ∈ P, IsClosed C)
    (hconn : ∀ C ∈ P, IsPreconnected C)
    (hdisj : ∀ C ∈ P, ∀ C' ∈ P, (C ∩ C').Nonempty → C = C') :
    pieces (⋃₀ P) = {C | C ∈ P ∧ C.Nonempty} := by
  ext δ
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    rw [connectedComponentIn_sUnion_eq hP hclosed hconn hdisj hC hxC]
    exact ⟨hC, x, hxC⟩
  · rintro ⟨hC, x, hxC⟩
    exact ⟨x, mem_sUnion.mpr ⟨δ, hC, hxC⟩,
      (connectedComponentIn_sUnion_eq hP hclosed hconn hdisj hC hxC).symm⟩

/-! ### Elementary discs separate the vertices; the quadrilateral conditions -/

/-- An elementary disc is closed. -/
theorem isClosed_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) : IsClosed δ := by
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  exact (isCompact_of_isElementaryDisc h).isClosed

/-- The simplices of a triangulation grow with their vertex sets. -/
theorem simplex_mono (T : TriangulationB X) {t t' : Finset (Fin T.numVertices)} (h : t ⊆ t') :
    T.simplex t ⊆ T.simplex t' :=
  image_mono (preimage_mono (closedFace_mono h))

/-- A simplex of a triangulation is closed. -/
theorem isClosed_simplex (T : TriangulationB X) {s t : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex) (ht : t ⊆ s) : IsClosed (T.simplex t) := by
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  exact (isCompact_image_preimage T
    ((closedFace_mono ht).trans (closedFace_subset_realization _ hs))
    (isCompact_closedFace t)).isClosed

/-- The part of an elementary disc in a face of its tetrahedron is connected: it is empty or a
normal arc, a corner point, or the whole disc. -/
theorem isPreconnected_inter_simplex_of_isElementaryDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) {F : Finset (Fin T.numVertices)} (hF : F ⊆ s.1) :
    IsPreconnected (δ ∩ T.simplex F) := by
  obtain ⟨φ, c, hcont, hinj, hface, -, -, rfl⟩ := h
  rw [image_preimage_inter_simplex]
  have h1 : φ '' {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0} ∩ closedFace F =
      φ '' flatSection F c := image_flatSection_inter_closedFace hF hinj (hface F hF) c
  rw [h1]
  refine isPreconnected_image_preimage T ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine closedFace_subset_realization _ s.2.1 ?_
    rw [← hface s.1 subset_rfl]
    exact ⟨x, closedFace_mono hF hx.1, rfl⟩
  · exact (convex_flatSection F c).isPreconnected.image _
      (hcont.mono fun x hx => closedFace_mono hF hx.1)

/-- An elementary disc separates the vertices on its marked side from the other vertices of the
tetrahedron: a connected subset of the tetrahedron that meets the face spanned by the marked
vertices and the face spanned by the other vertices meets the disc. -/
theorem inter_nonempty_of_isPreconnected {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ γ : Set X}
    (h : T.IsElementaryDisc s k δ) (hγ : IsPreconnected γ) (hγs : γ ⊆ T.simplex s.1)
    (h₁ : (γ ∩ T.simplex (discCut s.1 k)).Nonempty)
    (h₂ : (γ ∩ T.simplex (s.1 \ discCut s.1 k)).Nonempty) : (γ ∩ δ).Nonempty := by
  obtain ⟨φ, c, hcont, hinj, hface, hneg, hpos, rfl⟩ := h
  have hGpre : IsPreconnected (Subtype.val '' (T.toHomeomorph ⁻¹' γ)) := by
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← T.toHomeomorph.image_symm]
    exact hγ.image _ T.toHomeomorph.symm.continuous.continuousOn
  have hGs : Subtype.val '' (T.toHomeomorph ⁻¹' γ) ⊆ closedFace s.1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hγs hp
    rw [T.toHomeomorph.injective hqp] at hq
    exact hq
  have key : ∀ t : Finset (Fin T.numVertices), (γ ∩ T.simplex t).Nonempty →
      (Subtype.val '' (T.toHomeomorph ⁻¹' γ) ∩ closedFace t).Nonempty := by
    rintro t ⟨x, hxγ, q, hq, rfl⟩
    exact ⟨q.1, ⟨q, hxγ, rfl⟩, hq⟩
  obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := inter_image_flatSection_nonempty hcont hinj hface
    (discCut_subset s.1 k) Finset.sdiff_subset hneg hpos hGpre hGs (key _ h₁) (key _ h₂)
  exact ⟨T.toHomeomorph p, hp, p, hx, rfl⟩

/-- Two quadrilaterals of different types in a tetrahedron intersect. -/
theorem inter_nonempty_of_isElementaryDisc_of_ne {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k k' : Fin 7}
    {δ δ' : Set X} (h : T.IsElementaryDisc s k δ) (h' : T.IsElementaryDisc s k' δ')
    (hk : 4 ≤ (k : ℕ)) (hk' : 4 ≤ (k' : ℕ)) (hne : k ≠ k') : (δ ∩ δ').Nonempty := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hak, hbk, hck, hdk, hab', hcd'⟩ :=
    exists_crossing_of_ne s.2.2 hk hk' hne
  have h1 : (δ' ∩ T.simplex {a, b}).Nonempty :=
    (inter_simplex_pair_nonempty_iff h' ha hb hab).mpr hab'
  have h2 : (δ' ∩ T.simplex {c, d}).Nonempty :=
    (inter_simplex_pair_nonempty_iff h' hc hd hcd).mpr hcd'
  have hab_sub : ({a, b} : Finset (Fin T.numVertices)) ⊆ discCut s.1 k := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hak
    · exact hbk
  have hcd_sub : ({c, d} : Finset (Fin T.numVertices)) ⊆ s.1 \ discCut s.1 k := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hc, hck⟩
    · exact Finset.mem_sdiff.mpr ⟨hd, hdk⟩
  have := inter_nonempty_of_isPreconnected h (isPreconnected_of_isElementaryDisc h')
    (subset_simplex_of_isElementaryDisc h')
    (h1.mono (inter_subset_inter_right _ (simplex_mono T hab_sub)))
    (h2.mono (inter_subset_inter_right _ (simplex_mono T hcd_sub)))
  rwa [inter_comm]

/-- The quadrilateral conditions: the pieces of a set in a tetrahedron, in particular those of a
normal surface, include elementary discs of at most one quadrilateral type. -/
theorem normalCoord_eq_zero_or_of_ne (T : TriangulationB X) (S : Set X)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) {k k' : Fin 7}
    (hk : 4 ≤ (k : ℕ)) (hk' : 4 ≤ (k' : ℕ)) (hne : k ≠ k') :
    T.normalCoord S (s, k) = 0 ∨ T.normalCoord S (s, k') = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hδk⟩ := Set.nonempty_of_ncard_ne_zero hcon.1
  obtain ⟨δ', hδ', hδk'⟩ := Set.nonempty_of_ncard_ne_zero hcon.2
  have heq := eq_of_mem_pieces_of_inter_nonempty hδ hδ'
    (inter_nonempty_of_isElementaryDisc_of_ne hδk hδk' hk hk' hne)
  subst heq
  exact hne (eq_of_isElementaryDisc hδk hδk')

/-! ### Normal coordinates count the pieces -/

/-- In a normal surface every coordinate counts a finite set of pieces, so the value chosen for
infinite counts is not reached. -/
theorem finite_setOf_isElementaryDisc {T : TriangulationB X} {S : Set X}
    (hS : T.IsNormalSurface S)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    {δ | δ ∈ pieces (S ∩ T.simplex i.1.1) ∧ T.IsElementaryDisc i.1 i.2 δ}.Finite :=
  (hS.2.2 i.1).1.subset fun _ hδ => hδ.1

/-- The normal coordinates of a normal surface in a tetrahedron add up to the number of its pieces
in that tetrahedron: every piece is counted once. -/
theorem sum_normalCoord {T : TriangulationB X} {S : Set X} (hS : T.IsNormalSurface S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    ∑ k : Fin 7, T.normalCoord S (s, k) = (pieces (S ∩ T.simplex s.1)).ncard := by
  classical
  obtain ⟨hfin, htype⟩ := hS.2.2 s
  have hA : ∀ k : Fin 7, T.normalCoord S (s, k) =
      (hfin.toFinset.filter fun δ => T.IsElementaryDisc s k δ).card := by
    intro k
    rw [← Set.ncard_coe_finset]
    unfold normalCoord
    congr 1
    ext δ
    simp
  simp only [hA, Finset.card_filter]
  rw [Finset.sum_comm, Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  obtain ⟨k₀, hk₀⟩ := htype δ (hfin.mem_toFinset.mp hδ)
  rw [Finset.sum_eq_single k₀]
  · exact if_pos hk₀
  · intro k _ hne
    exact if_neg fun h => hne (eq_of_isElementaryDisc h hk₀)
  · intro h
    exact absurd (Finset.mem_univ k₀) h

/-! ### The matching conditions -/

/-- The pieces of a normal surface in a face of a tetrahedron are the nonempty traces on the face
of the elementary discs of the surface in the tetrahedron. -/
theorem pieces_inter_simplex {T : TriangulationB X} {S : Set X} (hS : T.IsNormalSurface S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
    {F : Finset (Fin T.numVertices)} (hF : F ⊆ s.1) :
    pieces (S ∩ T.simplex F) =
      {γ | γ ∈ (fun δ => δ ∩ T.simplex F) '' pieces (S ∩ T.simplex s.1) ∧ γ.Nonempty} := by
  obtain ⟨hfin, htype⟩ := hS.2.2 s
  have hU : S ∩ T.simplex F = ⋃₀ ((fun δ => δ ∩ T.simplex F) '' pieces (S ∩ T.simplex s.1)) := by
    ext x
    constructor
    · rintro ⟨hxS, hxF⟩
      have hx : x ∈ S ∩ T.simplex s.1 := ⟨hxS, simplex_mono T hF hxF⟩
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, mem_connectedComponentIn hx, hxF⟩
    · rintro ⟨_, ⟨δ, ⟨y, hy, rfl⟩, rfl⟩, hx, hxF⟩
      exact ⟨(connectedComponentIn_subset _ _ hx).1, hxF⟩
  rw [hU]
  refine pieces_sUnion (hfin.image _) ?_ ?_ ?_
  · rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨k, hk⟩ := htype δ hδ
    exact (isClosed_of_isElementaryDisc hk).inter (isClosed_simplex T s.2.1 hF)
  · rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨k, hk⟩ := htype δ hδ
    exact isPreconnected_inter_simplex_of_isElementaryDisc hk hF
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨δ', hδ', rfl⟩ ⟨x, hx, hx'⟩
    rw [eq_of_mem_pieces_of_inter_nonempty hδ hδ' ⟨x, hx.1, hx'.1⟩]

/-- The normal arcs of a normal surface in a triangle are counted by its normal coordinates in
any tetrahedron that has this triangle as a face: the number of arcs that cut off the corner `u`
of the triangle `F`, computed from the coordinates in the tetrahedron `s`, is the number of the
pieces of the surface in `F` that join the two sides of `F` at `u`. -/
theorem arcCount_normalCoord {T : TriangulationB X} {S : Set X} (hS : T.IsNormalSurface S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
    {F : Finset (Fin T.numVertices)} (hF3 : F.card = 3) (hF : F ⊆ s.1) {u : Fin T.numVertices}
    (hu : u ∈ F) :
    arcCount T.complex (T.normalCoord S) s F u =
      {γ | γ ∈ pieces (S ∩ T.simplex F) ∧
        ∀ v ∈ F, v ≠ u → (γ ∩ T.simplex {u, v}).Nonempty}.ncard := by
  classical
  obtain ⟨hfin, htype⟩ := hS.2.2 s
  obtain ⟨w, hwF, hwu⟩ : ∃ w ∈ F, w ≠ u := by
    by_contra hcon
    push Not at hcon
    have h1 : F ⊆ {u} := fun v hv => Finset.mem_singleton.mpr (hcon v hv)
    have h2 := Finset.card_le_card h1
    rw [hF3, Finset.card_singleton] at h2
    omega
  have hpair : ∀ v ∈ F, ({u, v} : Finset (Fin T.numVertices)) ⊆ F := by
    intro v hv i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv
  have h1 : {γ | γ ∈ pieces (S ∩ T.simplex F) ∧
      ∀ v ∈ F, v ≠ u → (γ ∩ T.simplex {u, v}).Nonempty} =
      (fun δ => δ ∩ T.simplex F) '' {δ | δ ∈ pieces (S ∩ T.simplex s.1) ∧
        ∀ v ∈ F, v ≠ u → (δ ∩ T.simplex {u, v}).Nonempty} := by
    rw [pieces_inter_simplex hS s hF]
    ext γ
    constructor
    · rintro ⟨⟨⟨δ, hδ, rfl⟩, -⟩, harc⟩
      exact ⟨δ, ⟨hδ, fun v hv hvu =>
        (harc v hv hvu).mono (inter_subset_inter_left _ inter_subset_left)⟩, rfl⟩
    · rintro ⟨δ, ⟨hδ, harc⟩, rfl⟩
      have key : ∀ v ∈ F, v ≠ u → (δ ∩ T.simplex F ∩ T.simplex {u, v}).Nonempty := by
        intro v hv hvu
        obtain ⟨x, hxδ, hx⟩ := harc v hv hvu
        exact ⟨x, ⟨hxδ, simplex_mono T (hpair v hv) hx⟩, hx⟩
      exact ⟨⟨⟨δ, hδ, rfl⟩, (key w hwF hwu).mono inter_subset_left⟩, key⟩
  have h2 : InjOn (fun δ => δ ∩ T.simplex F) {δ | δ ∈ pieces (S ∩ T.simplex s.1) ∧
      ∀ v ∈ F, v ≠ u → (δ ∩ T.simplex {u, v}).Nonempty} := by
    rintro δ ⟨hδ, harc⟩ δ' ⟨hδ', -⟩ heq
    obtain ⟨x, hxδ, hx⟩ := harc w hwF hwu
    have hx' : x ∈ δ ∩ T.simplex F := ⟨hxδ, simplex_mono T (hpair w hwF) hx⟩
    have hx'' : x ∈ δ' ∩ T.simplex F := by
      have heq' : δ ∩ T.simplex F = δ' ∩ T.simplex F := heq
      rw [← heq']
      exact hx'
    exact eq_of_mem_pieces_of_inter_nonempty hδ hδ' ⟨x, hxδ, hx''.1⟩
  rw [h1, h2.ncard_image]
  have hA : ∀ k : Fin 7, T.normalCoord S (s, k) =
      (hfin.toFinset.filter fun δ => T.IsElementaryDisc s k δ).card := by
    intro k
    rw [← Set.ncard_coe_finset]
    unfold normalCoord
    congr 1
    ext δ
    simp
  have hB : {δ | δ ∈ pieces (S ∩ T.simplex s.1) ∧
      ∀ v ∈ F, v ≠ u → (δ ∩ T.simplex {u, v}).Nonempty}.ncard =
      (hfin.toFinset.filter fun δ => ∀ v ∈ F, v ≠ u → (δ ∩ T.simplex {u, v}).Nonempty).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext δ
    simp
  rw [hB]
  unfold arcCount
  simp only [hA, Finset.card_filter]
  have hC : ∀ k : Fin 7, (if discCut s.1 k ∩ F = {u} ∨ F \ discCut s.1 k = {u} then
      ∑ δ ∈ hfin.toFinset, (if T.IsElementaryDisc s k δ then 1 else 0) else 0) =
      ∑ δ ∈ hfin.toFinset, if (discCut s.1 k ∩ F = {u} ∨ F \ discCut s.1 k = {u}) ∧
        T.IsElementaryDisc s k δ then 1 else 0 := by
    intro k
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun k _ => hC k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hδ' : δ ∈ pieces (S ∩ T.simplex s.1) := hfin.mem_toFinset.mp hδ
  obtain ⟨k₀, hk₀⟩ := htype δ hδ'
  rw [Finset.sum_eq_single k₀]
  · have hiff : ((discCut s.1 k₀ ∩ F = {u} ∨ F \ discCut s.1 k₀ = {u}) ∧
        T.IsElementaryDisc s k₀ δ) ↔
        ∀ v ∈ F, v ≠ u → (δ ∩ T.simplex {u, v}).Nonempty := by
      rw [arc_iff_separates s.1 k₀ F hu]
      constructor
      · rintro ⟨h, -⟩ v hv hvu
        exact (inter_simplex_pair_nonempty_iff hk₀ (hF hu) (hF hv) (Ne.symm hvu)).mpr
          (h v hv hvu)
      · intro h
        exact ⟨fun v hv hvu =>
          (inter_simplex_pair_nonempty_iff hk₀ (hF hu) (hF hv) (Ne.symm hvu)).mp (h v hv hvu),
          hk₀⟩
    simp only [hiff]
  · intro k _ hne
    exact if_neg fun h => hne (eq_of_isElementaryDisc h.2 hk₀)
  · intro h
    exact absurd (Finset.mem_univ k₀) h

/-- The matching conditions hold for normal surfaces: the vector of the normal coordinates of a
normal surface lies in the Haken cone of the triangulation. -/
theorem normalCoord_mem_hakenCone {T : TriangulationB X} {S : Set X} (hS : T.IsNormalSurface S) :
    (fun i => (T.normalCoord S i : ℝ)) ∈ hakenCone T.complex := by
  refine ⟨fun i => Nat.cast_nonneg _, fun s s' F hF hs hs' u hu => ?_⟩
  have hcast : ∀ t : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
      arcCount T.complex (fun i => (T.normalCoord S i : ℝ)) t F u =
        ((arcCount T.complex (T.normalCoord S) t F u : ℕ) : ℝ) := by
    intro t
    unfold arcCount
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hcast, hcast, arcCount_normalCoord hS s hF hs hu, arcCount_normalCoord hS s' hF hs' hu]

/-- A surface whose normal coordinates form a minimal vertex solution of the Haken cone has
small coordinates (Hass, Lagarias and Pippenger, Lemma 6.1): in a triangulation with `t`
tetrahedra they are at most `2 ^ (7 * t - 1)`, so they have at most `7 * t` binary digits. -/
theorem normalCoord_le_two_pow {T : TriangulationB X} {S : Set X}
    (h : IsMinimalVertexSolution (hakenCone T.complex) fun i => (T.normalCoord S i : ℤ))
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    T.normalCoord S i ≤ 2 ^ (7 * Nat.card
        {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} - 1) ∧
      Nat.size (T.normalCoord S i) ≤ 7 * Nat.card
        {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := by
  have h1 : T.normalCoord S i ≤ 2 ^ (7 * Nat.card
      {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} - 1) := by
    have := h.le_two_pow T.complex i
    exact_mod_cast this
  refine ⟨h1, Nat.size_le.mpr (lt_of_le_of_lt h1 (Nat.pow_lt_pow_right one_lt_two ?_))⟩
  have : Nonempty {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := ⟨i.1⟩
  have := Nat.card_pos (α := {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
  omega

/-! ### The empty surface -/

/-- The empty set is a normal surface. -/
theorem isNormalSurface_empty (T : TriangulationB X) : T.IsNormalSurface ∅ := by
  refine ⟨Manifold3.isProperSurface_empty, empty_subset _, fun s => ?_⟩
  rw [empty_inter, pieces_empty]
  exact ⟨finite_empty, fun δ hδ => absurd hδ (notMem_empty δ)⟩

/-- The normal coordinates of the empty surface vanish. -/
theorem normalCoord_empty (T : TriangulationB X) : T.normalCoord ∅ = 0 := by
  funext i
  unfold normalCoord
  rw [empty_inter, pieces_empty]
  simp

/-! ### Flat discs in a single tetrahedron -/

/-- In a single tetrahedron, the level set `x v = t` of a barycentric coordinate, for
`0 < t < 1`, is an elementary disc of the triangle type of the vertex `v`. -/
theorem isElementaryDisc_level (v : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc tetTop
      (Fin.castLE (by norm_num) v) {x | x.1 v = t} := by
  have hcut : ∀ v : Fin 4, discCut (Finset.univ : Finset (Fin 4)) (Fin.castLE (by norm_num) v) =
      {v} := by decide
  refine ⟨id, fun i => if i = v then -(1 - t) else t, continuousOn_id, injOn_id _,
    fun _ _ => image_id _, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have hw' : w ∈ discCut (Finset.univ : Finset (Fin 4)) (Fin.castLE (by norm_num) v) := hw
    rw [hcut v, Finset.mem_singleton] at hw'
    simp only [hw', if_true]
    linarith
  · have hw' : w ∈ (Finset.univ : Finset (Fin 4)) \
        discCut (Finset.univ : Finset (Fin 4)) (Fin.castLE (by norm_num) v) := hw
    rw [hcut v, Finset.mem_sdiff, Finset.mem_singleton] at hw'
    simp only [hw'.2, if_false]
    exact ht0
  · ext x
    simp only [Homeomorph.refl_apply, id_eq, image_id', mem_preimage, mem_ofPred_eq]
    have hx := coe_mem_stdSimplex x
    have hsum := sum_ite_mul_eq v t hx.2
    constructor
    · intro h
      exact ⟨⟨hx, fun i hi => absurd (Finset.mem_univ i) hi⟩, by rw [hsum, h]; ring⟩
    · rintro ⟨-, h⟩
      rw [hsum] at h
      linarith

/-- In a single tetrahedron, the set where the barycentric coordinates at the two vertices on the
marked side of a quadrilateral type add up to `1 / 2` is an elementary disc of that type. -/
theorem isElementaryDisc_level_pair (k : Fin 7) {a b : Fin 4} (hab : a ≠ b)
    (hk : discCut (Finset.univ : Finset (Fin 4)) k = {a, b}) :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc tetTop k
      {x | x.1 a + x.1 b = 1 / 2} := by
  refine ⟨id, fun i => if i = a ∨ i = b then -1 else 1, continuousOn_id, injOn_id _,
    fun _ _ => image_id _, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have hw' : w ∈ discCut (Finset.univ : Finset (Fin 4)) k := hw
    rw [hk, Finset.mem_insert, Finset.mem_singleton] at hw'
    simp only [hw', if_true]
    norm_num
  · have hw' : w ∈ (Finset.univ : Finset (Fin 4)) \ discCut (Finset.univ : Finset (Fin 4)) k := hw
    rw [hk, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw'
    simp only [hw'.2, if_false]
    norm_num
  · ext x
    simp only [Homeomorph.refl_apply, id_eq, image_id', mem_preimage, mem_ofPred_eq]
    have hx := coe_mem_stdSimplex x
    have hsum := sum_ite_or_mul_eq hab hx.2
    constructor
    · intro h
      exact ⟨⟨hx, fun i hi => absurd (Finset.mem_univ i) hi⟩, by rw [hsum, h]; ring⟩
    · rintro ⟨-, h⟩
      rw [hsum] at h
      linarith

/-- In a single tetrahedron, a properly embedded elementary disc is a normal surface. -/
theorem isNormalSurface_of_isElementaryDisc_top {k : Fin 7}
    {δ : Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization}
    (h : (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc
      tetTop k δ)
    (hp : Manifold3.IsProperSurface δ) :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface δ := by
  have hsub := subset_simplex_of_isElementaryDisc h
  refine ⟨hp, ?_, fun s => ?_⟩
  · exact hsub.trans (subset_iUnion (fun s : {s : Finset (Fin 4) //
      s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4} =>
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex s.1) tetTop)
  · rw [eq_tetTop s, inter_eq_left.mpr hsub, pieces_of_isPreconnected
      (isPreconnected_of_isElementaryDisc h) (nonempty_of_isElementaryDisc h)]
    exact ⟨finite_singleton δ, fun δ' hδ' => ⟨k, by rw [mem_singleton_iff.mp hδ']; exact h⟩⟩

/-- In a single tetrahedron, the normal coordinates of an elementary disc of type `k` are `1` at
`k` and `0` at the other six types. -/
theorem normalCoord_of_isElementaryDisc_top {k : Fin 7}
    {δ : Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization}
    (h : (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc
      tetTop k δ) :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord δ =
      Pi.single (tetTop, k) 1 := by
  have hsub := subset_simplex_of_isElementaryDisc h
  funext i
  obtain ⟨s, k'⟩ := i
  obtain rfl := eq_tetTop s
  unfold normalCoord
  simp only
  rw [inter_eq_left.mpr hsub, pieces_of_isPreconnected
    (isPreconnected_of_isElementaryDisc h) (nonempty_of_isElementaryDisc h)]
  by_cases hk : k' = k
  · subst hk
    have h1 : {δ' | δ' ∈ ({δ} : Set (Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) ∧
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc
          tetTop k' δ'} = {δ} := by
      ext δ'
      simp only [mem_ofPred_eq, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact h
    rw [h1, ncard_singleton]
    simp
  · have h1 : {δ' | δ' ∈ ({δ} : Set (Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) ∧
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc
          tetTop k' δ'} = ∅ := by
      ext δ'
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl h'
      exact hk (eq_of_isElementaryDisc h' h)
    rw [h1, ncard_empty]
    have hne : (tetTop, k') ≠ (tetTop, k) := fun e => hk (Prod.mk.inj e).2
    simp [Pi.single_eq_of_ne hne]

/-- The four triangles: in a single tetrahedron, the level set `x v = t` is a normal surface. -/
theorem isNormalSurface_level (v : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 v = t} :=
  isNormalSurface_of_isElementaryDisc_top (isElementaryDisc_level v ht0 ht1)
    (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top
      (isProperDiscRel_level v ht0 ht1))

/-- The normal coordinates of the triangle `x v = t`: one disc of the triangle type of `v`. -/
theorem normalCoord_level (v : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord
      {x | x.1 v = t} = Pi.single (tetTop, Fin.castLE (by norm_num) v) 1 :=
  normalCoord_of_isElementaryDisc_top (isElementaryDisc_level v ht0 ht1)

/-- The triangle `x 0 = 1 / 2` that cuts off the vertex `0` is an elementary disc of type `0`. -/
theorem isElementaryDisc_level_zero :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc tetTop 0
      {x | x.1 0 = 1 / 2} :=
  isElementaryDisc_level 0 (by norm_num) (by norm_num)

/-- The triangle `x 1 = 1 / 2` cuts off the vertex `1`: it is not an elementary disc of the type
of the vertex `0`. -/
theorem not_isElementaryDisc_level_one_zero :
    ¬ (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc tetTop 0
      {x | x.1 1 = 1 / 2} := by
  intro h
  have h1 := eq_of_isElementaryDisc h (isElementaryDisc_level 1 (by norm_num) (by norm_num))
  exact absurd h1 (by decide)

/-- The triangle `x 0 = 1 / 2` is a normal surface. -/
theorem isNormalSurface_level_zero :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 = 1 / 2} :=
  isNormalSurface_level 0 (by norm_num) (by norm_num)

/-- The normal coordinates of the triangle `x 0 = 1 / 2` are `(1, 0, 0, 0, 0, 0, 0)`. -/
theorem normalCoord_level_zero :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord
      {x | x.1 0 = 1 / 2} = Pi.single (tetTop, 0) 1 :=
  normalCoord_level 0 (by norm_num) (by norm_num)

/-- The three quadrilaterals: in a single tetrahedron, the set where the coordinates at `0` and at
one other vertex add up to `1 / 2` is a normal surface. -/
theorem isNormalSurface_level_pair :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 + x.1 1 = 1 / 2} ∧
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 + x.1 2 = 1 / 2} ∧
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 + x.1 3 = 1 / 2} := by
  have h1 := isProperDiscRel_level_pair 1
  have h2 := isProperDiscRel_level_pair (Equiv.swap 1 2)
  have h3 := isProperDiscRel_level_pair (Equiv.swap 1 3)
  have e2 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
  have e3 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  rw [e2.1, e2.2] at h2
  rw [e3.1, e3.2] at h3
  exact ⟨isNormalSurface_of_isElementaryDisc_top
      (isElementaryDisc_level_pair 4 (by decide) (by decide))
      (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top h1),
    isNormalSurface_of_isElementaryDisc_top
      (isElementaryDisc_level_pair 5 (by decide) (by decide))
      (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top h2),
    isNormalSurface_of_isElementaryDisc_top
      (isElementaryDisc_level_pair 6 (by decide) (by decide))
      (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top h3)⟩

/-- The normal coordinates of the three quadrilaterals: one disc of type `4`, `5`, `6`. -/
theorem normalCoord_level_pair :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord
      {x | x.1 0 + x.1 1 = 1 / 2} = Pi.single (tetTop, 4) 1 ∧
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord
      {x | x.1 0 + x.1 2 = 1 / 2} = Pi.single (tetTop, 5) 1 ∧
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord
      {x | x.1 0 + x.1 3 = 1 / 2} = Pi.single (tetTop, 6) 1 :=
  ⟨normalCoord_of_isElementaryDisc_top (isElementaryDisc_level_pair 4 (by decide) (by decide)),
    normalCoord_of_isElementaryDisc_top (isElementaryDisc_level_pair 5 (by decide) (by decide)),
    normalCoord_of_isElementaryDisc_top (isElementaryDisc_level_pair 6 (by decide) (by decide))⟩

/-! ### A curved disc -/

/-- A curved elementary disc: in a single tetrahedron, the set
`√(x 0) = √(x 1) + √(x 2) + √(x 3)` is an elementary disc of type `0`, and it is not flat: it
lies in no plane of the tetrahedron, that is, no linear form `∑ c i * x i` with `c ≠ 0` vanishes
on it.  It is the image of the flat triangle `x 0 = 1 / 2` under the map that squares the
barycentric coordinates and rescales them to the sum `1`, which maps every closed face onto
itself. -/
theorem isElementaryDisc_sqrt :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc tetTop 0
      {x | √(x.1 0) = √(x.1 1) + √(x.1 2) + √(x.1 3)} ∧
    ∀ c : Fin 4 → ℝ, c ≠ 0 →
      ¬ {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization |
        √(x.1 0) = √(x.1 1) + √(x.1 2) + √(x.1 3)} ⊆ {x | ∑ i, c i * x.1 i = 0} := by
  have hcut : discCut (Finset.univ : Finset (Fin 4)) 0 = {0} := by decide
  refine ⟨⟨sqNormalize, fun i => if i = 0 then -1 else 1,
    continuousOn_sqNormalize.mono fun x hx => hx.1, injOn_sqNormalize.mono fun x hx => hx.1,
    fun t _ => image_sqNormalize_closedFace t, fun w hw => ?_, fun w hw => ?_, ?_⟩,
    fun c hc h => ?_⟩
  · have hw' : w ∈ discCut (Finset.univ : Finset (Fin 4)) 0 := hw
    rw [hcut, Finset.mem_singleton] at hw'
    simp [hw']
  · have hw' : w ∈ (Finset.univ : Finset (Fin 4)) \ discCut (Finset.univ : Finset (Fin 4)) 0 := hw
    rw [hcut, Finset.mem_sdiff, Finset.mem_singleton] at hw'
    simp [hw'.2]
  · have himage := image_sqNormalize_flatSection
    unfold flatSection at himage
    ext x
    simp only [Homeomorph.refl_apply, id_eq, image_id', mem_preimage, mem_ofPred_eq]
    have hiff : x.1 ∈ sqNormalize '' {x : Fin 4 → ℝ | x ∈ closedFace Finset.univ ∧
        ∑ i, (if i = 0 then (-1 : ℝ) else 1) * x i = 0} ↔
        √(x.1 0) = √(x.1 1) + √(x.1 2) + √(x.1 3) := by
      rw [himage]
      exact ⟨fun h => h.2, fun h => ⟨coe_mem_stdSimplex x, h⟩⟩
    exact hiff.symm
  · refine hc (eq_zero_of_forall_sqrt fun x hx hsq => ?_)
    have hx' : x ∈ (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization := by
      rw [realization_top]
      exact hx
    exact h (show (⟨x, hx'⟩ : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) ∈ _ from hsq)

/-! ### The discs of the source -/

/-- The elementary discs of a tetrahedron are its normal discs in the sense of
`NormalSurface.IsNormalDisc`, carried over by the affine map of the standard tetrahedron onto it. -/
theorem exists_isElementaryDisc_iff_isNormalDisc {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {δ : Set X} :
    (∃ k, T.IsElementaryDisc s k δ) ↔
      ∃ D, IsNormalDisc D ∧ FurtherNotions.ElementaryDiscs.tetrahedronMap T s '' D = δ := by
  have h : ∀ k : Fin 7, (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) =
      separatedCorners k := by decide
  have h' : ∀ k : Fin 7, (separatedCorners k).Nonempty ∧ separatedCorners k ≠ Finset.univ := by
    decide
  simp_rw [FurtherNotions.ElementaryDiscs.isElementaryDisc_iff, h]
  constructor
  · rintro ⟨k, D, hD, rfl⟩
    exact ⟨D, hD.isNormalDisc (h' k).1 (h' k).2, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨k, hk⟩ := hD.exists_isPieceOfType
    exact ⟨k, D, isPieceOfType_disc k ▸ hk, rfl⟩

/-- The elementary discs are the curvilinear triangles and quadrilaterals of the source.  In the
standard tetrahedron they are the properly embedded discs, those that cut it into two balls, whose
boundary consists of three or four arcs in different faces, each with its ends inside two
different edges.  A piecewise linear properly embedded disc always cuts the tetrahedron into two
balls, so the piecewise linear elementary discs are exactly the elementary discs of the source. -/
theorem exists_isElementaryDisc_iff {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {δ : Set X} :
    (∃ k, T.IsElementaryDisc s k δ) ↔ ∃ D, (Checks.NormalDisc.IsProperDisc D ∧
      (Checks.NormalDisc.HasNormalArcs 3 D ∨ Checks.NormalDisc.HasNormalArcs 4 D)) ∧
      FurtherNotions.ElementaryDiscs.tetrahedronMap T s '' D = δ := by
  simp_rw [← Checks.NormalDisc.isNormalDisc_iff]
  exact exists_isElementaryDisc_iff_isNormalDisc

/-- The source compares elementary discs by isotopies that preserve every simplex.  Such an
isotopy carries a given flat disc of type `k` to every elementary disc of type `k`, curved or not,
and to no other set. -/
theorem isElementaryDisc_iff_exists_isotopy {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    {c : Fin T.numVertices → ℝ} (hc : ∀ v ∈ discCut s.1 k, c v < 0)
    (hc' : ∀ v ∈ s.1 \ discCut s.1 k, 0 < c v) :
    T.IsElementaryDisc s k δ ↔ ∃ H : unitInterval × X → X,
      Checks.DiscTypes.IsSimplexIsotopy T H ∧ (fun x => H (1, x)) ''
        (T.toHomeomorph '' (Subtype.val ⁻¹' {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0})) = δ :=
  Checks.DiscTypes.isElementaryDisc_iff_exists_isotopy
    ⟨id, c, continuousOn_id, injOn_id _, fun _ _ => image_id _, hc, hc', by rw [image_id]⟩

/-- The set `S` is piecewise flat in the triangulation `T`: each of its pieces in a tetrahedron is
a flat triangle or quadrilateral, the zero set of a linear form that is negative at the vertices on
the marked side of a disc type and positive at the other vertices. -/
def IsPiecewiseFlat (T : TriangulationB X) (S : Set X) : Prop :=
  ∀ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
    ∀ δ ∈ pieces (S ∩ T.simplex s.1), ∃ (k : Fin 7) (c : Fin T.numVertices → ℝ),
      (∀ v ∈ discCut s.1 k, c v < 0) ∧ (∀ v ∈ s.1 \ discCut s.1 k, 0 < c v) ∧
      δ = T.toHomeomorph '' (Subtype.val ⁻¹' {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0})

/-- The normal surfaces are those of the source up to the isotopies that preserve every simplex:
the sets onto which such an isotopy carries a piecewise flat normal surface. -/
theorem isNormalSurface_iff_exists_isotopy {T : TriangulationB X} {S : Set X} :
    T.IsNormalSurface S ↔ ∃ (S₀ : Set X) (H : unitInterval × X → X), T.IsNormalSurface S₀ ∧
      IsPiecewiseFlat T S₀ ∧ Checks.DiscTypes.IsSimplexIsotopy T H ∧
      (fun x => H (1, x)) '' S₀ = S := by
  refine ⟨fun hS => ?_, fun ⟨_, _, hS₀, _, hH, h⟩ => h ▸ (hS₀.image_isotopy hH).1⟩
  obtain ⟨K, hK, hflat⟩ := hS.exists_isotopy_flat
  have hS₀ := hS.image_isotopy hK
  obtain ⟨H, hH, hHS⟩ := (hS₀.1.normalCoord_eq_iff hS).1 hS₀.2
  exact ⟨_, H, hS₀.1, hflat, hH, hHS⟩

/-- The normal coordinates determine a normal surface up to isotopies that preserve every simplex,
and such isotopies do not change them. -/
theorem normalCoord_eq_iff_exists_isotopy {T : TriangulationB X} {S S' : Set X}
    (hS : T.IsNormalSurface S) (hS' : T.IsNormalSurface S') :
    T.normalCoord S = T.normalCoord S' ↔ ∃ H : unitInterval × X → X,
      Checks.DiscTypes.IsSimplexIsotopy T H ∧ (fun x => H (1, x)) '' S = S' :=
  hS.normalCoord_eq_iff hS'

/-! ### Parallel discs -/

/-- The pieces of the union of the two parallel triangles `x 0 = 1 / 3` and `x 0 = 2 / 3` in a
single tetrahedron: the two triangles. -/
theorem pieces_parallel :
    pieces ({x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization |
      x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} ∩
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex tetTop.1) =
      {{x | x.1 0 = 1 / 3}, {x | x.1 0 = 2 / 3}} := by
  have hA := isElementaryDisc_level 0 (t := 1 / 3) (by norm_num) (by norm_num)
  have hB := isElementaryDisc_level 0 (t := 2 / 3) (by norm_num) (by norm_num)
  have hS : {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization |
      x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} =
      ⋃₀ {{x | x.1 0 = 1 / 3}, {x | x.1 0 = 2 / 3}} := by
    ext x
    simp
  have hsub : {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization |
      x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} ⊆
      (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex tetTop.1 := by
    rintro x (hx | hx)
    · exact subset_simplex_of_isElementaryDisc hA hx
    · exact subset_simplex_of_isElementaryDisc hB hx
  rw [inter_eq_left.mpr hsub, hS, pieces_sUnion (by simp)]
  · ext C
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact nonempty_of_isElementaryDisc hA
    · exact nonempty_of_isElementaryDisc hB
  · rintro C (rfl | rfl)
    · exact isClosed_of_isElementaryDisc hA
    · exact isClosed_of_isElementaryDisc hB
  · rintro C (rfl | rfl)
    · exact isPreconnected_of_isElementaryDisc hA
    · exact isPreconnected_of_isElementaryDisc hB
  · rintro C (rfl | rfl) C' (rfl | rfl) ⟨x, hx, hx'⟩
    · rfl
    · have h1 : x.1 0 = 1 / 3 := hx
      have h2 : x.1 0 = 2 / 3 := hx'
      linarith
    · have h1 : x.1 0 = 2 / 3 := hx
      have h2 : x.1 0 = 1 / 3 := hx'
      linarith
    · rfl

/-- Two parallel triangles form a normal surface, which is not connected. -/
theorem isNormalSurface_parallel :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} := by
  have hA := isElementaryDisc_level 0 (t := 1 / 3) (by norm_num) (by norm_num)
  have hB := isElementaryDisc_level 0 (t := 2 / 3) (by norm_num) (by norm_num)
  have hd : Disjoint {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | x.1 0 = 1 / 3}
      {x | x.1 0 = 2 / 3} := by
    rw [disjoint_left]
    intro x hx hx'
    have h1 : x.1 0 = 1 / 3 := hx
    have h2 : x.1 0 = 2 / 3 := hx'
    linarith
  refine ⟨(Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top
      (isProperDiscRel_level 0 (by norm_num) (by norm_num))).union
    (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top
      (isProperDiscRel_level 0 (by norm_num) (by norm_num))) hd, ?_, fun s => ?_⟩
  · rintro x (hx | hx)
    · exact mem_iUnion.mpr ⟨tetTop, subset_simplex_of_isElementaryDisc hA hx⟩
    · exact mem_iUnion.mpr ⟨tetTop, subset_simplex_of_isElementaryDisc hB hx⟩
  · rw [eq_tetTop s, pieces_parallel]
    refine ⟨by simp, ?_⟩
    rintro δ (rfl | rfl)
    · exact ⟨0, hA⟩
    · exact ⟨0, hB⟩

/-- The normal coordinates of two parallel triangles at the vertex `0` are
`(2, 0, 0, 0, 0, 0, 0)`: each disc is counted. -/
theorem normalCoord_parallel :
    (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).normalCoord
      {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} = Pi.single (tetTop, 0) 2 := by
  have hA := isElementaryDisc_level 0 (t := 1 / 3) (by norm_num) (by norm_num)
  have hB := isElementaryDisc_level 0 (t := 2 / 3) (by norm_num) (by norm_num)
  have hne : ({x | x.1 0 = 1 / 3} : Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) ≠
      {x | x.1 0 = 2 / 3} := by
    intro h
    obtain ⟨x, hx⟩ := nonempty_of_isElementaryDisc hA
    have h1 : x.1 0 = 1 / 3 := hx
    have h2 : x.1 0 = 2 / 3 := by
      rw [h] at hx
      exact hx
    linarith
  funext i
  obtain ⟨s, k⟩ := i
  obtain rfl := eq_tetTop s
  unfold normalCoord
  simp only
  rw [pieces_parallel]
  by_cases hk : k = 0
  · subst hk
    have h1 : {δ | δ ∈ ({{x | x.1 0 = 1 / 3}, {x | x.1 0 = 2 / 3}} :
        Set (Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) ∧
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc
          tetTop 0 δ} = {{x | x.1 0 = 1 / 3}, {x | x.1 0 = 2 / 3}} := by
      ext δ
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact hA
      · exact hB
    rw [h1, ncard_pair hne]
    simp
  · have h1 : {δ | δ ∈ ({{x | x.1 0 = 1 / 3}, {x | x.1 0 = 2 / 3}} :
        Set (Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) ∧
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc
          tetTop k δ} = ∅ := by
      ext δ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) h'
      · exact hk (eq_of_isElementaryDisc h' hA)
      · exact hk (eq_of_isElementaryDisc h' hB)
    rw [h1, ncard_empty]
    have hne' : (tetTop, k) ≠ (tetTop, (0 : Fin 7)) := fun e => hk (Prod.mk.inj e).2
    simp [Pi.single_eq_of_ne hne']

/-! ### Surfaces that meet each tetrahedron in at most one disc -/

/-- A properly embedded surface that lies in the union of the tetrahedra and meets each of them
in an elementary disc is a normal surface. -/
theorem isNormalSurface_of_forall_isElementaryDisc {T : TriangulationB X} {S : Set X}
    (hp : Manifold3.IsProperSurface S)
    (hsub : S ⊆ ⋃ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
      T.simplex s.1)
    (k : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} → Fin 7)
    (h : ∀ s, T.IsElementaryDisc s (k s) (S ∩ T.simplex s.1)) : T.IsNormalSurface S := by
  refine ⟨hp, hsub, fun s => ?_⟩
  rw [pieces_of_isPreconnected (isPreconnected_of_isElementaryDisc (h s))
    (nonempty_of_isElementaryDisc (h s))]
  exact ⟨finite_singleton _, fun δ hδ => ⟨k s, by rw [mem_singleton_iff.mp hδ]; exact h s⟩⟩

/-- If a set meets every tetrahedron `s` in an elementary disc of type `k s`, then its normal
coordinates are `1` at the pairs `(s, k s)` and `0` elsewhere. -/
theorem normalCoord_of_forall_isElementaryDisc {T : TriangulationB X} {S : Set X}
    (k : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} → Fin 7)
    (h : ∀ s, T.IsElementaryDisc s (k s) (S ∩ T.simplex s.1)) :
    T.normalCoord S = fun i => if i.2 = k i.1 then 1 else 0 := by
  funext i
  obtain ⟨s, k'⟩ := i
  unfold normalCoord
  simp only
  rw [pieces_of_isPreconnected (isPreconnected_of_isElementaryDisc (h s))
    (nonempty_of_isElementaryDisc (h s))]
  by_cases hk : k' = k s
  · subst hk
    have h1 : {δ' | δ' ∈ ({S ∩ T.simplex s.1} : Set (Set X)) ∧ T.IsElementaryDisc s (k s) δ'} =
        {S ∩ T.simplex s.1} := by
      ext δ'
      simp only [mem_ofPred_eq, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact h s
    rw [h1, ncard_singleton, if_pos rfl]
  · have h1 : {δ' | δ' ∈ ({S ∩ T.simplex s.1} : Set (Set X)) ∧ T.IsElementaryDisc s k' δ'} =
        ∅ := by
      ext δ'
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl h'
      exact hk (eq_of_isElementaryDisc h' (h s))
    rw [h1, ncard_empty, if_neg hk]

/-! ### The link of a vertex in two glued tetrahedra -/

/-- The complex `twoTetrahedra` consists of the tetrahedra `tetA = {0, 1, 2, 3}` and
`tetB = {1, 2, 3, 4}`, glued along the triangle `{1, 2, 3}`, and of their faces. -/
theorem twoTetrahedra_eq :
    (∀ s : Finset (Fin 5), s ∈ twoTetrahedra ↔
      s.Nonempty ∧ (s ⊆ {0, 1, 2, 3} ∨ s ⊆ {1, 2, 3, 4})) ∧
    tetA.1 = {0, 1, 2, 3} ∧ tetB.1 = {1, 2, 3, 4} ∧ ∀ s, s = tetA ∨ s = tetB := by
  refine ⟨fun s => ?_, rfl, rfl, eq_tetA_or_tetB⟩
  unfold twoTetrahedra
  rw [mem_facetComplex]
  refine and_congr_right fun hs => ⟨?_, ?_⟩
  · rintro (⟨t, ht, hst⟩ | ⟨v, rfl⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inl hst
      · exact Or.inr hst
    · revert v
      decide
  · rintro (h | h)
    · exact Or.inl ⟨_, by simp, h⟩
    · exact Or.inl ⟨_, by simp, h⟩

/-- The triangulated space of `twoTetrahedra` is a `3`-ball whose boundary consists of the six
triangles other than the common one: the points with a vanishing coordinate at `1`, `2` or `3`. -/
theorem boundary_twoTetrahedra :
    TopManifold.boundary 3 ↥twoTetrahedra.stdRealization =
      {x | x.1 1 = 0 ∨ x.1 2 = 0 ∨ x.1 3 = 0} :=
  boundary_realization_twoTetrahedra

/-- The link `x 1 = 1 / 2` of the vertex `1` of the common triangle meets the first tetrahedron
in a triangle that cuts off its vertex of rank `1`, and the second tetrahedron in a triangle
that cuts off its vertex of rank `0`. -/
theorem isElementaryDisc_vertexLink :
    (TriangulationB.ofComplex twoTetrahedra).IsElementaryDisc tetA 1
      ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex twoTetrahedra).simplex tetA.1) ∧
    (TriangulationB.ofComplex twoTetrahedra).IsElementaryDisc tetB 0
      ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex twoTetrahedra).simplex tetB.1) := by
  have hcutA : discCut ({0, 1, 2, 3} : Finset (Fin 5)) 1 = {1} := by decide
  have hcutB : discCut ({1, 2, 3, 4} : Finset (Fin 5)) 0 = {1} := by decide
  have key : ∀ (s : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4}) (k : Fin 7),
      discCut s.1 k = {1} →
      (TriangulationB.ofComplex twoTetrahedra).IsElementaryDisc s k
        ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex twoTetrahedra).simplex s.1) := by
    intro s k hcut
    refine ⟨id, fun i => if i = 1 then -(1 - 1 / 2) else 1 / 2, continuousOn_id, injOn_id _,
      fun _ _ => image_id _, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · have hw' : w ∈ discCut s.1 k := hw
      rw [hcut, Finset.mem_singleton] at hw'
      simp only [hw', if_true]
      norm_num
    · have hw' : w ∈ s.1 \ discCut s.1 k := hw
      rw [hcut, Finset.mem_sdiff, Finset.mem_singleton] at hw'
      simp only [hw'.2, if_false]
      norm_num
    · rw [simplex_ofComplex]
      ext x
      simp only [Homeomorph.refl_apply, id_eq, image_id', mem_preimage, mem_ofPred_eq,
        mem_inter_iff]
      have hsum : ∀ y : Fin 5 → ℝ, y ∈ stdSimplex ℝ (Fin 5) →
          ∑ i, (if i = 1 then -(1 - 1 / 2 : ℝ) else 1 / 2) * y i = 1 / 2 - y 1 :=
        fun y hy => sum_ite_mul_eq (1 : Fin 5) (1 / 2) hy.2
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨hx, by rw [hsum _ hx.1, h]; ring⟩
      · rintro ⟨hx, h⟩
        rw [hsum _ hx.1] at h
        exact ⟨by linarith, hx⟩
  exact ⟨key tetA 1 hcutA, key tetB 0 hcutB⟩

/-- The link of the vertex `1` in the two glued tetrahedra is a normal surface: a disc made of
one triangle in each tetrahedron. -/
theorem isNormalSurface_vertexLink :
    (TriangulationB.ofComplex twoTetrahedra).IsNormalSurface {x | x.1 1 = 1 / 2} := by
  refine isNormalSurface_of_forall_isElementaryDisc
    (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_twoTetrahedra
      isProperDiscRel_vertexLink) ?_ (fun s => if s = tetA then 1 else 0) fun s => ?_
  · intro x _
    rw [mem_iUnion]
    rcases (mem_realization_twoTetrahedra.mp x.2).2 with h | h
    · refine ⟨tetB, ?_⟩
      rw [simplex_ofComplex]
      refine ⟨(mem_realization_twoTetrahedra.mp x.2).1, fun i hi => ?_⟩
      fin_cases i <;> first | exact h | exact absurd (by decide) hi
    · refine ⟨tetA, ?_⟩
      rw [simplex_ofComplex]
      refine ⟨(mem_realization_twoTetrahedra.mp x.2).1, fun i hi => ?_⟩
      fin_cases i <;> first | exact h | exact absurd (by decide) hi
  · rcases eq_tetA_or_tetB s with rfl | rfl
    · rw [if_pos rfl]
      exact isElementaryDisc_vertexLink.1
    · rw [if_neg tetA_ne_tetB.symm]
      exact isElementaryDisc_vertexLink.2

/-- The normal coordinates of the link of the vertex `1`: one triangle of type `1` in the first
tetrahedron and one triangle of type `0` in the second one. -/
theorem normalCoord_vertexLink :
    (TriangulationB.ofComplex twoTetrahedra).normalCoord {x | x.1 1 = 1 / 2} =
      Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 := by
  rw [normalCoord_of_forall_isElementaryDisc (fun s => if s = tetA then 1 else 0) fun s => ?_]
  · funext i
    obtain ⟨s, k⟩ := i
    rcases eq_tetA_or_tetB s with rfl | rfl
    · by_cases hk : k = 1
      · subst hk
        simp [tetA_ne_tetB]
      · have h1 : ((tetA, k) : _ × Fin 7) ≠ (tetA, 1) := fun e => hk (Prod.mk.inj e).2
        simp [hk, h1, tetA_ne_tetB]
    · by_cases hk : k = 0
      · subst hk
        simp [tetA_ne_tetB.symm]
      · have h1 : ((tetB, k) : _ × Fin 7) ≠ (tetB, 0) := fun e => hk (Prod.mk.inj e).2
        simp [hk, h1, tetA_ne_tetB.symm]
  · rcases eq_tetA_or_tetB s with rfl | rfl
    · rw [if_pos rfl]
      exact isElementaryDisc_vertexLink.1
    · rw [if_neg tetA_ne_tetB.symm]
      exact isElementaryDisc_vertexLink.2

/-- The link of the vertex `1` is a vertex surface: its normal coordinates are a minimal vertex
solution of the Haken cone of the two glued tetrahedra. -/
theorem isMinimalVertexSolution_normalCoord_vertexLink :
    IsMinimalVertexSolution (hakenCone twoTetrahedra) fun i =>
      ((TriangulationB.ofComplex twoTetrahedra).normalCoord {x | x.1 1 = 1 / 2} i : ℤ) := by
  rw [normalCoord_vertexLink]
  convert NormalSurface.isMinimalVertexSolution_vertexLink using 1
  funext i
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

/-! ### Sets that are not normal -/

/-- A face of the tetrahedron is not an elementary disc of any type: it passes through
vertices. -/
theorem not_isElementaryDisc_face (k : Fin 7) :
    ¬ (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsElementaryDisc tetTop k
      {x | x.1 0 = 0} := by
  intro h
  have h1 := inter_simplex_singleton_of_isElementaryDisc h (v := (1 : Fin 4)) (Finset.mem_univ _)
  have h2 : (⟨Pi.single 1 1, by rw [realization_top]; exact single_mem_stdSimplex ℝ 1⟩ :
      ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) ∈
      {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | x.1 0 = 0} ∩
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex {1} := by
    refine ⟨by simp, ?_⟩
    rw [simplex_ofComplex, mem_preimage, closedFace_singleton]
    rfl
  rw [h1] at h2
  exact h2

/-- A face of the tetrahedron is not a normal surface: it lies in the boundary. -/
theorem not_isNormalSurface_face :
    ¬ (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 = 0} := by
  rintro ⟨hp, -, -⟩
  refine Manifold3.not_isProperSurface_of_subset_boundary ?_ ?_ hp
  · exact ⟨⟨Pi.single 1 1, by rw [realization_top]; exact single_mem_stdSimplex ℝ 1⟩, by simp⟩
  · intro x hx
    rw [boundary_realization_top]
    exact ⟨0, hx⟩

/-- The flat disc `x 0 = x 1` is properly embedded in the tetrahedron, but it passes through the
vertices `2` and `3`: it is not a normal surface. -/
theorem not_isNormalSurface_diagonal :
    ¬ (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface
      {x | x.1 0 = x.1 1} := by
  rintro ⟨-, -, h⟩
  have hsimp : (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex
      (tetTop : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧
        s.card = 4}).1 = univ := by
    rw [simplex_ofComplex]
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    exact ⟨coe_mem_stdSimplex x, fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hconn := isConnected_of_isProperDiscRel isProperDiscRel_diagonal
  obtain ⟨-, h2⟩ := h tetTop
  rw [hsimp, inter_univ, pieces_of_isPreconnected hconn.isPreconnected hconn.nonempty] at h2
  obtain ⟨k, hk⟩ := h2 _ rfl
  have h1 := inter_simplex_singleton_of_isElementaryDisc hk (v := (2 : Fin 4)) (Finset.mem_univ _)
  have h3 : (⟨Pi.single 2 1, by rw [realization_top]; exact single_mem_stdSimplex ℝ 2⟩ :
      ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) ∈
      {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | x.1 0 = x.1 1} ∩
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex {2} := by
    refine ⟨by simp, ?_⟩
    rw [simplex_ofComplex, mem_preimage, closedFace_singleton]
    rfl
  rw [h1] at h3
  exact h3

/-- The whole tetrahedron is not a normal surface. -/
theorem not_isNormalSurface_univ :
    ¬ (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).IsNormalSurface univ := by
  rintro ⟨-, -, h⟩
  -- the tetrahedron is connected, so it would have to be one elementary disc
  have hconn : IsPreconnected
      (univ : Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe,
      realization_top]
    exact (convex_stdSimplex ℝ (Fin 4)).isPreconnected
  have hsimp : (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex
      (tetTop : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧
        s.card = 4}).1 = univ := by
    rw [simplex_ofComplex]
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    exact ⟨coe_mem_stdSimplex x, fun i hi => absurd (Finset.mem_univ i) hi⟩
  obtain ⟨-, h2⟩ := h tetTop
  rw [hsimp, inter_self, pieces_of_isPreconnected hconn
    ⟨⟨Pi.single 1 1, by rw [realization_top]; exact single_mem_stdSimplex ℝ 1⟩, mem_univ _⟩] at h2
  obtain ⟨k, hk⟩ := h2 univ rfl
  have h1 := inter_simplex_singleton_of_isElementaryDisc hk (v := (1 : Fin 4)) (Finset.mem_univ _)
  have h3 : (⟨Pi.single 1 1, by rw [realization_top]; exact single_mem_stdSimplex ℝ 1⟩ :
      ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) ∈
      (univ : Set ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) ∩
        (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))).simplex {1} := by
    refine ⟨mem_univ _, ?_⟩
    rw [simplex_ofComplex, mem_preimage, closedFace_singleton]
    rfl
  rw [h1] at h3
  exact h3

/-! ### Two tetrahedra with a common edge -/

/-- In the complex `hingedTetrahedra` of two tetrahedra `{0, 1, 2, 3}` and `{1, 2, 4, 5}` that
share only the edge `{1, 2}`, the set `x 1 = 1 / 2` meets the first tetrahedron in a triangle
that cuts off its vertex of rank `1`, and the second tetrahedron in a triangle that cuts off its
vertex of rank `0`. -/
theorem isElementaryDisc_hingedLink :
    (TriangulationB.ofComplex hingedTetrahedra).IsElementaryDisc hingeA 1
      ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex hingedTetrahedra).simplex hingeA.1) ∧
    (TriangulationB.ofComplex hingedTetrahedra).IsElementaryDisc hingeB 0
      ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex hingedTetrahedra).simplex hingeB.1) := by
  have hcutA : discCut ({0, 1, 2, 3} : Finset (Fin 6)) 1 = {1} := by decide
  have hcutB : discCut ({1, 2, 4, 5} : Finset (Fin 6)) 0 = {1} := by decide
  have key : ∀ (s : {s : Finset (Fin 6) // s ∈ hingedTetrahedra ∧ s.card = 4}) (k : Fin 7),
      discCut s.1 k = {1} →
      (TriangulationB.ofComplex hingedTetrahedra).IsElementaryDisc s k
        ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex hingedTetrahedra).simplex s.1) := by
    intro s k hcut
    refine ⟨id, fun i => if i = 1 then -(1 - 1 / 2) else 1 / 2, continuousOn_id, injOn_id _,
      fun _ _ => image_id _, fun w hw => ?_, fun w hw => ?_, hingedLink_inter_simplex s.1⟩
    · have hw' : w ∈ discCut s.1 k := hw
      rw [hcut, Finset.mem_singleton] at hw'
      simp only [hw', if_true]
      norm_num
    · have hw' : w ∈ s.1 \ discCut s.1 k := hw
      rw [hcut, Finset.mem_sdiff, Finset.mem_singleton] at hw'
      simp only [hw'.2, if_false]
      norm_num
  exact ⟨key hingeA 1 hcutA, key hingeB 0 hcutB⟩

/-- The set `x 1 = 1 / 2` in the two tetrahedra with a common edge is not a normal surface,
although it is compact, lies in the two tetrahedra and meets each of them in one elementary disc:
the two triangles have a single point in common, and near that point the set is not a surface. -/
theorem not_isNormalSurface_hingedLink :
    ¬ (TriangulationB.ofComplex hingedTetrahedra).IsNormalSurface {x | x.1 1 = 1 / 2} :=
  fun h => not_isProperSurface_hingedLink h.1

end NormalSurfaceSanity

end TriangulationB
