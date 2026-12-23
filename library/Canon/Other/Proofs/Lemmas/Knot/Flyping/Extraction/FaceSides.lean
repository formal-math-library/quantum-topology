import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FaceDrawing
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FrameCells
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ChainPoint

/-!
# The sides of a face and the marks on them

The boundary of a face in space is made of sides, each a chain of edges between two corners. Along
a side a second chain with the same space carries marks at increasing places, which cut the side
into gaps. This gives the boundary data of chords drawn in the face.

## Main definitions

* `Canon.Flyping.FaceSides`: the sides of a face and the marks on them.
* `Canon.Flyping.FaceSides.Landmarks`: marks in the gaps and beside the points.

## Main results

* `Canon.Flyping.FaceSides.eq_or_eq_of_mem`: two sides meet only in ends.
* `Canon.Flyping.FaceSides.nonempty_landmarks`: marks in the gaps and beside the points.
* `Canon.Flyping.FaceSides.nonempty_discChart`: with chords between the marks it gives a chart.
-/

noncomputable section

namespace Canon.Flyping

open TriangleSurface PLDisc Finset Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {G ι σ : Type*}

/-- The sides of a face. Each side has a chain in the boundary and a track, a second chain with
the same space and ends, along which the marks are placed; the item at a mark has the gaps on
either side of the mark before and after it, in one order or the other. -/
structure FaceSides (before after : ι → G) (onFace : ι → Prop) (gapOn : G → Prop) (σ : Type*)
    where
  /-- The triangles of the face. -/
  face : Finset (Finset E)
  /-- The chain of a side in the boundary. -/
  chain : σ → ℕ → E
  /-- The number of edges of a side. -/
  len : σ → ℕ
  /-- The track of a side. -/
  track : σ → ℕ → E
  /-- The number of segments of a track. -/
  trackLen : σ → ℕ
  /-- The number of marks on a side. -/
  num : σ → ℕ
  /-- The place of a mark on the track. -/
  place : ∀ s, Fin (num s) → ℝ
  /-- The item at a mark. -/
  item : ∀ s, Fin (num s) → ι
  /-- The gaps of a side. -/
  gap : ∀ s, Fin (num s + 1) → G
  isEmbedded : IsEmbedded face id
  isDisc : IsDisc face
  mem_boundary : ∀ e, e ∈ boundary face ↔ ∃ s, e ∈ chainEdges (chain s) (len s)
  eq_of_mem : ∀ s s', ∀ e ∈ chainEdges (chain s) (len s),
    e ∈ chainEdges (chain s') (len s') → s = s'
  len_pos : ∀ s, 0 < len s
  trackLen_pos : ∀ s, 0 < trackLen s
  chain_injOn : ∀ s, Set.InjOn (chain s) (Set.Iic (len s))
  track_injOn : ∀ s, Set.InjOn (chainPoint (track s) (trackLen s)) (Set.Icc 0 (trackLen s : ℝ))
  track_space : ∀ s, chainPoint (track s) (trackLen s) '' Set.Icc 0 (trackLen s : ℝ) =
    ⋃ e ∈ chainEdges (chain s) (len s), convexHull ℝ (e : Set E)
  track_zero : ∀ s, track s 0 = chain s 0
  track_last : ∀ s, track s (trackLen s) = chain s (len s)
  place_mem : ∀ s j, place s j ∈ Set.Ioo 0 (trackLen s : ℝ)
  place_mono : ∀ s, StrictMono (place s)
  onFace_iff : ∀ p, onFace p ↔ ∃ s j, item s j = p
  item_injective : ∀ s s' j j', item s j = item s' j' → s = s' ∧ (j : ℕ) = j'
  gapOn_iff : ∀ g, gapOn g ↔ ∃ s i, gap s i = g
  gap_injective : ∀ s s' i i', gap s i = gap s' i' → s = s' ∧ (i : ℕ) = i'
  before_after : ∀ s j,
    (before (item s j) = gap s j.castSucc ∧ after (item s j) = gap s j.succ) ∨
      (before (item s j) = gap s j.succ ∧ after (item s j) = gap s j.castSucc)

namespace FaceSides

variable {before after : ι → G} {onFace : ι → Prop} {gapOn : G → Prop}
  (B : FaceSides before after onFace gapOn σ)

/-- The point of a side at a place of its track. -/
def point (s : σ) (t : ℝ) : E := chainPoint (B.track s) (B.trackLen s) t

/-- A gap at an end of a side, with the corner there. -/
def IsEndGap (s : σ) (g : G) (z : E) : Prop :=
  (g = B.gap s 0 ∧ z = B.chain s 0) ∨ (g = B.gap s (Fin.last _) ∧ z = B.chain s (B.len s))

include B in
/-- A point of a side lies on the boundary of the face. -/
theorem point_mem {s : σ} {t : ℝ} (ht : t ∈ Set.Icc 0 (B.trackLen s : ℝ)) :
    B.point s t ∈ edgeSpace (boundary B.face) := by
  have : B.point s t ∈ ⋃ e ∈ chainEdges (B.chain s) (B.len s), convexHull ℝ (e : Set E) :=
    B.track_space s ▸ Set.mem_image_of_mem _ ht
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 this
  exact Set.mem_iUnion₂.2 ⟨e, (B.mem_boundary e).2 ⟨s, he⟩, hze⟩

include B in
/-- **Two sides meet only in ends.** -/
theorem eq_or_eq_of_mem {s s' : σ} (hne : s ≠ s') {z : E}
    (hz : z ∈ ⋃ e ∈ chainEdges (B.chain s) (B.len s), convexHull ℝ (e : Set E))
    (hz' : z ∈ ⋃ e ∈ chainEdges (B.chain s') (B.len s'), convexHull ℝ (e : Set E)) :
    z = B.chain s 0 ∨ z = B.chain s (B.len s) := by
  classical
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
  obtain ⟨e', he', hze'⟩ := Set.mem_iUnion₂.1 hz'
  have heb : e ∈ boundary B.face := (B.mem_boundary e).2 ⟨s, he⟩
  have heb' : e' ∈ boundary B.face := (B.mem_boundary e').2 ⟨s', he'⟩
  have hee : e ≠ e' := fun h => hne (B.eq_of_mem s s' e he (h ▸ he'))
  -- the point is a common end of the two edges
  obtain ⟨hzin, hzin'⟩ : z ∈ e ∧ z ∈ e' :=
    mem_of_mem_convexHull_inter (mem_edges.1 (boundary_subset_edges heb)).1
      (mem_edges.1 (boundary_subset_edges heb')).1 hee
      (B.isEmbedded.edge_inter (boundary_subset_edges heb) (boundary_subset_edges heb') hze hze')
  obtain ⟨i, hi, rfl⟩ := mem_image.1 he
  rw [mem_range] at hi
  obtain ⟨k, hk, hzk⟩ : ∃ k, k ≤ B.len s ∧ z = B.chain s k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
    rcases hzin with rfl | rfl
    exacts [⟨i, hi.le, rfl⟩, ⟨i + 1, hi, rfl⟩]
  subst hzk
  by_contra! h
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => h.1 (by rw [h0])
  have hk1 : k < B.len s := lt_of_le_of_ne hk fun h1 => h.2 (by rw [h1])
  have hin : ∀ j < B.len s, ({B.chain s j, B.chain s (j + 1)} : Finset E) ∈ boundary B.face :=
    fun j hj => (B.mem_boundary _).2 ⟨s, mem_image.2 ⟨j, mem_range.2 hj, rfl⟩⟩
  have hmem : B.chain s k ∈ vertices (boundary B.face) :=
    mem_vertices.2 ⟨_, hin k hk1, mem_insert_self _ _⟩
  have htwo := (exists_coboundary_eq B.isDisc.card_eq B.isDisc.degree_le B.isDisc.connected
    (by rw [if_pos B.isDisc.boundary_nonempty]; exact B.isDisc.eulerChar_eq)).2 _ hmem
  have hd : ({B.chain s (k - 1), B.chain s (k - 1 + 1)} : Finset E) ≠
      {B.chain s k, B.chain s (k + 1)} := fun e => by
    have : B.chain s (k + 1) ∈ ({B.chain s (k - 1), B.chain s (k - 1 + 1)} : Finset E) :=
      e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with this | this <;>
      have := B.chain_injOn s (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) this <;> omega
  have hothers : ∀ j < B.len s, ({B.chain s j, B.chain s (j + 1)} : Finset E) ≠ e' :=
    fun j hj e => hne (B.eq_of_mem s s' _ (mem_image.2 ⟨j, mem_range.2 hj, rfl⟩) (e ▸ he'))
  have hsub : ({{B.chain s (k - 1), B.chain s (k - 1 + 1)}, {B.chain s k, B.chain s (k + 1)}, e'} :
      Finset (Finset E)) ⊆ (boundary B.face).filter (B.chain s k ∈ ·) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨hin _ (by omega), by simp [show k - 1 + 1 = k by omega]⟩,
      ⟨hin k hk1, mem_insert_self _ _⟩, heb', hzin'⟩
  have := card_le_card hsub
  rw [htwo, card_insert_of_notMem, card_pair (hothers k hk1)] at this
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hd, hothers _ (by omega)⟩

include B in
/-- A mark of another side lies off a side. -/
theorem point_place_notMem {s s' : σ} (hne : s ≠ s') (j : Fin (B.num s')) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (B.trackLen s : ℝ)) : B.point s t ≠ B.point s' (B.place s' j) := by
  intro h
  have hmem := B.place_mem s' j
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (B.trackLen s' : ℝ) := ⟨le_rfl, Nat.cast_nonneg _⟩
  have h1 : (B.trackLen s' : ℝ) ∈ Set.Icc 0 (B.trackLen s' : ℝ) := ⟨Nat.cast_nonneg _, le_rfl⟩
  rcases B.eq_or_eq_of_mem hne.symm
    (B.track_space s' ▸ Set.mem_image_of_mem _ (Set.Ioo_subset_Icc_self hmem))
    (by
      change B.point s' (B.place s' j) ∈ _
      rw [← h]
      exact B.track_space s ▸ Set.mem_image_of_mem _ ht) with e | e
  · rw [← B.track_zero, ← chainPoint_zero (p := B.track s') (n := B.trackLen s')] at e
    exact hmem.1.ne' (B.track_injOn s' (Set.Ioo_subset_Icc_self hmem) h0 e)
  · rw [← B.track_last, ← chainPoint_natCast (p := B.track s') (le_refl (B.trackLen s'))] at e
    exact hmem.2.ne (B.track_injOn s' (Set.Ioo_subset_Icc_self hmem) h1 e)

/-- The start of a gap on the track. -/
def lower (s : σ) (i : Fin (B.num s + 1)) : ℝ :=
  if h : (i : ℕ) = 0 then 0 else B.place s ⟨i - 1, by omega⟩

/-- The end of a gap on the track. -/
def upper (s : σ) (i : Fin (B.num s + 1)) : ℝ :=
  if h : (i : ℕ) = B.num s then B.trackLen s else B.place s ⟨i, by omega⟩

include B in
/-- A gap is a proper interval of the track. -/
theorem lower_lt_upper (s : σ) (i : Fin (B.num s + 1)) :
    0 ≤ B.lower s i ∧ B.lower s i < B.upper s i ∧ B.upper s i ≤ B.trackLen s := by
  simp only [lower, upper]
  split_ifs with h1 h2 h2
  · exact ⟨le_rfl, by exact_mod_cast B.trackLen_pos s, le_rfl⟩
  · exact ⟨le_rfl, (B.place_mem s _).1, (B.place_mem s _).2.le⟩
  · exact ⟨(B.place_mem s _).1.le, (B.place_mem s _).2, le_rfl⟩
  · exact ⟨(B.place_mem s _).1.le, B.place_mono s (by simp only [Fin.lt_def]; omega),
      (B.place_mem s _).2.le⟩

include B in
/-- No mark lies in a gap. -/
theorem notMem_gap (s : σ) (i : Fin (B.num s + 1)) (j : Fin (B.num s)) :
    B.place s j ≤ B.lower s i ∨ B.upper s i ≤ B.place s j := by
  simp only [lower, upper]
  rcases lt_or_ge (j : ℕ) i with h | h
  · refine .inl ?_
    rw [dif_neg (by omega)]
    exact (B.place_mono s).monotone (by simp only [Fin.le_def]; omega)
  · refine .inr ?_
    rw [dif_neg (by omega)]
    exact (B.place_mono s).monotone (by simp only [Fin.le_def]; omega)

/-- Marks in the gaps of a face and next to its points, with parts of the boundary between them
that are free of points. The neighbours of a point are on its track, within the pieces at it. -/
structure Landmarks (node : ι → E) where
  /-- A mark in each gap. -/
  mid : G → E
  /-- A place next to each point towards the gap before it. -/
  back : ι → E
  /-- A place next to each point towards the gap after it. -/
  front : ι → E
  exists_offset : ∀ p, onFace p → ∃ s j, p = B.item s j ∧ ∃ δ > 0,
    (∀ k : ℕ, k ≤ B.trackLen s → (k : ℝ) ≠ B.place s j → δ < |B.place s j - k|) ∧
    (back p = B.point s (B.place s j - δ) ∧ front p = B.point s (B.place s j + δ) ∧
        before p = B.gap s j.castSucc ∧ after p = B.gap s j.succ ∨
      back p = B.point s (B.place s j + δ) ∧ front p = B.point s (B.place s j - δ) ∧
        before p = B.gap s j.succ ∧ after p = B.gap s j.castSucc)
  node_injective : ∀ p q, onFace p → onFace q → node p = node q → p = q
  mid_mem : ∀ g, gapOn g →
    mid g ∈ edgeSpace (boundary B.face) ∧ ∀ q, onFace q → node q ≠ mid g
  back_segment : ∀ p, onFace p → back p ≠ node p ∧
    segment ℝ (back p) (node p) ⊆ edgeSpace (boundary B.face) ∧
    ∀ q, onFace q → node q ∈ segment ℝ (back p) (node p) → q = p
  front_segment : ∀ p, onFace p → front p ≠ node p ∧
    segment ℝ (front p) (node p) ⊆ edgeSpace (boundary B.face) ∧
    ∀ q, onFace q → node q ∈ segment ℝ (front p) (node p) → q = p
  segments_inter : ∀ p, onFace p →
    segment ℝ (back p) (node p) ∩ segment ℝ (front p) (node p) ⊆ {node p}
  path_before : ∀ p, onFace p → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary B.face) ∧ (∀ q, onFace q → node q ∉ K) ∧
    mid (before p) ∈ K ∧ back p ∈ K
  path_after : ∀ p, onFace p → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary B.face) ∧ (∀ q, onFace q → node q ∉ K) ∧
    mid (after p) ∈ K ∧ front p ∈ K
  path_corner : ∀ s g z, B.IsEndGap s g z → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary B.face) ∧ (∀ q, onFace q → node q ∉ K) ∧ mid g ∈ K ∧ z ∈ K

open Classical in
include B in
/-- **The landmarks of the marks.** -/
theorem nonempty_landmarks {node : ι → E}
    (hnode : ∀ s j, node (B.item s j) = B.point s (B.place s j)) :
    Nonempty (B.Landmarks node) := by
  have hIcc : ∀ {s} (j : Fin (B.num s)), B.place s j ∈ Set.Icc 0 (B.trackLen s : ℝ) :=
    fun j => Set.Ioo_subset_Icc_self (B.place_mem _ j)
  -- where a part of a side is free of marks
  have hfree : ∀ (s : σ) (a b : ℝ), 0 ≤ a → b ≤ B.trackLen s →
      (∀ j, B.place s j < a ∨ b < B.place s j) → ∀ p, onFace p →
      node p ∉ B.point s '' Set.Icc a b := by
    rintro s a b ha hb hpl p hp ⟨t, ht, e⟩
    obtain ⟨s', j, rfl⟩ := (B.onFace_iff p).1 hp
    rw [hnode] at e
    have htI : t ∈ Set.Icc 0 (B.trackLen s : ℝ) := ⟨ha.trans ht.1, ht.2.trans hb⟩
    rcases eq_or_ne s s' with rfl | hne
    · obtain rfl := B.track_injOn s htI (hIcc j) e
      rcases hpl j with h | h <;> linarith [ht.1, ht.2]
    · exact B.point_place_notMem hne j htI e
  -- room round each mark
  have hroom : ∀ (s : σ) (j : Fin (B.num s)), ∃ δ > 0,
      (∀ u ∈ insert (0 : ℝ) ((range (B.trackLen s + 1)).image (Nat.cast : ℕ → ℝ) ∪
        univ.image (B.place s)), u ≠ B.place s j → δ < |B.place s j - u|) := by
    intro s j
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ insert (0 : ℝ)
        ((range (B.trackLen s + 1)).image (Nat.cast : ℕ → ℝ) ∪ univ.image (B.place s)),
        u ≠ B.place s j → δ < |B.place s j - u| := by
      rw [Finset.eventually_all]
      intro u _
      by_cases hu : u = B.place s j
      · exact .of_forall fun _ h => absurd hu h
      · exact (eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (Ne.symm hu))))).mono fun _ h _ => h
    obtain ⟨δ, hδ, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists
    exact ⟨δ, hδ, h⟩
  choose δ hδ hδu using hroom
  have hδplace : ∀ s (j k : Fin (B.num s)), k ≠ j → δ s j < |B.place s j - B.place s k| :=
    fun s j k hk => hδu s j _
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_image_of_mem _ (mem_univ k))))
      fun e => hk ((B.place_mono s).injective e)
  have hδnat : ∀ s (j : Fin (B.num s)) (k : ℕ), k ≤ B.trackLen s →
      (k : ℝ) ≠ B.place s j → δ s j < |B.place s j - k| := fun s j k hk hne =>
    hδu s j _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (mem_image_of_mem _ (mem_range.2 (by omega))))) hne
  have hδ0 : ∀ s (j : Fin (B.num s)),
      δ s j < B.place s j ∧ B.place s j + δ s j < B.trackLen s := by
    intro s j
    have h0 := hδnat s j 0 (Nat.zero_le _) (by simpa using (B.place_mem s j).1.ne)
    have h1 := hδnat s j _ le_rfl (B.place_mem s j).2.ne'
    rw [abs_of_pos (by simpa using (B.place_mem s j).1)] at h0
    rw [abs_of_neg (by linarith [(B.place_mem s j).2])] at h1
    constructor <;> simp at h0 <;> linarith
  have hseg : ∀ s (j : Fin (B.num s)),
      segment ℝ (B.point s (B.place s j - δ s j)) (B.point s (B.place s j)) =
        B.point s '' Set.Icc (B.place s j - δ s j) (B.place s j) ∧
      segment ℝ (B.point s (B.place s j + δ s j)) (B.point s (B.place s j)) =
        B.point s '' Set.Icc (B.place s j) (B.place s j + δ s j) := by
    intro s j
    obtain ⟨h0, h1⟩ := hδ0 s j
    have hd := hδ s j
    constructor
    · obtain ⟨i, hi, hi0, hi1⟩ := exists_piece (B.trackLen_pos s)
        (t := B.place s j - δ s j) ⟨by linarith, by linarith⟩
      refine segment_chainPoint hi hi0 (by linarith) ?_
      by_contra! hc
      have := hδnat s j (i + 1) hi (by push_cast; linarith)
      push_cast at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    · obtain ⟨i, hi, hi0, hi1⟩ := exists_piece (B.trackLen_pos s)
        (t := B.place s j + δ s j) ⟨by linarith, by linarith⟩
      rw [segment_symm]
      refine segment_chainPoint hi ?_ (by linarith) hi1
      by_contra! hc
      have := hδnat s j i hi.le (by linarith)
      rw [abs_of_neg (by linarith)] at this
      linarith
  let mid : G → E := fun g =>
    if h : ∃ x : Σ s, Fin (B.num s + 1), B.gap x.1 x.2 = g then
      B.point h.choose.1 ((B.lower h.choose.1 h.choose.2 + B.upper h.choose.1 h.choose.2) / 2)
    else 0
  have hmid : ∀ s i, mid (B.gap s i) = B.point s ((B.lower s i + B.upper s i) / 2) := by
    intro s i
    have hex : ∃ x : Σ s, Fin (B.num s + 1), B.gap x.1 x.2 = B.gap s i := ⟨⟨s, i⟩, rfl⟩
    simp only [mid, dif_pos hex]
    obtain ⟨hs, hi⟩ := B.gap_injective _ _ _ _ hex.choose_spec
    obtain ⟨⟨s', i'⟩, hx⟩ : ∃ x, x = hex.choose := ⟨_, rfl⟩
    rw [← hx] at hs hi ⊢
    simp only at hs
    subst hs
    rw [Fin.ext hi]
  let back : ι → E := fun p =>
    if h : ∃ x : Σ s, Fin (B.num s), B.item x.1 x.2 = p then
      if before p = B.gap h.choose.1 h.choose.2.castSucc then
        B.point h.choose.1 (B.place h.choose.1 h.choose.2 - δ h.choose.1 h.choose.2)
      else B.point h.choose.1 (B.place h.choose.1 h.choose.2 + δ h.choose.1 h.choose.2)
    else 0
  let front : ι → E := fun p =>
    if h : ∃ x : Σ s, Fin (B.num s), B.item x.1 x.2 = p then
      if before p = B.gap h.choose.1 h.choose.2.castSucc then
        B.point h.choose.1 (B.place h.choose.1 h.choose.2 + δ h.choose.1 h.choose.2)
      else B.point h.choose.1 (B.place h.choose.1 h.choose.2 - δ h.choose.1 h.choose.2)
    else 0
  -- a mark, its two neighbours and the parts between them and the marks of its gaps
  have hnear : ∀ s j, ∀ a, (a = B.point s (B.place s j - δ s j) ∨
      a = B.point s (B.place s j + δ s j)) →
      a ≠ B.point s (B.place s j) ∧
      segment ℝ a (B.point s (B.place s j)) ⊆ edgeSpace (boundary B.face) ∧
      ∀ q, onFace q → node q ∈ segment ℝ a (B.point s (B.place s j)) → q = B.item s j := by
    intro s j a ha
    obtain ⟨h0, h1⟩ := hδ0 s j
    have hd := hδ s j
    have hsub : ∀ x ∈ Set.Icc (B.place s j - δ s j) (B.place s j + δ s j),
        x ∈ Set.Icc 0 (B.trackLen s : ℝ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have huniq : ∀ q, onFace q → ∀ t ∈ Set.Icc (B.place s j - δ s j) (B.place s j + δ s j),
        node q = B.point s t → q = B.item s j := by
      intro q hq t ht e
      obtain ⟨s', k, rfl⟩ := (B.onFace_iff q).1 hq
      rw [hnode] at e
      rcases eq_or_ne s s' with rfl | hne
      · obtain rfl := B.track_injOn s (hIcc k) (hsub t ht) e
        by_contra hkj
        have := hδplace s j k fun h => hkj (by rw [h])
        rcases lt_abs.1 this with h | h <;> linarith [ht.1, ht.2]
      · exact absurd e.symm (B.point_place_notMem hne k (hsub t ht))
    rcases ha with rfl | rfl
    · refine ⟨fun e => ?_, (hseg s j).1.subset.trans ?_, fun q hq hmem => ?_⟩
      · have := B.track_injOn s (hsub _ ⟨le_rfl, by linarith⟩) (hIcc j) e
        linarith
      · rintro _ ⟨x, hx, rfl⟩
        exact B.point_mem (hsub x ⟨hx.1, by linarith [hx.2]⟩)
      · rw [(hseg s j).1] at hmem
        obtain ⟨t, ht, e⟩ := hmem
        exact huniq q hq t ⟨ht.1, by linarith [ht.2]⟩ e.symm
    · refine ⟨fun e => ?_, (hseg s j).2.subset.trans ?_, fun q hq hmem => ?_⟩
      · have := B.track_injOn s (hsub _ ⟨by linarith, le_rfl⟩) (hIcc j) e
        linarith
      · rintro _ ⟨x, hx, rfl⟩
        exact B.point_mem (hsub x ⟨by linarith [hx.1], hx.2⟩)
      · rw [(hseg s j).2] at hmem
        obtain ⟨t, ht, e⟩ := hmem
        exact huniq q hq t ⟨by linarith [ht.1], ht.2⟩ e.symm
  have hsegs : ∀ s j, segment ℝ (B.point s (B.place s j - δ s j)) (B.point s (B.place s j)) ∩
      segment ℝ (B.point s (B.place s j + δ s j)) (B.point s (B.place s j)) ⊆
      {B.point s (B.place s j)} := by
    intro s j z hz
    rw [(hseg s j).1, (hseg s j).2] at hz
    obtain ⟨⟨a, ha, rfl⟩, b, hb, e⟩ := hz
    obtain ⟨h0, h1⟩ := hδ0 s j
    have := B.track_injOn s (x₁ := b) ⟨by linarith [hb.1, (B.place_mem s j).1], by linarith [hb.2]⟩
      (x₂ := a) ⟨by linarith [ha.1], by linarith [ha.2, (B.place_mem s j).2]⟩ e
    rw [Set.mem_singleton_iff, show a = B.place s j from le_antisymm ha.2 (this ▸ hb.1)]
  -- a connected part inside a gap
  have hpath : ∀ s (i : Fin (B.num s + 1)) (x : ℝ), B.lower s i < x → x < B.upper s i →
      ∃ K : Set E, IsPreconnected K ∧ K ⊆ edgeSpace (boundary B.face) ∧
        (∀ q, onFace q → node q ∉ K) ∧ mid (B.gap s i) ∈ K ∧ B.point s x ∈ K := by
    intro s i x hx0 hx1
    obtain ⟨hl, hlu, hu⟩ := B.lower_lt_upper s i
    set m := (B.lower s i + B.upper s i) / 2 with hm
    have hmlo : B.lower s i < min m x := lt_min (by linarith) hx0
    have hmhi : max m x < B.upper s i := max_lt (by linarith) hx1
    refine ⟨B.point s '' Set.Icc (min m x) (max m x),
      isPreconnected_Icc.image _ (continuous_chainPoint _ _).continuousOn, ?_, fun q hq =>
        hfree s _ _ (by linarith) (by linarith) (fun k => ?_) q hq,
      ⟨m, ⟨min_le_left _ _, le_max_left _ _⟩, (hmid s i).symm⟩,
      ⟨x, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact B.point_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rcases B.notMem_gap s i k with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
  have hcast : ∀ s (j : Fin (B.num s)), ∃ K : Set E, IsPreconnected K ∧
      K ⊆ edgeSpace (boundary B.face) ∧ (∀ q, onFace q → node q ∉ K) ∧
      mid (B.gap s j.castSucc) ∈ K ∧ B.point s (B.place s j - δ s j) ∈ K := by
    intro s j
    have hd := hδ s j
    have hup : B.upper s j.castSucc = B.place s j := by
      simp only [upper, Fin.val_castSucc]
      rw [dif_neg (by omega)]
    refine hpath s _ _ ?_ (by linarith)
    simp only [lower, Fin.val_castSucc]
    split_ifs with h
    · linarith [(hδ0 s j).1]
    · have hlt : B.place s ⟨j - 1, by omega⟩ < B.place s j :=
        B.place_mono s (by simp only [Fin.lt_def]; omega)
      have := hδplace s j ⟨j - 1, by omega⟩ (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt)
      rw [abs_of_pos (by linarith)] at this
      linarith
  have hsucc : ∀ s (j : Fin (B.num s)), ∃ K : Set E, IsPreconnected K ∧
      K ⊆ edgeSpace (boundary B.face) ∧ (∀ q, onFace q → node q ∉ K) ∧
      mid (B.gap s j.succ) ∈ K ∧ B.point s (B.place s j + δ s j) ∈ K := by
    intro s j
    have hd := hδ s j
    have hlo : B.lower s j.succ = B.place s j := by
      simp only [lower, Fin.val_succ]
      rw [dif_neg (by omega)]
      congr 1
    refine hpath s _ _ (by linarith) ?_
    simp only [upper, Fin.val_succ]
    split_ifs with h
    · linarith [(hδ0 s j).2]
    · have hlt : B.place s j < B.place s ⟨j + 1, by omega⟩ :=
        B.place_mono s (by simp only [Fin.lt_def]; omega)
      have := hδplace s j ⟨j + 1, by omega⟩ (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt)
      rw [abs_of_neg (by linarith)] at this
      linarith
  have hitem : ∀ p, onFace p → ∃ s j a b, p = B.item s j ∧ back p = a ∧ front p = b ∧
      (a = B.point s (B.place s j - δ s j) ∧ b = B.point s (B.place s j + δ s j) ∧
          before p = B.gap s j.castSucc ∧ after p = B.gap s j.succ ∨
        a = B.point s (B.place s j + δ s j) ∧ b = B.point s (B.place s j - δ s j) ∧
          before p = B.gap s j.succ ∧ after p = B.gap s j.castSucc) := by
    intro p hp
    have hex : ∃ x : Σ s, Fin (B.num s), B.item x.1 x.2 = p :=
      let ⟨s, j, e⟩ := (B.onFace_iff p).1 hp; ⟨⟨s, j⟩, e⟩
    obtain ⟨⟨s, j⟩, hx⟩ : ∃ x, x = hex.choose := ⟨_, rfl⟩
    have hp' : B.item s j = p := by
      have := hex.choose_spec
      rw [← hx] at this
      exact this
    refine ⟨s, j, back p, front p, hp'.symm, rfl, rfl, ?_⟩
    simp only [back, front, dif_pos hex]
    generalize hex.choose = y at hx ⊢
    subst hx
    dsimp only
    rcases B.before_after s j with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine .inl ?_
      rw [hp'] at h h'
      rw [if_pos h, if_pos h]
      exact ⟨rfl, rfl, h, h'⟩
    · refine .inr ?_
      rw [hp'] at h h'
      have hne : before p ≠ B.gap s j.castSucc := fun e => by
        have := (B.gap_injective _ _ _ _ (h.symm.trans e)).2
        simp at this
      rw [if_neg hne, if_neg hne]
      exact ⟨rfl, rfl, h, h'⟩
  refine ⟨{
    mid := mid
    back := back
    front := front
    exists_offset := fun p hp => ?_
    node_injective := fun p q hp hq e => ?_
    mid_mem := fun g hg => ?_
    back_segment := fun p hp => ?_
    front_segment := fun p hp => ?_
    segments_inter := fun p hp => ?_
    path_before := fun p hp => ?_
    path_after := fun p hp => ?_
    path_corner := ?_ }⟩
  · obtain ⟨s, j, a, b, rfl, ha, hb, h⟩ := hitem p hp
    exact ⟨s, j, rfl, δ s j, hδ s j, hδnat s j, by rw [ha, hb]; exact h⟩
  · obtain ⟨s, j, rfl⟩ := (B.onFace_iff p).1 hp
    obtain ⟨s', k, rfl⟩ := (B.onFace_iff q).1 hq
    rw [hnode, hnode] at e
    rcases eq_or_ne s s' with rfl | hne
    · rw [(B.place_mono s).injective (B.track_injOn s (hIcc j) (hIcc k) e)]
    · exact absurd e (B.point_place_notMem hne k (hIcc j))
  · obtain ⟨s, i, rfl⟩ := (B.gapOn_iff g).1 hg
    obtain ⟨hl, hlu, hu⟩ := B.lower_lt_upper s i
    rw [hmid]
    refine ⟨B.point_mem ⟨by linarith, by linarith⟩, fun q hq e => ?_⟩
    refine hfree s ((B.lower s i + B.upper s i) / 2) ((B.lower s i + B.upper s i) / 2)
      (by linarith) (by linarith) (fun k => ?_) q hq
      ⟨_, Set.left_mem_Icc.2 le_rfl, e.symm⟩
    rcases B.notMem_gap s i k with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · obtain ⟨s, j, a, b, rfl, rfl, rfl, h | h⟩ := hitem p hp <;> rw [h.1, hnode]
    exacts [hnear s j _ (.inl rfl), hnear s j _ (.inr rfl)]
  · obtain ⟨s, j, a, b, rfl, rfl, rfl, h | h⟩ := hitem p hp <;> rw [h.2.1, hnode]
    exacts [hnear s j _ (.inr rfl), hnear s j _ (.inl rfl)]
  · obtain ⟨s, j, a, b, rfl, rfl, rfl, h | h⟩ := hitem p hp <;> rw [h.1, h.2.1, hnode]
    · exact hsegs s j
    · rw [Set.inter_comm]; exact hsegs s j
  · obtain ⟨s, j, a, b, rfl, rfl, rfl, h | h⟩ := hitem p hp <;> rw [h.1, h.2.2.1]
    exacts [hcast s j, hsucc s j]
  · obtain ⟨s, j, a, b, rfl, rfl, rfl, h | h⟩ := hitem p hp <;> rw [h.2.1, h.2.2.2]
    exacts [hsucc s j, hcast s j]
  · rintro s g z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨hl, hlu, hu⟩ := B.lower_lt_upper s 0
      have hl0 : B.lower s 0 = 0 := by simp [lower]
      refine ⟨B.point s '' Set.Icc 0 ((B.lower s 0 + B.upper s 0) / 2),
        isPreconnected_Icc.image _ (continuous_chainPoint _ _).continuousOn, ?_, fun q hq =>
          hfree s _ _ le_rfl (by linarith) (fun k => ?_) q hq,
        ⟨_, Set.right_mem_Icc.2 (by linarith), (hmid s 0).symm⟩,
        ⟨0, Set.left_mem_Icc.2 (by linarith), chainPoint_zero.trans (B.track_zero s)⟩⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact B.point_mem ⟨hy.1, by linarith [hy.2]⟩
      · rcases B.notMem_gap s 0 k with h | h
        · linarith [(B.place_mem s k).1]
        · exact .inr (by linarith)
    · obtain ⟨hl, hlu, hu⟩ := B.lower_lt_upper s (Fin.last _)
      have hu1 : B.upper s (Fin.last _) = B.trackLen s := by simp [upper]
      refine ⟨B.point s '' Set.Icc ((B.lower s (Fin.last _) + B.upper s (Fin.last _)) / 2)
          (B.trackLen s), isPreconnected_Icc.image _ (continuous_chainPoint _ _).continuousOn,
        ?_, fun q hq => hfree s _ _ (by linarith) le_rfl (fun k => ?_) q hq,
        ⟨_, Set.left_mem_Icc.2 (by linarith), (hmid s _).symm⟩,
        ⟨B.trackLen s, Set.right_mem_Icc.2 (by linarith),
          (chainPoint_natCast le_rfl).trans (B.track_last s)⟩⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact B.point_mem ⟨by linarith [hy.1], hy.2⟩
      · rcases B.notMem_gap s (Fin.last _) k with h | h
        · exact .inl (by linarith)
        · linarith [(B.place_mem s k).2]

include B in
/-- **Chords between the marks give a chart.** -/
theorem nonempty_discChart [Finite ι] [Finite G] {seam : G → G → Prop} {mate : ι → ι}
    {graph : Finset (Finset E)} {node : ι → E}
    (hnode : ∀ s j, node (B.item s j) = B.point s (B.place s j))
    (honFace : ∀ p, onFace (mate p) ↔ onFace p) (hmate : ∀ p, onFace p → mate p ≠ p)
    (honBefore : ∀ p, gapOn (before p) → onFace p) (honAfter : ∀ p, gapOn (after p) → onFace p)
    (hseamOn : ∀ g g', seam g g' → (gapOn g ↔ gapOn g'))
    (hseam : ∀ g g', seam g g' → gapOn g →
      ∃ s s' z, B.IsEndGap s g z ∧ B.IsEndGap s' g' z)
    (hcard : ∀ e ∈ graph, e.card = 2)
    (hinter : ∀ e ∈ graph, ∀ f ∈ graph,
      convexHull ℝ (e : Set E) ∩ convexHull ℝ (f : Set E) ⊆
        convexHull ℝ ((e ∩ f : Finset E) : Set E))
    (hle : ∀ v, (graph.filter (v ∈ ·)).card ≤ 2)
    (hends : ∀ v, (graph.filter (v ∈ ·)).card = 1 ↔ ∃ p, onFace p ∧ node p = v)
    (hspace : ∀ e ∈ graph, convexHull ℝ (e : Set E) ⊆ ⋃ t ∈ B.face, convexHull ℝ (t : Set E))
    (hboundary : ∀ e ∈ graph, ∀ z ∈ convexHull ℝ (e : Set E),
      z ∈ edgeSpace (boundary B.face) → z ∈ e ∧ ∃ p, onFace p ∧ node p = z)
    (hlinked : ∀ p, onFace p →
      Relation.ReflTransGen (EdgeLinked graph) (node p) (node (mate p))) :
    Nonempty (DiscChart before after seam mate onFace gapOn E) := by
  obtain ⟨L⟩ := B.nonempty_landmarks hnode
  refine FaceDrawing.nonempty_discChart
    { L with
      face := B.face
      graph := graph
      node := node
      isEmbedded := B.isEmbedded
      isDisc := B.isDisc
      onFace_mate := honFace
      mate_ne := hmate
      gapOn_before := fun p => ⟨honBefore p, fun hp => ?_⟩
      gapOn_after := fun p => ⟨honAfter p, fun hp => ?_⟩
      gapOn_seam := hseamOn
      graph_card := hcard
      graph_inter := hinter
      graph_le := hle
      graph_ends := hends
      graph_space := hspace
      graph_boundary := hboundary
      linked := hlinked
      path_seam := fun g g' hs hg => ?_ }
  · obtain ⟨s, j, rfl⟩ := (B.onFace_iff p).1 hp
    rcases B.before_after s j with h | h <;> rw [h.1] <;> exact (B.gapOn_iff _).2 ⟨_, _, rfl⟩
  · obtain ⟨s, j, rfl⟩ := (B.onFace_iff p).1 hp
    rcases B.before_after s j with h | h <;> rw [h.2] <;> exact (B.gapOn_iff _).2 ⟨_, _, rfl⟩
  · -- round a corner
    obtain ⟨s, s', z, hsz, hs'z⟩ := hseam g g' hs hg
    obtain ⟨K, hK, hKs, hKn, hgK, hzK⟩ := L.path_corner s g z hsz
    obtain ⟨K', hK', hK's, hK'n, hgK', hzK'⟩ := L.path_corner s' g' z hs'z
    exact ⟨K ∪ K', hK.union z hzK hzK' hK', Set.union_subset hKs hK's,
      fun q hq h => h.elim (hKn q hq) (hK'n q hq), .inl hgK, .inr hgK'⟩

end FaceSides

end Canon.Flyping
