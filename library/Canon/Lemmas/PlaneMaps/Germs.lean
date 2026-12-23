/-
Graphs carried by a homeomorphism of the sphere, by their germs.
-/
import Canon.Lemmas.PlaneMaps.Sphere
import Mathlib.Data.List.Perm.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Isotopic drawings of a connected graph are joined by moves

A homeomorphism of the sphere that carries the germs of the strands and the vertices of one drawing
to those of another carries the edges to the edges.

## Main results

* `CategoryTheory.PivotalCategoryB.CarriesDrawing.carriesGraph`
* `CategoryTheory.PivotalCategoryB.IsotopicDrawings.eqvGen_sphereMove`: isotopic drawings of a
  connected graph with a vertex are joined by moves.
-/

open CategoryTheory MonoidalCategory StringDiagram Set Topology

universe t v u z

namespace CategoryTheory.PivotalCategoryB

/-- The segment in front of a point comes near the point. -/
instance segmentGerm_neBot (u q : ℂ) : (segmentGerm u q).NeBot := by
  have : (𝓝[openSegment ℝ u q] u).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_openSegment]
    exact left_mem_segment ℝ u q
  exact this.map _

theorem segmentGerm_le (u q : ℂ) : segmentGerm u q ≤ 𝓝 (u : OnePoint ℂ) :=
  (Filter.map_mono nhdsWithin_le_nhds).trans (OnePoint.continuous_coe.tendsto u)

/-- The germ of a segment is at one point. -/
theorem eq_coe_of_segmentGerm_le {u q : ℂ} {x : OnePoint ℂ} (hx : segmentGerm u q ≤ 𝓝 x) :
    x = u :=
  tendsto_nhds_unique (f := id) (l := segmentGerm u q) hx (segmentGerm_le u q)

/-- The component of a set is that of its image under an embedding. -/
theorem image_coe_connectedComponentIn {F : Set ℂ} {x : ℂ} (hx : x ∈ F) :
    (↑) '' connectedComponentIn F x = connectedComponentIn ((↑) '' F) (x : OnePoint ℂ) := by
  refine subset_antisymm ?_ fun y hy => ?_
  · exact (isPreconnected_connectedComponentIn.image _
      OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_mono (connectedComponentIn_subset F x))
  · obtain ⟨y, hy', rfl⟩ := connectedComponentIn_subset _ _ hy
    refine mem_image_of_mem _ ?_
    have h1 : ((↑) : ℂ → OnePoint ℂ) '' ((↑) ⁻¹' connectedComponentIn ((↑) '' F) (x : OnePoint ℂ)) =
        connectedComponentIn ((↑) '' F) (x : OnePoint ℂ) :=
      image_preimage_eq_of_subset
        ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
    have h2 : _root_.IsPreconnected
        (((↑) : ℂ → OnePoint ℂ) ⁻¹' connectedComponentIn ((↑) '' F) (x : OnePoint ℂ)) := by
      rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, h1]
      exact isPreconnected_connectedComponentIn
    refine h2.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hx)) ?_ hy
    intro z hz
    exact OnePoint.coe_injective.mem_set_image.1 (connectedComponentIn_subset _ _ hz)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj} {E : Type z}

/-- The segments of a row, in whatever direction. -/
theorem biUnion_rowArrows (a : List (L × Bool)) (f g : ℕ → ℂ) :
    ⋃ s ∈ rowArrows a f g, segment ℝ s.2.1 s.2.2 =
      ⋃ i ∈ Iio a.length, segment ℝ (f i) (g i) := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_Iio]
  constructor
  · rintro ⟨_, ⟨i, ⟨y, _ | _⟩, hi, rfl⟩, hx⟩
    · exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, segment_symm ℝ (g i) (f i) ▸ hx⟩
    · exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, hx⟩
  · rintro ⟨i, hi, hx⟩
    refine ⟨_, ⟨i, a[i], List.getElem?_eq_getElem hi, rfl⟩, ?_⟩
    cases a[i].2
    · exact segment_symm ℝ (g i) (f i) ▸ hx
    · exact hx

section Layer

variable {a b c p q : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K b)
  (x : DrawingPiece obj Empty) (ha : p ++ (pieceDom K x ++ q) = b)
  (hb : p ++ (pieceCod K x ++ q) = c)

/-- The strands of a drawing with one layer more. -/
theorem drawnArrows_comp_layer : drawnArrows K (d ≫ drawingLayer K p x q b c ha hb) =
    drawnArrows K d ∪ rowArrows b (fun i => ⟨i, d.length⟩)
      (fun i => ⟨midPlace p.length (pieceDom K x).length i, d.length + 1 / 2⟩) ∪
    rowArrows c (fun i => ⟨midPlace p.length (pieceCod K x).length i, d.length + 1 / 2⟩)
      (fun i => ⟨i, d.length + 1⟩) :=
  rfl

include ha hb in
/-- The piece of a layer is a vertex or lies on a strand. -/
theorem piece_mem_of_not_isLeft (h : ℕ) (hx : ¬x.isLeft) :
    (⟨p.length, h + 1 / 2⟩ : ℂ) ∈
      (⋃ i ∈ Iio b.length, segment ℝ (⟨i, h⟩ : ℂ)
        ⟨midPlace p.length (pieceDom K x).length i, h + 1 / 2⟩) ∪
      ⋃ i ∈ Iio c.length, segment ℝ
        (⟨midPlace p.length (pieceCod K x).length i, h + 1 / 2⟩ : ℂ) ⟨i, h + 1⟩ := by
  subst ha hb
  obtain v | ⟨y, i, _ | _⟩ | e := x
  · exact absurd rfl hx
  · refine .inr (mem_biUnion (x := p.length) (by simp [pieceCod]) ?_)
    simpa [midPlace, pieceCod] using left_mem_segment ℝ (⟨p.length, h + 1 / 2⟩ : ℂ) _
  · refine .inl (mem_biUnion (x := p.length) (by simp [pieceDom]) ?_)
    simpa [midPlace, pieceDom] using right_mem_segment ℝ _ (⟨p.length, h + 1 / 2⟩ : ℂ)
  · exact e.elim

/-- The figure of a drawing with one layer more. -/
theorem picture_comp_layer : picture K (d ≫ drawingLayer K p x q b c ha hb) = picture K d ∪
    ({(⟨p.length, d.length + 1 / 2⟩ : ℂ)} ∪
      (⋃ i ∈ Iio b.length, segment ℝ (⟨i, d.length⟩ : ℂ)
        ⟨midPlace p.length (pieceDom K x).length i, d.length + 1 / 2⟩) ∪
      ⋃ i ∈ Iio c.length, segment ℝ
        (⟨midPlace p.length (pieceCod K x).length i, d.length + 1 / 2⟩ : ℂ) ⟨i, d.length + 1⟩) :=
  rfl

/-- The figure of a drawing with one layer more consists of its strands and its vertices. -/
theorem picture_eq_union_layer
    (ih : picture K d = (⋃ s ∈ drawnArrows K d, segment ℝ s.2.1 s.2.2) ∪ vertexPoints K d) :
    picture K (d ≫ drawingLayer K p x q b c ha hb) =
      (⋃ s ∈ drawnArrows K (d ≫ drawingLayer K p x q b c ha hb), segment ℝ s.2.1 s.2.2) ∪
        vertexPoints K (d ≫ drawingLayer K p x q b c ha hb) := by
  have h3 := piece_mem_of_not_isLeft x ha hb d.length
  rw [picture_comp_layer, drawnArrows_comp_layer, vertexPoints_comp_layer, biUnion_union,
    biUnion_union, biUnion_rowArrows, biUnion_rowArrows, ih]
  generalize (⋃ i ∈ Iio b.length, segment ℝ (⟨i, d.length⟩ : ℂ)
    ⟨midPlace p.length (pieceDom K x).length i, d.length + 1 / 2⟩) = S at h3 ⊢
  generalize (⋃ i ∈ Iio c.length, segment ℝ
    (⟨midPlace p.length (pieceCod K x).length i, d.length + 1 / 2⟩ : ℂ)
      ⟨i, d.length + 1⟩) = S' at h3 ⊢
  ext z
  simp only [mem_union, mem_singleton_iff, mem_ofPred_eq] at h3 ⊢
  constructor
  · rintro ((h | h) | (rfl | h) | h)
    · exact .inl (.inl (.inl h))
    · exact .inr (.inl h)
    · by_cases hx : x.isLeft
      · exact .inr (.inr ⟨hx, rfl⟩)
      · exact .inl ((h3 hx).imp .inr id)
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
  · rintro (((h | h) | h) | h | ⟨-, rfl⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr h)
    · exact .inl (.inr h)
    · exact .inr (.inl (.inl rfl))

end Layer

/-- The figure of a drawing consists of its strands and its vertices. -/
theorem picture_eq_union {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    picture K d = (⋃ s ∈ drawnArrows K d, segment ℝ s.2.1 s.2.2) ∪ vertexPoints K d
  | _, .nil => by simp [picture, drawnArrows, vertexPoints]
  | _, .cons d ⟨(_, x, _), ha, hb⟩ => picture_eq_union_layer d x ha hb (picture_eq_union d)

/-- The figure of a drawing is compact. -/
theorem isCompact_picture {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    IsCompact (picture K d)
  | _, .nil => isCompact_empty
  | _, .cons d _ => by
    refine (isCompact_picture d).union ((isCompact_singleton.union ?_).union ?_) <;>
      refine (finite_Iio _).isCompact_biUnion fun i _ => ?_ <;>
        exact segment_eq_image ℝ (_ : ℂ) _ ▸ isCompact_Icc.image (by fun_prop)

theorem ne_of_mem_rowArrows {a : List (L × Bool)} {f g : ℕ → ℂ} (h : ∀ i, f i ≠ g i)
    {s : L × ℂ × ℂ} (hs : s ∈ rowArrows a f g) : s.2.1 ≠ s.2.2 := by
  obtain ⟨i, ⟨y, _ | _⟩, -, rfl⟩ := hs
  · exact (h i).symm
  · exact h i

/-- The strands of a layer have two ends. -/
theorem ne_of_mem_drawnArrows {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {s : L × ℂ × ℂ},
    s ∈ drawnArrows K d → s.2.1 ≠ s.2.2
  | _, .nil, _, hs => absurd hs (notMem_empty _)
  | _, .cons d _, _, hs => by
    rcases hs with (hs | hs) | hs
    · exact ne_of_mem_drawnArrows d hs
    · exact ne_of_mem_rowArrows (fun i h => by simpa using congrArg Complex.im h) hs
    · refine ne_of_mem_rowArrows (fun i h => ?_) hs
      have := congrArg Complex.im h
      norm_num at this

/-- The places of the vertices on the sphere. -/
theorem map_fst_drawnStars {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {x : OnePoint ℂ},
    x ∈ (drawnStars K d).map _root_.Prod.fst ↔ x ∈ (↑) '' vertexPoints K d
  | _, .nil, _ => by simp [drawnStars, vertexPoints]
  | _, .cons d ⟨(p, .inl v, _), _⟩, x => by
    simp only [drawnStars, vertexPoints, List.map_append, List.mem_append, map_fst_drawnStars d,
      image_union, mem_union]
    refine or_congr Iff.rfl ?_
    simp
  | _, .cons d ⟨(_, .inr _, _), _⟩, x => by
    simp [drawnStars, vertexPoints, map_fst_drawnStars d]

/-- The points of the strands but their ends are those with a part of the strand in front. -/
theorem exists_strandGerms_iff (D : drawingRow K [] ⟶ drawingRow K []) {x : OnePoint ℂ} :
    (∃ s ∈ strandGerms K D, s.2 ≤ 𝓝 x) ↔
      x ∈ (↑) '' ⋃ s ∈ drawnArrows K D, segment ℝ s.2.1 s.2.2 \ {s.2.2} := by
  constructor
  · rintro ⟨_, ⟨s, hs, u, hu, hne, rfl⟩, hx⟩
    exact ⟨u, mem_biUnion hs ⟨hu, hne⟩, (eq_coe_of_segmentGerm_le hx).symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs, hu, hne⟩ := mem_iUnion₂.1 hu
    exact ⟨_, ⟨s, hs, u, hu, hne, rfl⟩, segmentGerm_le _ _⟩

/-- The places of the vertices on the sphere. -/
theorem fst_image_vertexStars [PivotalCategoryB C] (D : drawingRow K [] ⟶ drawingRow K []) :
    _root_.Prod.fst '' vertexStars K D = (↑) '' vertexPoints K D := by
  ext x
  rw [← map_fst_drawnStars, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, n, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, 0, rfl⟩, rfl⟩

/-- The figure on the sphere, by the germs of the strands and the vertices. -/
theorem coe_image_picture [PivotalCategoryB C] (D : drawingRow K [] ⟶ drawingRow K []) :
    (↑) '' picture K D = closure {x : OnePoint ℂ | ∃ s ∈ strandGerms K D, s.2 ≤ 𝓝 x} ∪
      _root_.Prod.fst '' vertexStars K D := by
  have h1 : {x : OnePoint ℂ | ∃ s ∈ strandGerms K D, s.2 ≤ 𝓝 x} =
      (↑) '' ⋃ s ∈ drawnArrows K D, segment ℝ s.2.1 s.2.2 \ {s.2.2} :=
    Set.ext fun x => exists_strandGerms_iff D
  have h2 : picture K D = (⋃ s ∈ drawnArrows K D, segment ℝ s.2.1 s.2.2) ∪ vertexPoints K D :=
    picture_eq_union D
  rw [h1, fst_image_vertexStars]
  refine subset_antisymm ?_ (union_subset ?_ (image_mono (h2 ▸ subset_union_right)))
  · rw [h2, image_union]
    refine union_subset_union_left _ (Subset.trans (image_mono ?_)
      (image_closure_subset_closure_image OnePoint.continuous_coe))
    refine iUnion₂_subset fun s hs => ?_
    rw [← closure_openSegment]
    refine closure_mono fun x hx => mem_biUnion hs ⟨openSegment_subset_segment ℝ _ _ hx, ?_⟩
    rintro rfl
    exact ne_of_mem_drawnArrows D hs (right_mem_openSegment_iff.1 hx)
  · have h3 := isCompact_picture (K := K) D
    refine closure_minimal (image_mono ?_) (OnePoint.isClosed_image_coe.2 ⟨h3.isClosed, h3⟩)
    rw [h2]
    exact (iUnion₂_mono fun _ _ => sdiff_subset).trans subset_union_left

section Carries

variable [PivotalCategoryB C] {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
  {D D' : drawingRow K [] ⟶ drawingRow K []}

/-- The places of the vertices are carried to the places of the vertices. -/
theorem CarriesDrawing.image_vertexPoints (h : CarriesDrawing K φ D D') :
    φ '' ((↑) '' vertexPoints K D) = (↑) '' vertexPoints K D' := by
  rw [← fst_image_vertexStars, ← fst_image_vertexStars, ← h.2, image_image, image_image]
  rfl

/-- The figure is carried to the figure. -/
theorem CarriesDrawing.image_picture (h : CarriesDrawing K φ D D') :
    φ '' ((↑) '' picture K D) = (↑) '' picture K D' := by
  rw [coe_image_picture, coe_image_picture, image_union, φ.image_closure, fst_image_vertexStars,
    fst_image_vertexStars, h.image_vertexPoints]
  congr 2
  ext x
  constructor
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    exact ⟨_, h.1 ▸ mem_image_of_mem _ hs, φ.map_nhds_eq x ▸ Filter.map_mono hx⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨s, hs', rfl⟩ := h.1.symm ▸ hs
    refine ⟨φ.symm x, ⟨s, hs', (Filter.map_le_map_iff φ.injective).1 ?_⟩, φ.apply_symm_apply x⟩
    rw [φ.map_nhds_eq, φ.apply_symm_apply]
    exact hx

/-- The figure less the vertices is carried to the figure less the vertices. -/
theorem CarriesDrawing.image_diff (h : CarriesDrawing K φ D D') :
    φ '' ((↑) '' (picture K D \ vertexPoints K D)) =
      (↑) '' (picture K D' \ vertexPoints K D') := by
  rw [image_sdiff OnePoint.coe_injective, image_sdiff φ.injective, h.image_picture,
    h.image_vertexPoints, image_sdiff OnePoint.coe_injective]

/-- An edge is carried to an edge. -/
theorem CarriesDrawing.exists_image_edgeAt (h : CarriesDrawing K φ D D') {x : ℂ}
    (hx : x ∈ picture K D \ vertexPoints K D) :
    ∃ y ∈ picture K D' \ vertexPoints K D', φ '' edgeAt K D x = edgeAt K D' y := by
  obtain ⟨y, hy, e⟩ : φ x ∈ (↑) '' (picture K D' \ vertexPoints K D') :=
    h.image_diff ▸ mem_image_of_mem _ (mem_image_of_mem _ hx)
  refine ⟨y, hy, ?_⟩
  rw [edgeAt, edgeAt, image_coe_connectedComponentIn hx, image_coe_connectedComponentIn hy,
    φ.image_connectedComponentIn (mem_image_of_mem _ hx), h.image_diff, e]

omit [PivotalCategoryB C] in
/-- Two edges that meet are one edge. -/
theorem edgeAt_eq_of_mem {x y : ℂ} {z : OnePoint ℂ} (hx : z ∈ edgeAt K D x)
    (hy : z ∈ edgeAt K D y) : edgeAt K D x = edgeAt K D y := by
  obtain ⟨z, hx, rfl⟩ := hx
  obtain ⟨w, hy, e⟩ := hy
  obtain rfl := OnePoint.coe_injective e
  rw [edgeAt, edgeAt, connectedComponentIn_eq hx, connectedComponentIn_eq hy]

end Carries

/-- A vertex of a drawing, at the point `q`, whose strands come to the next row at the points of
`r`. -/
structure IsStarAt (d : Set ℂ) (name : ℂ → E) (v : NamedVertex obj E)
    (s : OnePoint ℂ × (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) ×
      List (Filter (OnePoint ℂ))) (q : ℂ) (r : List ℂ) : Prop where
  /-- The place. -/
  fst_eq : s.1 = q
  /-- The vector. -/
  mk_eq : (⟨v.1.map _root_.Prod.fst, v.2⟩ :
    Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = s.2.1
  /-- The names. -/
  map_snd : v.1.map _root_.Prod.snd = r.map name
  /-- The germs. -/
  germs : s.2.2 = r.map (segmentGerm q)
  /-- The strands. -/
  subset : ∀ e ∈ r, insert e (openSegment ℝ q e) ⊆ d

/-- The strands at a vertex lie on the figure, off the vertices. -/
theorem mem_of_mem_vertex_strand {a c : Drawings K} {b : Drawings K} (d : a ⟶ b)
    (l : (show Rows (pieceDom K) (pieceCod K) from b) ⟶ c) {j : ℕ}
    (hj : j < (pieceCod K l.1.2.1).length) {x : ℂ}
    (hx : x ∈ insert (⟨l.1.1.length + j, d.length + 1⟩ : ℂ)
      (openSegment ℝ (⟨l.1.1.length, d.length + 1 / 2⟩ : ℂ) ⟨l.1.1.length + j, d.length + 1⟩)) :
    x ∈ picture K (show a ⟶ c from Quiver.Path.cons d l) \
        vertexPoints K (show a ⟶ c from Quiver.Path.cons d l) ∧
      x.im ≤ (Quiver.Path.cons d l).length := by
  have hne : (⟨l.1.1.length, d.length + 1 / 2⟩ : ℂ) ≠ ⟨l.1.1.length + j, d.length + 1⟩ := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have h1 : x ∈ segment ℝ (⟨l.1.1.length, d.length + 1 / 2⟩ : ℂ) ⟨l.1.1.length + j, d.length + 1⟩ :=
    hx.elim (fun h => h ▸ right_mem_segment ℝ _ _) fun h => openSegment_subset_segment ℝ _ _ h
  have hq : x ≠ ⟨l.1.1.length, d.length + 1 / 2⟩ := by
    rintro rfl
    exact hx.elim hne fun h => hne (left_mem_openSegment_iff.1 h)
  have hc : l.1.1.length + j < List.length c := by
    have h2 := congrArg List.length l.2.2
    simp only [List.length_append] at h2
    omega
  have hm : midPlace l.1.1.length (pieceCod K l.1.2.1).length (l.1.1.length + j) =
      l.1.1.length := by simp [midPlace, hj]
  have h2 : x ∈ segment ℝ
      (⟨midPlace l.1.1.length (pieceCod K l.1.2.1).length (l.1.1.length + j), d.length + 1 / 2⟩ : ℂ)
        ⟨(l.1.1.length + j : ℕ), d.length + 1⟩ := by
    rw [hm]
    push_cast
    exact h1
  obtain ⟨s, hs, rfl⟩ := mem_upper_iff.1 h2
  have hs1 : s ≠ 1 := by
    rintro rfl
    refine hq (Complex.ext (by simp [hm]) ?_)
    simp only
    ring
  have hs2 : s < 1 := lt_of_le_of_ne hs.2 hs1
  have hl : ((Quiver.Path.cons d l).length : ℝ) = d.length + 1 := Nat.cast_succ _
  refine ⟨⟨.inr (.inr (mem_biUnion hc h2)), fun hv => ?_⟩, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := exists_im_of_mem_vertexPoints _ hv
    have h3 : (k : ℝ) ≤ d.length := by exact_mod_cast Nat.lt_succ_iff.1 hk
    simp only at hk'
    linarith
  · rw [hl]
    simp only
    linarith [hs.1]

/-- The vertices of a drawing with names are its vertices with germs. -/
theorem forall₂_drawnVertices_drawnStars (name : ℂ → E) {a : Drawings K} : ∀ {b : Drawings K}
    (d : a ⟶ b), List.Forall₂ (fun v s => ∃ q r, IsStarAt
      {x | x ∈ picture K d \ vertexPoints K d ∧ x.im ≤ d.length} name v s q r)
        (drawnVertices K name d) (drawnStars K d)
  | _, .nil => .nil
  | _, .cons d ⟨(p, .inl v, q), ha, hb⟩ => by
    refine List.rel_append ((forall₂_drawnVertices_drawnStars name d).imp ?_) (.cons ?_ .nil)
    · rintro w s ⟨q, r, h⟩
      exact ⟨q, r, h.1, h.2, h.3, h.4, fun e he x hx => mem_cons_of_mem (h.5 e he hx)⟩
    · refine ⟨⟨p.length, d.length + 1 / 2⟩, v.1.mapIdx fun j _ => ⟨p.length + j, d.length + 1⟩, rfl,
        mk_comp_eqToHom (map_fst_mapIdx _ _) _ _, ?_, ?_, fun e he x hx => ?_⟩
      · exact List.ext_getElem (by simp) fun i h1 h2 => by simp
      · exact List.ext_getElem (by simp) fun i h1 h2 => by simp
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        rw [List.getElem_mapIdx] at hx
        exact mem_of_mem_vertex_strand d ⟨(p, .inl v, q), ha, hb⟩
          (by simpa [pieceCod] using hj) hx
  | _, .cons d ⟨(_, .inr _, _), _⟩ => by
    refine (forall₂_drawnVertices_drawnStars name d).imp ?_
    rintro w s ⟨q, r, h⟩
    exact ⟨q, r, h.1, h.2, h.3, h.4, fun e he x hx => mem_cons_of_mem (h.5 e he hx)⟩

/-- The edge of a drawing to which a germ belongs. -/
def edgeOf (D : drawingRow K [] ⟶ drawingRow K []) (F : Filter (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  {z | ∃ x, edgeAt K D x ∈ F ∧ z ∈ edgeAt K D x}

theorem edgeOf_eq {D : drawingRow K [] ⟶ drawingRow K []} {F : Filter (OnePoint ℂ)} [F.NeBot]
    {x : ℂ} (hx : edgeAt K D x ∈ F) : edgeOf D F = edgeAt K D x := by
  refine subset_antisymm ?_ fun z hz => ⟨x, hx, hz⟩
  rintro z ⟨y, hy, hz⟩
  obtain ⟨w, hw, hw'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hx hy)
  rwa [edgeAt_eq_of_mem hw hw']

/-- The germ at the beginning of an edge belongs to it. -/
theorem edgeAt_mem_segmentGerm {D : drawingRow K [] ⟶ drawingRow K []} {q e : ℂ}
    (h : insert e (openSegment ℝ q e) ⊆ picture K D \ vertexPoints K D) :
    edgeAt K D e ∈ segmentGerm q e := by
  have h1 : _root_.IsPreconnected (insert e (openSegment ℝ q e)) :=
    (convex_openSegment q e).isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset (closure_openSegment (𝕜 := ℝ) q e ▸ right_mem_segment ℝ q e) subset_closure)
  exact Filter.mem_of_superset (Filter.image_mem_map self_mem_nhdsWithin) (image_mono
    ((subset_insert _ _).trans (h1.subset_connectedComponentIn (mem_insert _ _) h)))

/-- A vertex with names for its edges is one with germs, a name belonging to each germ. -/
def IsNamedBy (g : Filter (OnePoint ℂ) → E) (v : NamedVertex obj E)
    (s : (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) × List (Filter (OnePoint ℂ))) :
    Prop :=
  (⟨v.1.map _root_.Prod.fst, v.2⟩ :
    Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = s.1 ∧
      v.1.map _root_.Prod.snd = s.2.map g

theorem IsNamedBy.unique {g : Filter (OnePoint ℂ) → E} {v v' : NamedVertex obj E}
    {s : (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) × List (Filter (OnePoint ℂ))}
    (h : IsNamedBy g v s) (h' : IsNamedBy g v' s) : v = v' := by
  obtain ⟨n, χ⟩ := v
  obtain ⟨n', χ'⟩ := v'
  have h1 := h.1.trans h'.1.symm
  have h2 := h.2.trans h'.2.symm
  obtain rfl : n = n' := by
    rw [← List.zip_unzip n, ← List.zip_unzip n']
    simp only [List.unzip_fst, List.unzip_snd]
    rw [h2, show n.map _root_.Prod.fst = n'.map _root_.Prod.fst from congrArg Sigma.fst h1]
  exact Sigma.ext rfl (Sigma.mk.inj h1).2

theorem IsNamedBy.turn [PivotalCategoryB C] {g : Filter (OnePoint ℂ) → E} {v : NamedVertex obj E}
    {s : (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) × List (Filter (OnePoint ℂ))}
    (h : IsNamedBy g v s) :
    IsNamedBy g (NamedVertex.turn K v) (turnStar K s.1, s.2.rotate 1) := by
  obtain ⟨n, χ⟩ := v
  obtain ⟨_, F⟩ := s
  obtain ⟨rfl, h2⟩ := h
  cases n with
  | nil =>
    obtain rfl : F = [] := by simpa using h2.symm
    exact ⟨rfl, rfl⟩
  | cons a n =>
    obtain ⟨f, F, rfl⟩ : ∃ f F', F = f :: F' := by
      cases F
      · simp at h2
      · exact ⟨_, _, rfl⟩
    obtain ⟨h3, h4⟩ := List.cons.inj h2
    refine ⟨mk_comp_eqToHom List.map_append _ _, ?_⟩
    simp [NamedVertex.turn, h3, h4]

/-- The vertices of a drawing are at different places. -/
theorem nodup_map_fst_drawnStars {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    ((drawnStars K d).map _root_.Prod.fst).Nodup
  | _, .nil => List.nodup_nil
  | _, .cons d ⟨(p, .inl v, _), _⟩ => by
    simp only [drawnStars, List.map_append]
    refine (nodup_map_fst_drawnStars d).append (List.nodup_singleton _) fun y hy hy' => ?_
    obtain ⟨x, hx, rfl⟩ := (map_fst_drawnStars d).1 hy
    obtain rfl := OnePoint.coe_injective (List.mem_singleton.1 hy')
    obtain ⟨k, hk, hk'⟩ := exists_im_of_mem_vertexPoints d hx
    have h1 : (d.length : ℝ) = k := by
      simp only at hk'
      linarith
    exact hk.ne' (by exact_mod_cast h1)
  | _, .cons d ⟨(_, .inr _, _), _⟩ => nodup_map_fst_drawnStars d

/-- Two lists whose entries correspond at their places correspond in some order. -/
theorem exists_perm_forall₂ {α β γ : Type*} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {S' : List β} : ∀ {S : List α}, (S.map f).Nodup → (S'.map g).Nodup →
      (∀ s' ∈ S', ∃ s ∈ S, R s s' ∧ f s = g s') → (∀ s ∈ S, f s ∈ S'.map g) →
        ∃ W, S.Perm W ∧ List.Forall₂ R W S' := by
  induction S' with
  | nil =>
    rintro S - - - h
    obtain rfl : S = [] := List.eq_nil_iff_forall_not_mem.2 fun s hs => by simpa using h s hs
    exact ⟨[], .nil, .nil⟩
  | cons b S' ih =>
    intro S hS hS' h h'
    obtain ⟨s, hs, hR, hsb⟩ := h b List.mem_cons_self
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hs
    have hp : (A ++ s :: B).Perm (s :: (A ++ B)) := List.perm_middle
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 ((hp.map f).nodup_iff.1 hS)
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 hS'
    have h5 : ∀ s' ∈ S', ∃ s ∈ A ++ B, R s s' ∧ f s = g s' := by
      intro s' hs'
      obtain ⟨t, ht, hR', e⟩ := h s' (List.mem_cons_of_mem _ hs')
      refine ⟨t, (List.mem_cons.1 (hp.mem_iff.1 ht)).resolve_left ?_, hR', e⟩
      rintro rfl
      exact h3 (hsb ▸ e ▸ List.mem_map_of_mem hs')
    obtain ⟨W, hW, hW'⟩ := ih h2 h4 h5 fun t ht =>
      (List.mem_cons.1 (h' t (hp.mem_iff.2 (List.mem_cons_of_mem _ ht)))).resolve_left fun e =>
        h1 (hsb.trans e.symm ▸ List.mem_map_of_mem ht)
    exact ⟨s :: W, hp.trans (hW.cons s), .cons hR hW'⟩

theorem forall₂_of_forall₂ {α β γ δ : Type*} {A : α → β → Prop} {B : β → γ → Prop}
    {A' : δ → γ → Prop} {R : α → δ → Prop} (h : ∀ a b c d, A a b → B b c → A' d c → R a d) :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ} {l₄ : List δ}, List.Forall₂ A l₁ l₂ →
      List.Forall₂ B l₂ l₃ → List.Forall₂ A' l₄ l₃ → List.Forall₂ R l₁ l₄
  | _, _, _, _, .nil, .nil, .nil => .nil
  | _, _, _, _, .cons ha h₁, .cons hb h₂, .cons hc h₃ =>
    .cons (h _ _ _ _ ha hb hc) (forall₂_of_forall₂ h h₁ h₂ h₃)

section Carries

variable [PivotalCategoryB C] {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
  {D D' : drawingRow K [] ⟶ drawingRow K []}

/-- The vertices of the two drawings correspond. -/
theorem CarriesDrawing.exists_perm_drawnStars (h : CarriesDrawing K φ D D') :
    ∃ W, ((drawnStars K D).map (_root_.Prod.map φ
        (_root_.Prod.map id (List.map (Filter.map φ))))).Perm W ∧
      List.Forall₂ (fun s s' => ∃ n : ℕ, s'.2 = ((turnStar K)^[n] s.2.1, s.2.2.rotate n)) W
        (drawnStars K D') := by
  refine exists_perm_forall₂ (f := _root_.Prod.fst) (g := _root_.Prod.fst) ?_
    (nodup_map_fst_drawnStars D') ?_ ?_
  · have := (nodup_map_fst_drawnStars (K := K) D).map φ.injective
    rwa [List.map_map] at this ⊢
  · intro s' hs'
    have h1 : s' ∈ vertexStars K D' := ⟨s', hs', 0, by simp⟩
    rw [← h.2] at h1
    obtain ⟨_, ⟨s, hs, n, rfl⟩, e⟩ := h1
    refine ⟨_, List.mem_map_of_mem hs, ⟨n, ?_⟩, (congrArg _root_.Prod.fst e :)⟩
    rw [← e]
    simp [List.map_rotate]
  · intro s hs
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    rw [map_fst_drawnStars, ← h.image_vertexPoints]
    exact mem_image_of_mem _ ((map_fst_drawnStars D).1 (List.mem_map_of_mem hs'))

omit [PivotalCategoryB C] in
/-- The vertices with names for their edges are those with germs. -/
theorem forall₂_isNamedBy {name : ℂ → E} {g : Filter (OnePoint ℂ) → E}
    (h : ∀ q e, insert e (openSegment ℝ q e) ⊆ picture K D \ vertexPoints K D →
      name e = g (segmentGerm q e)) :
    List.Forall₂ (fun v s => IsNamedBy g v s.2) (drawnVertices K name D) (drawnStars K D) := by
  refine (forall₂_drawnVertices_drawnStars name D).imp ?_
  rintro v s ⟨q, r, -, h1, h2, h3, h4⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [h3, List.map_map]
  exact List.map_congr_left fun e he => h q e fun x hx => (h4 e he hx).1

/-- A vertex with names and the same vertex read from another first end. -/
theorem eqvGen_turn_of_isNamedBy {g : Filter (OnePoint ℂ) → E} {v v' : NamedVertex obj E}
    {s : (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) × List (Filter (OnePoint ℂ))}
    (n : ℕ) (h : IsNamedBy g v s)
    (h' : IsNamedBy g v' ((turnStar K)^[n] s.1, s.2.rotate n)) :
    Relation.EqvGen (fun v v' => v' = NamedVertex.turn K v) v v' := by
  induction n generalizing v s with
  | zero =>
    obtain rfl := h.unique (by simpa using h')
    exact .refl _
  | succ n ih =>
    refine .trans _ (NamedVertex.turn K v) _ (.rel _ _ rfl) (ih h.turn ?_)
    rwa [Function.iterate_succ_apply, Nat.add_comm, ← List.rotate_rotate] at h'

/-- **A homeomorphism that carries the germs and the vertices carries the graph.** -/
theorem CarriesDrawing.carriesGraph (h : CarriesDrawing K φ D D') : CarriesGraph K φ D D' where
  image_picture := h.image_picture
  sameVertices := by
    have h1 : List.Forall₂ (fun v s => IsNamedBy (edgeOf D') v s.2)
        (drawnVertices K (fun x => φ '' edgeAt K D x) D) ((drawnStars K D).map (_root_.Prod.map φ
          (_root_.Prod.map id (List.map (Filter.map φ))))) := by
      rw [List.forall₂_map_right_iff]
      refine (forall₂_isNamedBy (g := fun F => edgeOf D' (F.map φ)) fun q e he => ?_).imp
        fun v s hs => ⟨hs.1, hs.2.trans (by simp)⟩
      obtain ⟨y, -, hy⟩ := h.exists_image_edgeAt (he (mem_insert _ _))
      rw [edgeOf_eq (hy ▸ Filter.image_mem_map (edgeAt_mem_segmentGerm he)), hy]
    have h2 : List.Forall₂ (fun v s => IsNamedBy (edgeOf D') v s.2)
        (drawnVertices K (edgeAt K D') D') (drawnStars K D') :=
      forall₂_isNamedBy fun q e he => (edgeOf_eq (edgeAt_mem_segmentGerm he)).symm
    obtain ⟨W, hW, hW'⟩ := h.exists_perm_drawnStars
    obtain ⟨V, hV, hV'⟩ := List.perm_comp_forall₂ hW.symm h1.flip
    refine ⟨V, hV'.symm, ?_⟩
    refine forall₂_of_forall₂ (fun v s s' v' hv => ?_) hV.flip hW' h2
    rintro ⟨n, hn⟩ hv'
    exact eqvGen_turn_of_isNamedBy n hv (hn ▸ hv')

/-- **Isotopic drawings of a connected graph with a vertex are joined by moves.** -/
theorem IsotopicDrawings.eqvGen_sphereMove (h : IsotopicDrawings K D D')
    (hc : _root_.IsPreconnected (picture K D)) (hv : (vertexPoints K D).Nonempty) :
    Relation.EqvGen (SphereMove K) D D' := by
  obtain ⟨φ, -, h⟩ := h
  exact eqvGen_sphereMove_of_carriesGraph h.carriesGraph hc hv

end Carries

end CategoryTheory.PivotalCategoryB
