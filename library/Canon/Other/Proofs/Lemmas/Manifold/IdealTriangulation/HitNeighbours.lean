import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces

/-!
# The pieces on the two sides of a hit

Every time of a transverse path lies in or next to a piece, two pieces are equal or do not overlap,
and at a hit on the side `k` of a face one of the two adjacent pieces runs in that face.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

private abbrev E := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {T : IdealTriangulation S} {γ : ℝ → S.carrier} {u v : ℝ}
  {f : Fin T.numFaces} {z : ℝ → E}

/-- An inner point of a marked path differs from all other points of it. -/
lemma IsMarkedPath.apply_ne (hγ : IsMarkedPath γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hne : s ≠ t) : γ s ≠ γ t := fun e => by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
  exacts [hγ.notMem_marked t ht (e ▸ hγ.zero_mem), hγ.notMem_marked t ht (e ▸ hγ.one_mem),
    hne (hγ.injOn hs' ht e)]

/-- No point of a closed side is inside the triangle. -/
lemma sidePath_notMem_interior (k : Fin 3) (r : ℝ) : sidePath k r ∉ stdTriangleInterior := fun h =>
  by
  have := mem_stdTriangleInterior_iff_coord.1 h (k + 2)
  rw [stdTriangleCoord_sidePath, if_neg ((show ∀ j : Fin 3, j + 2 ≠ j by decide) k),
    if_neg ((show ∀ j : Fin 3, j + 2 ≠ j + 1 by decide) k)] at this
  exact lt_irrefl _ this

/-- A piece ends outside the open triangle only at a hit or at an end of the path. -/
lemma IsFacePiece.end_eq_or_mem (h : T.IsFacePiece γ f u v z) (hγ : IsMarkedPath γ) {e : ℝ}
    (he : e ∈ Icc u v) (hn : z e ∉ stdTriangleInterior) :
    e = 0 ∨ e = 1 ∨ e ∈ T.edgeHits γ := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (Icc_subset_Icc h.nonneg h.le_one he) with h' | h' | he'
  · exact .inl h'
  · exact .inr (.inl h')
  · rcases mem_stdTriangle_cases (h.mem_stdTriangle he) with hi | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd hi hn
    · exact .inr (.inr ⟨he', T.side f k, h.face_eq e he ▸ (T.face_side f k).mapsTo hk⟩)
    · exact (hγ.notMem_marked e he' (h.face_eq e he ▸ hk ▸ T.face_vertex_mem_marked f k)).elim

/-- The left end of a piece on the boundary of the triangle is the start of the path or a hit. -/
lemma IsFacePiece.left_eq_or_mem (h : T.IsFacePiece γ f u v z) (hγ : IsMarkedPath γ)
    (hn : z u ∉ stdTriangleInterior) : u = 0 ∨ u ∈ T.edgeHits γ :=
  (h.end_eq_or_mem hγ (left_mem_Icc.2 h.lt.le) hn).imp_right
    (Or.resolve_left · (h.lt.trans_le h.le_one).ne)

/-- The right end of a piece on the boundary of the triangle is the end of the path or a hit. -/
lemma IsFacePiece.right_eq_or_mem (h : T.IsFacePiece γ f u v z) (hγ : IsMarkedPath γ)
    (hn : z v ∉ stdTriangleInterior) : v = 1 ∨ v ∈ T.edgeHits γ :=
  (h.end_eq_or_mem hγ (right_mem_Icc.2 h.lt.le) hn).elim
    (fun h' => absurd h' (h.nonneg.trans_lt h.lt).ne') id

/-- Two pieces which end at hits or at the ends of the path are equal or do not overlap. -/
lemma IsFacePiece.eq_of_overlap {g : Fin T.numFaces} {u' v' : ℝ} {z' : ℝ → E}
    (h : T.IsFacePiece γ f u v z) (h' : T.IsFacePiece γ g u' v' z')
    (hu : u = 0 ∨ u ∈ T.edgeHits γ) (hv : v = 1 ∨ v ∈ T.edgeHits γ)
    (hu' : u' = 0 ∨ u' ∈ T.edgeHits γ) (hv' : v' = 1 ∨ v' ∈ T.edgeHits γ) {s : ℝ}
    (hs : s ∈ Ioo u v) (hs' : s ∈ Ioo u' v') : u = u' ∧ v = v' := by
  constructor
  · rcases lt_trichotomy u u' with hlt | he | hgt
    · rcases hu' with e | e
      · linarith [h.nonneg]
      · exact absurd e (h.notMem_edgeHits ⟨hlt, hs'.1.trans hs.2⟩)
    · exact he
    · rcases hu with e | e
      · linarith [h'.nonneg]
      · exact absurd e (h'.notMem_edgeHits ⟨hgt, hs.1.trans hs'.2⟩)
  · rcases lt_trichotomy v v' with hlt | he | hgt
    · rcases hv with e | e
      · linarith [h'.le_one]
      · exact absurd e (h'.notMem_edgeHits ⟨hs'.1.trans hs.2, hlt⟩)
    · exact he
    · rcases hv' with e | e
      · linarith [h.le_one]
      · exact absurd e (h.notMem_edgeHits ⟨hs.1.trans hs'.2, hgt⟩)

/-- Before every time after the start there is a last hit or the start. -/
lemma IsTransverse.exists_hit_lt (htr : T.IsTransverse γ) {t : ℝ} (ht : 0 < t) :
    ∃ u, 0 ≤ u ∧ u < t ∧ (u = 0 ∨ u ∈ T.edgeHits γ) ∧ ∀ s ∈ Ioo u t, s ∉ T.edgeHits γ := by
  obtain ⟨u, hu, hmax⟩ := exists_max_image (insert 0 (T.edgeHits γ ∩ Iio t)) id
    ((htr.1.inter_of_left _).insert 0) (insert_nonempty _ _)
  refine ⟨u, hmax 0 (mem_insert _ _), ?_, ?_, fun s hs hsH =>
    hs.1.not_ge (hmax s (.inr ⟨hsH, hs.2⟩))⟩ <;> rcases hu with rfl | ⟨hu, hut⟩
  exacts [ht, hut, .inl rfl, .inr hu]

/-- After every time before the end there is a next hit or the end. -/
lemma IsTransverse.exists_hit_gt (htr : T.IsTransverse γ) {t : ℝ} (ht : t < 1) :
    ∃ v, t < v ∧ v ≤ 1 ∧ (v = 1 ∨ v ∈ T.edgeHits γ) ∧ ∀ s ∈ Ioo t v, s ∉ T.edgeHits γ := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (insert 1 (T.edgeHits γ ∩ Ioi t)) id
    ((htr.1.inter_of_left _).insert 1) (insert_nonempty _ _)
  refine ⟨v, ?_, hmin 1 (mem_insert _ _), ?_, fun s hs hsH =>
    hs.2.not_ge (hmin s (.inr ⟨hsH, hs.1⟩))⟩ <;> rcases hv with rfl | ⟨hv, hvt⟩
  exacts [ht, hvt, .inl rfl, .inr hv]

/-- A time which is no hit lies in a piece. -/
lemma IsTransverse.exists_piece_around (htr : T.IsTransverse γ) (hγ : IsMarkedPath γ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hsH : s ∉ T.edgeHits γ) :
    ∃ f u v z, T.IsFacePiece γ f u v z ∧ (u = 0 ∨ u ∈ T.edgeHits γ) ∧
      (v = 1 ∨ v ∈ T.edgeHits γ) ∧ s ∈ Ioo u v := by
  obtain ⟨u, hu₀, hus, hu, hnu⟩ := htr.exists_hit_lt hs.1
  obtain ⟨v, hsv, hv₁, hv, hnv⟩ := htr.exists_hit_gt hs.2
  obtain ⟨f, z, hz⟩ := exists_isFacePiece hγ htr hu₀ (hus.trans hsv) hv₁ hu hv fun r hr hrH => by
    rcases lt_trichotomy r s with h | h | h
    exacts [hnu r ⟨hr.1, h⟩ hrH, hsH (h ▸ hrH), hnv r ⟨h, hr.2⟩ hrH]
  exact ⟨f, u, v, z, hz, hu, hv, hus, hsv⟩

/-- At a crossing of the side `k` of the face `f` the path is on this side before or after, and
on another side of the same edge the other time. -/
lemma CrossesAt.exists_dart {t : ℝ} (hc : T.CrossesAt γ t) {k : Fin 3} {w : E}
    (hw : w ∈ stdTriangleSide k) (he : T.face f w = γ t) :
    ∃ q : Fin T.numFaces × Fin 3, q ≠ (f, k) ∧ T.side q.1 q.2 = T.side f k ∧
      ((∀ᶠ s in 𝓝[<] t, γ s ∈ T.face f '' stdTriangleSector k) ∧
          (∀ᶠ s in 𝓝[>] t, γ s ∈ T.face q.1 '' stdTriangleSector q.2) ∨
        (∀ᶠ s in 𝓝[<] t, γ s ∈ T.face q.1 '' stdTriangleSector q.2) ∧
          ∀ᶠ s in 𝓝[>] t, γ s ∈ T.face f '' stdTriangleSector k) := by
  obtain ⟨p, q, hne, hs, hm, hl, hr⟩ := hc
  have hside : T.side p.1 p.2 = T.side f k := by_contra fun h =>
    disjoint_left.1 (T.edge_disjoint h) hm (he ▸ (T.face_side f k).mapsTo hw)
  rcases eq_or_ne p (f, k) with hp | hp
  · subst hp
    exact ⟨q, hne.symm, hs.symm, .inl ⟨hl, hr⟩⟩
  · obtain rfl : q = (f, k) := by_contra fun hq =>
      hne (T.gluing.eq_of_third_dart (p := (f, k)) hside (hs.symm.trans hside) hp hq)
    exact ⟨p, hp, hside, .inr ⟨hl, hr⟩⟩

/-- At a hit on the side `k` of the face `f` there is an adjacent piece in that face, with that end
at the point of the side. -/
lemma IsTransverse.exists_piece_at_side (htr : T.IsTransverse γ) (hγ : IsMarkedPath γ) {t : ℝ}
    (ht : t ∈ T.edgeHits γ) {k : Fin 3} {w : E} (hw : w ∈ stdTriangleSide k)
    (he : T.face f w = γ t) :
    ∃ u v z, T.IsFacePiece γ f u v z ∧ (u = 0 ∨ u ∈ T.edgeHits γ) ∧
      (v = 1 ∨ v ∈ T.edgeHits γ) ∧ (u = t ∨ v = t) ∧ z t = w := by
  obtain ⟨q, -, -, ⟨hl, -⟩ | ⟨-, hr⟩⟩ := (htr.2 t ht).exists_dart hw he
  · obtain ⟨u, hu₀, hut, hu, hnu⟩ := htr.exists_hit_lt ht.1.1
    obtain ⟨g, z, hz⟩ := exists_isFacePiece hγ htr hu₀ hut ht.1.2.le hu (.inr ht) hnu
    obtain ⟨hg : f = g, hzk⟩ := hz.right_side ht (p := (f, k)) hl
    subst hg
    exact ⟨u, t, z, hz, hu, .inr ht, .inr rfl, (T.face_side f k).injOn hzk hw
      ((hz.face_eq t (right_mem_Icc.2 hut.le)).trans he.symm)⟩
  · obtain ⟨v, htv, hv₁, hv, hnv⟩ := htr.exists_hit_gt ht.1.2
    obtain ⟨g, z, hz⟩ := exists_isFacePiece hγ htr ht.1.1.le htv hv₁ (.inr ht) hv hnv
    obtain ⟨hg : f = g, hzk⟩ := hz.left_side ht (p := (f, k)) hr
    subst hg
    exact ⟨t, v, z, hz, .inr ht, hv, .inl rfl, (T.face_side f k).injOn hzk hw
      ((hz.face_eq t (left_mem_Icc.2 htv.le)).trans he.symm)⟩

/-- At a hit no two pieces leave to the same side: pieces on both sides that end on one side of
one face do not occur. -/
lemma IsTransverse.not_two_pieces_at_side (htr : T.IsTransverse γ) {t : ℝ}
    (ht : t ∈ T.edgeHits γ) {v' : ℝ} {z' : ℝ → E} {k : Fin 3}
    (h : T.IsFacePiece γ f u t z) (h' : T.IsFacePiece γ f t v' z')
    (hk : z t ∈ stdTriangleSide k) (hk' : z' t ∈ stdTriangleSide k) : False := by
  obtain ⟨p, q, hne, -, -, hl, hr⟩ := htr.2 t ht
  obtain ⟨hp, hp'⟩ := h.right_side ht hl
  obtain ⟨hq, hq'⟩ := h'.left_side ht hr
  have e : ∀ {l : Fin 3} {w : E}, w ∈ stdTriangleSide l → w ∈ stdTriangleSide k → l = k :=
    fun hl hk => by_contra fun hne => disjoint_left.1 (disjoint_stdTriangleSide hne) hl hk
  exact hne (Prod.ext (hp.trans hq.symm) ((e hp' hk).trans (e hq' hk').symm))

end Canon.IdealTriangulation

end
