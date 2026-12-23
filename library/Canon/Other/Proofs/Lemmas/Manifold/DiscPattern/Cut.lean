import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Transversal
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Refine

/-!
# A generic disc cut by a placed complex

Splitting the edges of a disc at the planes of the faces of a placed complex of tetrahedra gives a
disc of the same points in which every triangle meets every face in the hull of its vertices there.
If the first disc was in general position, the part of a triangle on a face of two dimensions is a
vertex or an edge, and a triangle lies in at most one tetrahedron.

## Main definitions

* `Canon.DiscPattern.IsCutDisc`: a cut disc of a generic one.
* `Canon.DiscPattern.inside`: the vertices of a triangle on a face.

## Main results

* `Canon.DiscPattern.exists_isCutDisc`: generic discs can be cut.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset PLDisc TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

/-- The points of the edges in a single triangle. -/
def rimSet (T : Finset (Finset E)) : Set E :=
  ⋃ d ∈ boundary T, convexHull ℝ (d : Set E)

theorem mem_rimSet {q : E} : q ∈ rimSet T ↔ ∃ d ∈ boundary T, q ∈ convexHull ℝ (d : Set E) := by
  simp [rimSet]

/-- The points of a placed complex. -/
def body (K : TetraComplex V) (x : V → E) : Set E :=
  ⋃ s ∈ K.tets, convexHull ℝ (x '' (s : Set V))

omit [LinearOrder V] [DecidableEq E] in
theorem mem_body {q : E} :
    q ∈ body K x ↔ ∃ s ∈ K.tets, q ∈ convexHull ℝ (x '' (s : Set V)) := by
  simp [body]

/-- The rim of a spanning disc is its polygon. -/
theorem rimSet_eq_pointSet {n : ℕ} {q : ℕ → E} (h : IsSpanningDisc T id n q) :
    rimSet T = Polygon.pointSet n q := by
  have := congrArg (fun A : Set (Set E) => ⋃ a ∈ A, convexHull ℝ a) h.boundary_image
  simpa [rimSet, Polygon.pointSet, Set.biUnion_image, convexHull_pair] using this

open scoped Classical in
/-- The vertices of a triangle on a face. -/
def inside (x : V → E) (f : Finset V) (t : Finset E) : Finset E :=
  {v ∈ t | v ∈ convexHull ℝ (x '' (f : Set V))}

omit [LinearOrder V] [DecidableEq E] in
theorem mem_inside {f : Finset V} {t : Finset E} {v : E} :
    v ∈ inside x f t ↔ v ∈ t ∧ v ∈ convexHull ℝ (x '' (f : Set V)) := by
  classical
  simp [inside]

/-- The triangles `T'` are those of the generic disc `T` cut by the planes of the faces of `K`. -/
structure IsCutDisc (hK : K.IsEmbeddedAt x) (T T' : Finset (Finset E)) : Prop where
  generic : IsGeneric K x T
  parent_embedded : PLDisc.IsEmbedded T id
  parent_degree_le : ∀ d ∈ edges T, degree T d ≤ 2
  disc : IsDisc T'
  embedded : PLDisc.IsEmbedded T' id
  acyclic : IsAcyclic T'
  parent : ∀ t' ∈ T', ∃ t ∈ T, convexHull ℝ (t' : Set E) ⊆ convexHull ℝ (t : Set E)
  support_eq : support T' = support T
  rimSet_eq : rimSet T' = rimSet T
  uncut : ∀ s, ∀ hs : s ∈ K.tets, ∀ a ∈ s, IsUncut T' (hK.coord hs a)

/-- A generic spanning disc can be cut by a placed complex. -/
theorem exists_isCutDisc (hK : K.IsEmbeddedAt x) {n : ℕ} {q : ℕ → E} (h : IsSpanningDisc T id n q)
    (hq : Polygon.IsEmbedded n q) (hgen : IsGeneric K x T) : ∃ T', IsCutDisc hK T T' := by
  classical
  obtain ⟨T', n', q', hr, h', ⟨hpar, hsupp⟩, hcut⟩ :=
    h.exists_uncut_invariant hq
      (P := fun S => (∀ t' ∈ S, ∃ t ∈ T, convexHull ℝ (t' : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
        support S = support T)
      (fun S a b θ hθ hS he hs => by
        set w := (1 - θ) • a + θ • b with hw
        have hin : ∀ t' ∈ TriangleSurface.splitEdge S a b w, ∃ t ∈ S,
            convexHull ℝ (t' : Set E) ⊆ convexHull ℝ (t : Set E) := fun t' ht' => by
          obtain ⟨t, ht, hst⟩ := mem_splitEdge.1 ht'
          rcases hst with ⟨-, rfl⟩ | ⟨ha, hb, rfl | rfl⟩
          · exact ⟨_, ht, subset_rfl⟩
          all_goals
            refine ⟨t, ht, convexHull_min ?_ (convex_convexHull ℝ _)⟩
            rw [coe_insert, Set.insert_subset_iff]
            exact ⟨convex_convexHull ℝ _ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
              (sub_pos.2 hθ.2).le hθ.1.le (sub_add_cancel 1 θ),
              ((coe_subset.2 (erase_subset _ _))).trans (subset_convexHull ℝ _)⟩
        refine ⟨fun t' ht' => ?_, subset_antisymm (fun z hz => ?_) (fun z hz => ?_)⟩
        · obtain ⟨t, ht, hsub⟩ := hin t' ht'
          obtain ⟨t₀, ht₀, hsub₀⟩ := hS.1 t ht
          exact ⟨t₀, ht₀, hsub.trans hsub₀⟩
        · obtain ⟨t', ht', hzt⟩ := mem_support.1 hz
          obtain ⟨t, ht, hsub⟩ := hin t' ht'
          exact hS.2 ▸ mem_support.2 ⟨t, ht, hsub hzt⟩
        · obtain ⟨t, ht, hzt⟩ := mem_support.1 (hS.2.symm ▸ hz)
          obtain ⟨t', ht', hzt'⟩ := exists_mem_splitEdge (x := id) hs hθ rfl ht (by simpa using hzt)
          exact mem_support.2 ⟨t', ht', by simpa using hzt'⟩)
      ⟨fun t ht => ⟨t, ht, subset_rfl⟩, rfl⟩
      (K.tets.attach.biUnion fun s => s.1.image (hK.coord s.2))
  have hb := h'.boundary_nonempty hr.isEmbedded.pos
  refine ⟨T', hgen, h.toIsEmbedded, h.degree_le,
    isDisc_of_eulerChar_eq_one h'.card_eq h'.degree_le h'.connected
    hb ((isAcyclic_iff_eulerChar_eq_one h'.card_eq h'.degree_le h'.connected hb).1 h'.acyclic),
    h'.toIsEmbedded, h'.acyclic, hpar, hsupp, ?_, fun s hs a ha => hcut _ ?_⟩
  · rw [rimSet_eq_pointSet h, rimSet_eq_pointSet h', hr.pointSet_eq]
  · exact mem_biUnion.2 ⟨⟨s, hs⟩, mem_attach _ _, mem_image_of_mem _ ha⟩

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T') {s s' f : Finset V} {a : V} {t : Finset E}
  {q u v : E}
include h

/-- The points of a triangle on a face are in the hull of its vertices there. -/
theorem inter_subset_inside (hs : s ∈ K.tets) (hf : f ⊆ s) (ht : t ∈ T') :
    convexHull ℝ (t : Set E) ∩ convexHull ℝ (x '' (f : Set V)) ⊆
      convexHull ℝ (inside x f t : Set E) := by
  rintro q ⟨hqt, hqf⟩
  obtain ⟨W, hW, hWq⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hqt)
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs hf).1 hqf
  have hpos : ∀ b ∈ s, ∀ v ∈ t, W v ≠ 0 →
      0 ≤ hK.coord hs b v ∧ (b ∉ f → hK.coord hs b v = 0) := by
    intro b hb v hv hWv
    have hsum : ∑ v ∈ t, W v * hK.coord hs b v = hK.coord hs b q := by
      rw [← hWq]; exact (map_sum_smul _ t id hW.sum_eq).symm
    have hzero : (∀ u ∈ t, hK.coord hs b u ≤ 0) ∨ (b ∉ f ∧ ∀ u ∈ t, 0 ≤ hK.coord hs b u) →
        hK.coord hs b v = 0 := by
      rintro (hle | ⟨hbf, hge⟩)
      · have e : ∑ v ∈ t, W v * hK.coord hs b v = 0 := le_antisymm
          (sum_nonpos fun u hu => mul_nonpos_of_nonneg_of_nonpos (hW.nonneg u) (hle u hu))
          (hsum ▸ hn b hb)
        exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonpos fun u hu =>
          mul_nonpos_of_nonneg_of_nonpos (hW.nonneg u) (hle u hu)).1 e v hv)).resolve_left hWv
      · exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun u hu =>
          mul_nonneg (hW.nonneg u) (hge u hu)).1 (hsum.trans (h0 b hb hbf)) v hv)).resolve_left hWv
    rcases (h.uncut s hs b hb).forall_nonneg_or ht with hge | hle
    · exact ⟨hge v hv, fun hbf => hzero (.inr ⟨hbf, hge⟩)⟩
    · exact ⟨(hzero (.inl hle)).ge, fun _ => hzero (.inl hle)⟩
  have hin : ∀ v ∈ t, v ∉ inside x f t → W v = 0 := fun v hv hv' => by
    by_contra hWv
    exact hv' (mem_inside.2 ⟨hv, (hK.mem_convexHull_iff hs hf).2
      ⟨fun b hb => (hpos b hb v hv hWv).1, fun b hb hbf => (hpos b hb v hv hWv).2 hbf⟩⟩)
  obtain ⟨hu, hue⟩ := hW.restrict (x := id) (fun v hv => (mem_inside.1 hv).1) hin
  simpa [← hue.trans hWq] using hu.sum_mem_convexHull id

/-- A triangle of which an inner point lies on a face lies on it. -/
theorem subset_of_sum_mem (hs : s ∈ K.tets) (hf : f ⊆ s) (ht : t ∈ T') {W : E → ℝ}
    (hW : IsWeight t W) (hpos : ∀ v ∈ t, 0 < W v)
    (hq : ∑ v ∈ t, W v • v ∈ convexHull ℝ (x '' (f : Set V))) :
    ∀ v ∈ t, v ∈ convexHull ℝ (x '' (f : Set V)) := fun v hv => by
  have hmem : ∑ v ∈ t, W v • v ∈ convexHull ℝ (id '' (inside x f t : Set E)) := by
    rw [Set.image_id]
    exact h.inter_subset_inside hs hf ht ⟨by simpa using hW.sum_mem_convexHull id, hq⟩
  obtain ⟨W', hW', e⟩ := exists_weight_of_mem_convexHull hmem
  obtain ⟨hW'', e'⟩ := hW'.mono (x := id) (u := t) fun v hv => (mem_inside.1 hv).1
  refine (mem_inside.1 (by_contra fun hv' => (hpos v hv).ne' ?_ : v ∈ inside x f t)).2
  rw [weight_eq_of_affineIndependent (h.embedded.affineIndependent t ht) hW hW''
    (e'.trans e).symm]
  exact hW'.eq_zero v hv'

/-- A triangle does not lie in the plane of a face that it meets. -/
theorem exists_coord_ne_zero (hs : s ∈ K.tets) (ha : a ∈ s) (ht : t ∈ T')
    (hqt : q ∈ convexHull ℝ (t : Set E))
    (hqF : q ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) :
    ∃ v ∈ t, hK.coord hs a v ≠ 0 := by
  by_contra! h0
  obtain ⟨t₀, ht₀, hsub⟩ := h.parent t ht
  obtain ⟨v, hv, hne⟩ :=
    h.generic.exists_coord_ne_zero hK h.parent_embedded hs ha ht₀ (hsub hqt) hqF
  exact hne (eq_zero_of_eq_zero (h.embedded.affineIndependent t ht)
    (by rw [h.parent_embedded.card_eq t₀ ht₀, h.embedded.card_eq t ht])
    (fun w hw => hsub (subset_convexHull ℝ _ hw)) h0 hv)

/-- No triangle lies on a face of two dimensions. -/
theorem exists_notMem_face (hs : s ∈ K.tets) (ha : a ∈ s) (ht : t ∈ T') :
    ∃ v ∈ t, v ∉ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)) := by
  by_contra! hall
  obtain ⟨w, hw⟩ := card_pos.1 (h.embedded.card_eq t ht ▸ three_pos)
  obtain ⟨v, hv, hne⟩ := h.exists_coord_ne_zero hs ha ht (subset_convexHull ℝ _ hw) (hall w hw)
  exact hne (((hK.mem_convexHull_iff hs (erase_subset _ _)).1 (hall v hv)).2 a ha
    (notMem_erase _ _))

/-- A triangle lies in one tetrahedron at most. -/
theorem eq_of_subset_tet (hs : s ∈ K.tets) (hs' : s' ∈ K.tets) (ht : t ∈ T')
    (h₁ : ∀ v ∈ t, v ∈ convexHull ℝ (x '' (s : Set V)))
    (h₂ : ∀ v ∈ t, v ∈ convexHull ℝ (x '' (s' : Set V))) : s = s' := by
  by_contra hne
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ s, a ∉ s' := not_subset.1 fun hss =>
    hne (eq_of_subset_of_card_le hss (by rw [K.card_of_mem s hs, K.card_of_mem s' hs']))
  obtain ⟨v, hv, hv'⟩ := h.exists_notMem_face hs ha ht
  refine hv' (convexHull_mono (Set.image_mono (coe_subset.2 fun b hb => ?_))
    (hK.convexHull_inter hs hs' subset_rfl subset_rfl ⟨h₁ v hv, h₂ v hv⟩))
  obtain ⟨hb, hb'⟩ := mem_inter.1 hb
  exact mem_erase.2 ⟨fun e => ha' (e ▸ hb'), hb⟩

theorem vertices_subset_support : (vertices T' : Set E) ⊆ support T := fun v hv => by
  obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
  exact h.support_eq ▸ mem_support.2 ⟨t, ht, subset_convexHull ℝ _ hvt⟩

/-- No vertex of the complex is a point of the disc. -/
theorem ne_vertex (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T') : v ≠ x a :=
  fun e => h.generic.vertex_notMem s hs a ha (e ▸ h.vertices_subset_support hv)

/-- A triangle has at most one vertex on an edge of the complex. -/
theorem eq_of_mem_small (hs : s ∈ K.tets) (hf : f ⊆ s) (hf2 : f.card ≤ 2) (ht : t ∈ T')
    (hu : u ∈ t) (hv : v ∈ t) (hu' : u ∈ convexHull ℝ (x '' (f : Set V)))
    (hv' : v ∈ convexHull ℝ (x '' (f : Set V))) : u = v := by
  obtain ⟨e, hfe, hes, he2⟩ := exists_subsuperset_card_eq hf hf2 (by rw [K.card_of_mem s hs]; omega)
  obtain ⟨t₀, ht₀, hsub⟩ := h.parent t ht
  exact h.generic.eq_of_mem_edge h.parent_embedded (K.mem_edges.2 ⟨s, hs, hes, he2⟩) ht₀
    (hsub (subset_convexHull ℝ _ hu)) (hsub (subset_convexHull ℝ _ hv))
    (convexHull_mono (Set.image_mono (coe_subset.2 hfe)) hu')
    (convexHull_mono (Set.image_mono (coe_subset.2 hfe)) hv')

/-- The points of the disc on an edge of the complex are vertices. -/
theorem mem_vertices_of_mem_edge (hs : s ∈ K.tets) (hf : f ⊆ s) (hf2 : f.card = 2)
    (hq : q ∈ support T) (hqf : q ∈ convexHull ℝ (x '' (f : Set V))) : q ∈ vertices T' := by
  obtain ⟨t, ht, hqt⟩ := mem_support.1 (h.support_eq.symm ▸ hq)
  have hin := h.inter_subset_inside hs hf ht ⟨hqt, hqf⟩
  obtain ⟨u, hu⟩ : (inside x f t).Nonempty := by
    by_contra hne
    simp [not_nonempty_iff_eq_empty.1 hne] at hin
  obtain ⟨hut, huf⟩ := mem_inside.1 hu
  have : inside x f t = {u} := eq_singleton_iff_unique_mem.2 ⟨hu, fun w hw =>
    h.eq_of_mem_small hs hf hf2.le ht (mem_inside.1 hw).1 hut (mem_inside.1 hw).2 huf⟩
  rw [this, coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hin
  exact hin ▸ mem_vertices.2 ⟨t, ht, hut⟩

end IsCutDisc

end Canon.DiscPattern
