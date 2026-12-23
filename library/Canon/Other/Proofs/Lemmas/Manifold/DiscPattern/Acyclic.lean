import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Pattern

/-!
# The pattern of a generic disc is acyclic

A cycle of arcs is a cycle of edges of the cut disc, so it bounds triangles. If each point of the
disc outside the complex is joined outside to the rim, these triangles are inside the complex, and
those in one tetrahedron bound a cycle of arcs on it.

## Main definitions

* `Canon.DiscPattern.ReachesRim`: the parts of a disc outside a complex reach its rim.

## Main results

* `Canon.DiscPattern.IsCutDisc.isAcyclic_pattern`
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface TetraComplex Topology Filter

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

/-- Every point of the triangles outside the complex is joined outside it to their rim. -/
def ReachesRim (K : TetraComplex V) (x : V → E) (T : Finset (Finset E)) : Prop :=
  ∀ q ∈ support T, q ∉ body K x →
    ∃ S ⊆ support T \ body K x, IsPreconnected S ∧ q ∈ S ∧ (S ∩ rimSet T).Nonempty

open scoped Classical in
/-- The faces that hold a point. -/
def facesAt (K : TetraComplex V) (x : V → E) (v : E) : Finset (Finset V) :=
  {F ∈ K.triangles | v ∈ convexHull ℝ (x '' (F : Set V))}

omit [DecidableEq E] in
theorem mem_facesAt {F : Finset V} {v : E} :
    F ∈ facesAt K x v ↔ F ∈ K.triangles ∧ v ∈ convexHull ℝ (x '' (F : Set V)) := by
  classical
  simp [facesAt]

/-- The vertices of a set are on a face. -/
def OnFace (x : V → E) (F : Finset V) (d : Finset E) : Prop :=
  ∀ u ∈ d, u ∈ convexHull ℝ (x '' (F : Set V))

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T') {F G : Finset V} {d : Finset E} {v : E}
include h

/-- An edge is on one face at most. -/
theorem face_unique (hd : d ∈ edges T') (hF : F ∈ K.triangles) (hG : G ∈ K.triangles)
    (hdF : OnFace x F d) (hdG : OnFace x G d) : F = G := by
  by_contra hne
  obtain ⟨s, hs, hFs, hF3⟩ := K.mem_triangles.1 hF
  obtain ⟨s', hs', hGs, hG3⟩ := K.mem_triangles.1 hG
  have h2 : (F ∩ G).card ≤ 2 := Nat.le_of_lt_succ ((card_lt_card
    ((Finset.ssubset_iff_of_subset inter_subset_left).2 (not_subset.1 fun hsub => hne
      (eq_of_subset_of_card_le (fun z hz => (mem_inter.1 (hsub hz)).2) (by omega))))).trans_eq hF3)
  obtain ⟨hd2, t, ht, hdt⟩ := TriangleSurface.mem_edges.1 hd
  obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 hd2
  exact huw (h.eq_of_mem_small hs (inter_subset_left.trans hFs) h2 ht (hdt (by simp))
    (hdt (by simp)) (hK.convexHull_inter hs hs' hFs hGs ⟨hdF u (by simp), hdG u (by simp)⟩)
    (hK.convexHull_inter hs hs' hFs hGs ⟨hdF w (by simp), hdG w (by simp)⟩))

/-- A face on which an edge in a tetrahedron lies is one of the tetrahedron. -/
theorem subset_of_onFace {s : Finset V} (hs : s ∈ K.tets) (hd : d ∈ edges T')
    (hF : F ∈ K.triangles) (hdF : OnFace x F d)
    (hds : ∀ u ∈ d, u ∈ convexHull ℝ (x '' (s : Set V))) : F ⊆ s := by
  by_contra hne
  obtain ⟨s', hs', hFs, hF3⟩ := K.mem_triangles.1 hF
  obtain ⟨b, hb, hbs⟩ := not_subset.1 hne
  have h2 : (F ∩ s).card ≤ 2 := Nat.le_of_lt_succ ((card_lt_card
    ((Finset.ssubset_iff_of_subset inter_subset_left).2
      ⟨b, hb, fun hbi => hbs (mem_inter.1 hbi).2⟩)).trans_eq hF3)
  obtain ⟨hd2, t, ht, hdt⟩ := TriangleSurface.mem_edges.1 hd
  obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 hd2
  exact huw (h.eq_of_mem_small hs' (inter_subset_left.trans hFs) h2 ht (hdt (by simp))
    (hdt (by simp)) (hK.convexHull_inter hs' hs hFs subset_rfl ⟨hdF u (by simp), hds u (by simp)⟩)
    (hK.convexHull_inter hs' hs hFs subset_rfl ⟨hdF w (by simp), hds w (by simp)⟩))

/-- An edge in a tetrahedron on none of its faces has its triangles in the tetrahedron. -/
theorem subset_tet_of_edge {s : Finset V} (hs : s ∈ K.tets)
    (hds : ∀ u ∈ d, u ∈ convexHull ℝ (x '' (s : Set V)))
    (hno : ∀ F ∈ K.triangles, ¬OnFace x F d) {t : Finset E} (ht : t ∈ T') (hdt : d ⊆ t) :
    ∀ u ∈ t, u ∈ convexHull ℝ (x '' (s : Set V)) := by
  intro u hu
  refine (hK.mem_tet_iff hs).2 fun b hb => ?_
  rcases (h.uncut s hs b hb).forall_nonneg_or ht with hge | hle
  · exact hge u hu
  · exfalso
    have hF : s.erase b ∈ K.triangles :=
      K.mem_triangles.2 ⟨s, hs, erase_subset _ _, by simp [hb, K.card_of_mem s hs]⟩
    refine hno _ hF fun w hw => ?_
    obtain ⟨hn, -⟩ := (hK.mem_convexHull_iff hs subset_rfl).1 (hds w hw)
    refine (hK.mem_convexHull_iff hs (erase_subset _ _)).2 ⟨hn, fun c hc hce => ?_⟩
    obtain rfl : c = b := by_contra fun hcb => hce (mem_erase.2 ⟨hcb, hc⟩)
    exact le_antisymm (hle w (hdt hw)) (hn c hc)

open scoped Classical in
/-- The sum at a vertex of a function of edges that lives on the faces, face by face. -/
theorem edgeSum_eq_sum_faces {g : Finset E → ZMod 2}
    (hg : ∀ d ∈ edges T', (∀ F ∈ K.triangles, ¬OnFace x F d) → g d = 0) (v : E) :
    edgeSum (edges T') g v =
      ∑ F ∈ facesAt K x v,
        ∑ u ∈ faceNbrs x T' F v, g {v, u} := by
  have hface : ∀ F ∈ facesAt K x v,
      ∑ u ∈ faceNbrs x T' F v, g {v, u} =
        ∑ d ∈ (edges T').filter (fun d => v ∈ d ∧ OnFace x F d), g d := by
    intro F hF
    refine sum_bij (fun u _ => ({v, u} : Finset E)) (fun u hu => ?_) (fun u hu u' hu' e => ?_)
      (fun d hd => ?_) fun _ _ => rfl
    · obtain ⟨he, huF⟩ := mem_faceNbrs.1 hu
      refine mem_filter.2 ⟨he, by simp, fun w hw => ?_⟩
      rcases mem_insert.1 hw with rfl | hw
      exacts [(mem_facesAt.1 hF).2, mem_singleton.1 hw ▸ huF]
    · have hne : u ≠ v := fun e => by
        simpa [e] using (TriangleSurface.mem_edges.1 (mem_faceNbrs.1 hu).1).1
      have : u ∈ ({v, u'} : Finset E) := e ▸ by simp
      simpa [hne] using this
    · obtain ⟨hd, hvd, hdF⟩ := mem_filter.1 hd
      obtain ⟨u, hu⟩ := card_eq_one.1 (show (d.erase v).card = 1 by
        simp [hvd, (TriangleSurface.mem_edges.1 hd).1])
      have e : ({v, u} : Finset E) = d := by rw [← insert_erase hvd, hu]
      exact ⟨u, mem_faceNbrs.2 ⟨e ▸ hd, hdF u (e ▸ by simp)⟩, e⟩
  rw [edgeSum, sum_congr rfl hface,
    sum_comm' (t' := (edges T').filter (v ∈ ·)) (s' := fun d => K.triangles.filter (OnFace x · d))
      fun F d => by
        simp only [mem_facesAt, mem_filter]
        exact ⟨fun ⟨⟨hF, _⟩, hd, hvd, hdF⟩ => ⟨⟨hF, hdF⟩, hd, hvd⟩,
          fun ⟨⟨hF, hdF⟩, hd, hvd⟩ => ⟨⟨hF, hdF v hvd⟩, hd, hvd, hdF⟩⟩]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd, -⟩ := mem_filter.1 hd
  by_cases hno : ∃ F ∈ K.triangles, OnFace x F d
  · obtain ⟨F, hF, hdF⟩ := hno
    rw [show K.triangles.filter (OnFace x · d) = {F} from eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨hF, hdF⟩, fun G hG =>
        h.face_unique hd (mem_filter.1 hG).1 hF (mem_filter.1 hG).2 hdF⟩, sum_singleton]
  · push Not at hno
    rw [hg d hd hno, sum_eq_zero fun F _ => rfl]

open scoped Classical in
/-- At a vertex on an edge of the complex the faces are those at the edge. -/
theorem filter_faces_eq {e : Finset V} (he : e ∈ K.edges) (hv : v ∈ vertices T')
    (hve : v ∈ convexHull ℝ (x '' (e : Set V))) :
    facesAt K x v = K.trianglesAt e := by
  ext F
  simp only [TetraComplex.trianglesAt, mem_facesAt, mem_filter, and_congr_right_iff]
  refine fun hF => ⟨fun hvF => ?_, fun heF => convexHull_mono
    (Set.image_mono (coe_subset.2 heF)) hve⟩
  by_contra hne
  obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
  obtain ⟨s', hs', hFs, -⟩ := K.mem_triangles.1 hF
  have hvi := hK.convexHull_inter hs hs' hes hFs ⟨hve, hvF⟩
  obtain ⟨c, hc⟩ : (e ∩ F).Nonempty := by
    by_contra h0
    simp [not_nonempty_iff_eq_empty.1 h0] at hvi
  have h1 : (e ∩ F).card ≤ 1 := Nat.le_of_lt_succ ((card_lt_card
    ((Finset.ssubset_iff_of_subset inter_subset_left).2
      (not_subset.1 fun hsub => hne fun z hz => (mem_inter.1 (hsub hz)).2))).trans_eq he2)
  refine h.ne_vertex hs (hes (mem_inter.1 hc).1) hv ?_
  rw [eq_singleton_iff_unique_mem.2 ⟨hc, fun z hz => card_le_one.1 h1 z hz c hc⟩] at hvi
  simpa using hvi

end IsCutDisc

open scoped Classical in
/-- The value of a chain of arcs at a vertex on a face: its value at the end of the arc there. -/
def arcValue (K : TetraComplex V) (x : V → E) (T' : Finset (Finset E))
    (c : Finset V → Finset V × ℤ → ZMod 2) (F : Finset V) (u : E) : ZMod 2 :=
  if h : ∃ y, y ∈ edgePoints K x T' ∧ y.1 ⊆ F ∧ ∃ a b : faceVerts x T' F,
      a.1 = pointOf x T' y ∧ b.1 = u ∧ (faceGraph x T' F).Reachable a b then c F h.choose else 0

open scoped Classical in
/-- The chain of edges of a chain of arcs. -/
def edgeChain (K : TetraComplex V) (x : V → E) (T' : Finset (Finset E))
    (c : Finset V → Finset V × ℤ → ZMod 2) (d : Finset E) : ZMod 2 :=
  ∑ F ∈ K.triangles, if OnFace x F d then
    (if h : d.Nonempty then arcValue K x T' c F h.choose else 0) else 0

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T') {F : Finset V}
  {c : Finset V → Finset V × ℤ → ZMod 2}
include h

theorem arcValue_eq (hc : c ∈ h.pattern.chains) (hF : F ∈ K.triangles) {y : Finset V × ℤ}
    (hy : y ∈ edgePoints K x T') (hyF : y.1 ⊆ F) {a b : faceVerts x T' F}
    (ha : a.1 = pointOf x T' y) (hab : (faceGraph x T' F).Reachable a b) :
    arcValue K x T' c F b = c F y := by
  have hex : ∃ z, z ∈ edgePoints K x T' ∧ z.1 ⊆ F ∧ ∃ a' b' : faceVerts x T' F,
      a'.1 = pointOf x T' z ∧ b'.1 = b.1 ∧ (faceGraph x T' F).Reachable a' b' :=
    ⟨y, hy, hyF, a, b, ha, rfl, hab⟩
  rw [arcValue, dif_pos hex]
  obtain ⟨hz, hzF, a', b', ha', hb', hr⟩ := hex.choose_spec
  obtain rfl : b' = b := Subtype.ext hb'
  rcases eq_or_ne a' a with e | e
  · rw [h.pointOf_injOn (mem_coe.2 hy) (mem_coe.2 hz) (by rw [← ha, ← ha', e])]
  · rw [(h.existsUnique_arc hF hy hyF).unique ⟨hz, hzF, a, a', ha, ha', e.symm, hab.trans hr.symm⟩
      (h.arcEnd_spec hF hy hyF)]
    exact hc.2 F y ⟨hF, hy, hyF⟩

omit h in
theorem arcValue_adj {u w : faceVerts x T' F} (huw : (faceGraph x T' F).Reachable u w)
    (hval : ∀ {y : Finset V × ℤ}, y ∈ edgePoints K x T' → y.1 ⊆ F → ∀ {a b : faceVerts x T' F},
      a.1 = pointOf x T' y → (faceGraph x T' F).Reachable a b → arcValue K x T' c F b = c F y) :
    arcValue K x T' c F u = arcValue K x T' c F w := by
  by_cases hex : ∃ y, y ∈ edgePoints K x T' ∧ y.1 ⊆ F ∧ ∃ a : faceVerts x T' F,
      a.1 = pointOf x T' y ∧ (faceGraph x T' F).Reachable a u
  · obtain ⟨y, hy, hyF, a, ha, hr⟩ := hex
    rw [hval hy hyF ha hr, hval hy hyF ha (hr.trans huw)]
  · rw [arcValue, dif_neg, arcValue, dif_neg]
    · rintro ⟨y, hy, hyF, a, b, ha, hb, hr⟩
      obtain rfl : b = w := Subtype.ext hb
      exact hex ⟨y, hy, hyF, a, ha, hr.trans huw.symm⟩
    · rintro ⟨y, hy, hyF, a, b, ha, hb, hr⟩
      obtain rfl : b = u := Subtype.ext hb
      exact hex ⟨y, hy, hyF, a, ha, hr⟩

theorem edgeChain_eq (hc : c ∈ h.pattern.chains) (hF : F ∈ K.triangles) {v u : E}
    (hd : ({v, u} : Finset E) ∈ edges T') (hdF : OnFace x F {v, u}) :
    edgeChain K x T' c {v, u} = arcValue K x T' c F v := by
  classical
  rw [edgeChain, sum_eq_single_of_mem F hF fun G hG hne => if_neg fun e =>
    hne (h.face_unique hd hG hF e hdF), if_pos hdF, dif_pos (insert_nonempty _ _)]
  have hmem : ∀ w ∈ ({v, u} : Finset E), w ∈ faceVerts x T' F := fun w hw =>
    mem_faceVerts.2 ⟨edge_subset_vertices hd hw, hdF w hw⟩
  have hwc := (insert_nonempty v ({u} : Finset E)).choose_spec
  generalize (insert_nonempty v ({u} : Finset E)).choose = w at hwc
  rcases mem_insert.1 hwc with rfl | hw
  · rfl
  rw [mem_singleton.1 hw]
  have hadj : (faceGraph x T' F).Adj ⟨v, hmem v (by simp)⟩ ⟨u, hmem u (by simp)⟩ := hd
  exact (arcValue_adj hadj.reachable fun hy hyF _ _ ha hr => h.arcValue_eq hc hF hy hyF ha hr).symm

omit h in
theorem edgeChain_eq_zero {d : Finset E} (hno : ∀ F ∈ K.triangles, ¬OnFace x F d) :
    edgeChain K x T' c d = 0 :=
  sum_eq_zero fun F hF => if_neg (hno F hF)

theorem card_cast_eq (hF : F ∈ K.triangles) (u : faceVerts x T' F) :
    ((faceNbrs x T' F u).card = 1 ∧ OnRim x F u) ∨
      ((faceNbrs x T' F u).card = 2 ∧ ¬OnRim x F u) := by
  rw [← degree_faceGraph]
  exact h.degree_faceGraph_eq hF u

/-- A cycle of arcs is a cycle of edges. -/
theorem edgeSum_edgeChain (hc : c ∈ h.pattern.cycles) (v : E) :
    edgeSum (edges T') (edgeChain K x T' c) v = 0 := by
  classical
  by_cases hv : v ∈ vertices T'
  swap
  · exact sum_eq_zero fun d hd => absurd
      (edge_subset_vertices (mem_filter.1 hd).1 (mem_filter.1 hd).2) hv
  rw [h.edgeSum_eq_sum_faces fun d _ => edgeChain_eq_zero]
  have hstep : ∀ F ∈ facesAt K x v,
      ∑ u ∈ faceNbrs x T' F v, edgeChain K x T' c {v, u} =
        (faceNbrs x T' F v).card • arcValue K x T' c F v := by
    intro F hF
    obtain ⟨hF, hvF⟩ := mem_facesAt.1 hF
    rw [← sum_const]
    refine sum_congr rfl fun u hu => h.edgeChain_eq hc.1 hF (mem_faceNbrs.1 hu).1 fun w hw => ?_
    rcases mem_insert.1 hw with rfl | hw
    exacts [hvF, mem_singleton.1 hw ▸ (mem_faceNbrs.1 hu).2]
  rw [sum_congr rfl hstep]
  by_cases hedge : ∃ e ∈ K.edges, v ∈ convexHull ℝ (x '' (e : Set V))
  · obtain ⟨e, he, hve⟩ := hedge
    rw [h.filter_faces_eq he hv hve]
    have hvf : v ∈ faceVerts x T' e := mem_faceVerts.2 ⟨hv, hve⟩
    have hy : (e, rank x T' e v) ∈ edgePoints K x T' := mem_edgePoints.2 ⟨he, v, hvf, rfl⟩
    have hb := congrFun (LinearMap.mem_ker.1 hc.2) (e, rank x T' e v)
    refine Eq.trans (sum_congr rfl fun F hF => ?_) hb
    obtain ⟨hFt, heF⟩ := mem_filter.1 hF
    have hvF : v ∈ faceVerts x T' F :=
      mem_faceVerts.2 ⟨hv, convexHull_mono (Set.image_mono (coe_subset.2 heF)) hve⟩
    obtain ⟨_, -, -, he2⟩ := K.mem_edges.1 he
    rcases h.card_cast_eq hFt ⟨v, hvF⟩ with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [h1, one_smul]
      exact h.arcValue_eq hc.1 hFt hy heF (a := ⟨v, hvF⟩) (b := ⟨v, hvF⟩)
        (pointOf_mk hK he hvf).symm (SimpleGraph.Reachable.refl _)
    · exact absurd ⟨e, heF, he2, hve⟩ h2
  · refine sum_eq_zero fun F hF => ?_
    obtain ⟨hF, hvF⟩ := mem_facesAt.1 hF
    rcases h.card_cast_eq hF ⟨v, mem_faceVerts.2 ⟨hv, hvF⟩⟩ with ⟨-, e, heF, he2, hve⟩ | ⟨h2, -⟩
    · obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hF
      exact absurd ⟨e, K.mem_edges.2 ⟨s, hs, heF.trans hFs, he2⟩, hve⟩ hedge
    · rw [h2, two_nsmul, CharTwo.add_self_eq_zero]

/-- A triangle in no tetrahedron has a point outside the complex. -/
theorem centre_notMem_body {t : Finset E} (ht : t ∈ T')
    (hout : ∀ s ∈ K.tets, ¬∀ u ∈ t, u ∈ convexHull ℝ (x '' (s : Set V))) :
    ∑ v ∈ t, (3 : ℝ)⁻¹ • v ∈ convexHull ℝ (t : Set E) ∧
      ∑ v ∈ t, (3 : ℝ)⁻¹ • v ∉ body K x := by
  classical
  let W : E → ℝ := fun v => if v ∈ t then (3 : ℝ)⁻¹ else 0
  have hW : PLDisc.IsWeight t W := ⟨fun v => by simp only [W]; split_ifs <;> norm_num,
    fun v hv => if_neg hv, by simp [W, h.embedded.card_eq t ht]⟩
  have he : ∑ v ∈ t, (3 : ℝ)⁻¹ • v = ∑ v ∈ t, W v • v :=
    sum_congr rfl fun v hv => by simp [W, hv]
  rw [he]
  refine ⟨by simpa using hW.sum_mem_convexHull id, fun hb => ?_⟩
  obtain ⟨s, hs, hqs⟩ := mem_body.1 hb
  exact hout s hs (h.subset_of_sum_mem hs subset_rfl ht hW (fun v hv => by simp [W, hv]) hqs)

/-- Triangles filling a cycle of arcs vanish outside the complex. -/
theorem eq_zero_of_reachesRim (hr : ReachesRim K x T) {R : Finset E → ZMod 2}
    (hR : ∀ d ∈ edges T', coboundary T' R d = edgeChain K x T' c d) {t : Finset E} (ht : t ∈ T')
    (hout : ∀ s ∈ K.tets, ¬∀ u ∈ t, u ∈ convexHull ℝ (x '' (s : Set V))) : R t = 0 := by
  classical
  have hzero : ∀ {d : Finset E} {q : E}, d ∈ edges T' → q ∈ convexHull ℝ (d : Set E) →
      q ∉ body K x → coboundary T' R d = 0 := fun {d q} hd hq hqb => by
    rw [hR d hd]
    refine edgeChain_eq_zero fun F hF hdF => hqb ?_
    obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hF
    exact mem_body.2 ⟨s, hs, convexHull_mono (Set.image_mono (coe_subset.2 hFs))
      (convexHull_min (fun u hu => hdF u (mem_coe.1 hu)) (convex_convexHull ℝ _) hq)⟩
  have hstep : ∀ {a b d : Finset E}, a ∈ T' → b ∈ T' → d ∈ edges T' → d ⊆ a → d ⊆ b →
      coboundary T' R d = 0 → R a = R b := fun {a b d} ha hb hd hda hdb h0 => by
    rcases eq_or_ne a b with rfl | hne
    · rfl
    have hfil : T'.filter (d ⊆ ·) = {a, b} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, ha, hb, hda, hdb])
      (by rw [card_pair hne]; exact h.disc.degree_le d hd)).symm
    rw [coboundary, hfil, sum_pair hne] at h0
    exact CharTwo.add_eq_zero.1 h0
  -- triangles at one point outside agree
  have hsame : ∀ {a b : Finset E} {q : E}, a ∈ T' → b ∈ T' → q ∈ convexHull ℝ (a : Set E) →
      q ∈ convexHull ℝ (b : Set E) → q ∉ body K x → R a = R b := by
    intro a b q ha hb hqa hqb hq
    rcases eq_or_ne a b with rfl | hne
    · rfl
    have hi : q ∈ convexHull ℝ ((a ∩ b : Finset E) : Set E) := by
      simpa using h.embedded.convexHull_inter a ha b hb ⟨by simpa using hqa, by simpa using hqb⟩
    have h2 : (a ∩ b).card ≤ 2 := Nat.le_of_lt_succ ((card_lt_card
      ((Finset.ssubset_iff_of_subset inter_subset_left).2 (not_subset.1 fun hsub => hne
        (eq_of_subset_of_card_le (fun z hz => (mem_inter.1 (hsub hz)).2)
          (by rw [h.embedded.card_eq a ha, h.embedded.card_eq b hb]))))).trans_eq
            (h.embedded.card_eq a ha))
    rcases h2.eq_or_lt with h2 | h2
    · have hd := mem_edges_of_subset ha h2 inter_subset_left
      exact hstep ha hb hd inter_subset_left inter_subset_right (hzero hd hi hq)
    obtain ⟨v, hv⟩ : (a ∩ b).Nonempty := by
      by_contra h0
      simp [not_nonempty_iff_eq_empty.1 h0] at hi
    have hiv : a ∩ b = {v} := eq_singleton_iff_unique_mem.2
      ⟨hv, fun z hz => card_le_one.1 (Nat.le_of_lt_succ h2) z hz v hv⟩
    obtain rfl : q = v := by simpa [hiv] using hi
    obtain ⟨hva, hvb⟩ := mem_inter.1 hv
    have hchain : ∀ z, Relation.ReflTransGen (Adj T' (q ∈ ·)) a z → R a = R z := fun z hz => by
      induction hz with
      | refl => rfl
      | tail _ hadj ih =>
        obtain ⟨hm, hn, d, hd, hqd, hdm, hdn⟩ := hadj
        exact ih.trans (hstep hm hn hd hdm hdn (hzero hd (subset_convexHull ℝ _ hqd) hq))
    exact hchain b (h.disc.star_connected q a ha hva b hb hvb)
  obtain ⟨hqt, hqb⟩ := h.centre_notMem_body ht hout
  obtain ⟨S, hS, hSc, hqS, r, hrS, hrr⟩ :=
    hr _ (h.support_eq ▸ mem_support.2 ⟨t, ht, hqt⟩) hqb
  let val : E → ZMod 2 := fun q =>
    if hq : ∃ t ∈ T', q ∈ convexHull ℝ (t : Set E) then R hq.choose else 0
  have hval : ∀ {q : E} {t : Finset E}, t ∈ T' → q ∈ convexHull ℝ (t : Set E) → q ∉ body K x →
      val q = R t := fun {q t} ht hqt hq => by
    have hex : ∃ t ∈ T', q ∈ convexHull ℝ (t : Set E) := ⟨t, ht, hqt⟩
    simp only [val, dif_pos hex]
    exact hsame hex.choose_spec.1 ht hex.choose_spec.2 hqt hq
  have hloc : ∀ q ∈ S, ∀ᶠ q' in 𝓝[S] q, val q' = val q := by
    intro q hq
    let A : Set E := ⋃ t ∈ T'.filter fun t : Finset E => q ∉ convexHull ℝ (t : Set E),
      convexHull ℝ (t : Set E)
    have hA : IsClosed A := isClosed_biUnion_finset fun t _ =>
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hA.isOpen_compl.mem_nhds (show q ∉ A by simp [A]))] with q' hq' hq'A
    obtain ⟨t', ht', hq't⟩ := mem_support.1 (h.support_eq.symm ▸ (hS hq').1)
    have hqt' : q ∈ convexHull ℝ (t' : Set E) :=
      by_contra fun hn => hq'A (Set.mem_biUnion (mem_filter.2 ⟨ht', hn⟩) hq't)
    rw [hval ht' hq't (hS hq').2, hval ht' hqt' (hS hq).2]
  have hconst : val (∑ v ∈ t, (3 : ℝ)⁻¹ • v) = val r := by
    let : TopologicalSpace (ZMod 2) := ⊥
    have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    exact hSc.constant (fun q hq => tendsto_nhds_of_eventually_eq (hloc q hq)) hqS hrS
  rw [← hval ht hqt hqb, hconst]
  obtain ⟨d, hd, hrd⟩ := mem_rimSet.1 (h.rimSet_eq.symm ▸ hrr)
  obtain ⟨hde, hdeg⟩ := mem_boundary.1 hd
  obtain ⟨t', hfil⟩ := card_eq_one.1 hdeg
  obtain ⟨ht', hdt⟩ := mem_filter.1 (hfil ▸ mem_singleton_self t' : t' ∈ T'.filter (d ⊆ ·))
  rw [hval ht' (convexHull_mono (coe_subset.2 hdt) hrd) (hS hrS).2]
  have h0 := hzero hde hrd (hS hrS).2
  rwa [coboundary, hfil, sum_singleton] at h0

/-- The pattern of a cut disc whose parts outside the complex reach the rim is acyclic. -/
theorem isAcyclic_pattern (hr : ReachesRim K x T) : h.pattern.IsAcyclic := by
  classical
  intro c hc
  obtain ⟨R, hR⟩ := h.acyclic _ (h.edgeSum_edgeChain hc)
  let inTet : Finset V → Finset E → Prop := fun s t => ∀ u ∈ t, u ∈ convexHull ℝ (x '' (s : Set V))
  let g : Finset V → Finset E → ZMod 2 := fun s =>
    coboundary T' fun t => if inTet s t then R t else 0
  -- where the part in one tetrahedron lives
  have hgs : ∀ {s : Finset V} {d : Finset E}, g s d ≠ 0 →
      ∀ u ∈ d, u ∈ convexHull ℝ (x '' (s : Set V)) := fun {s d} hne u hu => by
    obtain ⟨t, ht, htne⟩ := exists_ne_zero_of_sum_ne_zero hne
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at htne
    exact htne.1 u ((mem_filter.1 ht).2 hu)
  have hg0 : ∀ s ∈ K.tets, ∀ d ∈ edges T', (∀ F ∈ K.triangles, ¬OnFace x F d) → g s d = 0 := by
    intro s hs d hd hno
    by_contra hne
    refine hne ?_
    have : g s d = coboundary T' R d := sum_congr rfl fun t ht => if_pos
      (h.subset_tet_of_edge hs (hgs hne) hno (mem_filter.1 ht).1 (mem_filter.1 ht).2)
    rw [this, hR d hd, edgeChain_eq_zero hno]
  have hgF : ∀ s ∈ K.tets, ∀ F ∈ K.triangles, ¬F ⊆ s → ∀ d ∈ edges T', OnFace x F d →
      g s d = 0 := fun s hs F hF hFs d hd hdF =>
    by_contra fun hne => hFs (h.subset_of_onFace hs hd hF hdF (hgs hne))
  have hgsum : ∀ d ∈ edges T', ∑ s ∈ K.tets, g s d = edgeChain K x T' c d := by
    intro d hd
    rw [← hR d hd]
    simp only [g, coboundary]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    by_cases hin : ∃ s ∈ K.tets, inTet s t
    · obtain ⟨s, hs, hst⟩ := hin
      rw [sum_eq_single_of_mem s hs fun s' hs' hne => if_neg fun hst' =>
        hne (h.eq_of_subset_tet hs' hs (mem_filter.1 ht).1 hst' hst), if_pos hst]
    · push Not at hin
      rw [sum_eq_zero fun s hs => if_neg (hin s hs),
        h.eq_zero_of_reachesRim hr hR (mem_filter.1 ht).1 hin]
  -- the sum at a vertex, face by face
  have hgv : ∀ s ∈ K.tets, ∀ v, ∑ F ∈ facesAt K x v, ∑ u ∈ faceNbrs x T' F v, g s {v, u} = 0 :=
    fun s hs v => by
      rw [← h.edgeSum_eq_sum_faces (hg0 s hs)]
      exact edgeSum_coboundary h.embedded.card_eq _ v
  let cs : Finset V → Finset V → Finset V × ℤ → ZMod 2 := fun s F y =>
    if h.pattern.IsIncidence F y ∧ F ⊆ s then
      ∑ u ∈ faceNbrs x T' F (pointOf x T' y), g s {pointOf x T' y, u}
    else 0
  have hpt : ∀ {F : Finset V} {y : Finset V × ℤ}, h.pattern.IsIncidence F y →
      ∃ a : faceVerts x T' F, a.1 = pointOf x T' y ∧ (faceNbrs x T' F a).card = 1 := by
    rintro F y ⟨hF, hy, hyF⟩
    obtain ⟨a, ha, har⟩ := exists_onRim hy hyF
    rcases h.card_cast_eq hF a with ⟨h1, -⟩ | ⟨-, h2⟩
    exacts [⟨a, ha, h1⟩, absurd har h2]
  have honF : ∀ {F : Finset V} {a : faceVerts x T' F} {u : E}, u ∈ faceNbrs x T' F a →
      OnFace x F {a.1, u} := fun {F a u} hu w hw => by
    rcases mem_insert.1 hw with rfl | hw
    exacts [(mem_faceVerts.1 a.2).2, mem_singleton.1 hw ▸ (mem_faceNbrs.1 hu).2]
  -- along an arc the part in a tetrahedron is constant
  have hpartner : ∀ s ∈ K.tets, ∀ F y, h.pattern.IsIncidence F y → F ⊆ s →
      cs s F (h.pattern.partner F y) = cs s F y := by
    intro s hs F y hi hFs
    obtain ⟨hF, hy, hyF⟩ := hi
    obtain ⟨hz, hzF, a, b, ha, hb, -, hab⟩ := h.arcEnd_spec hF hy hyF
    have hzi : h.pattern.IsIncidence F (h.pattern.partner F y) := ⟨hF, hz, hzF⟩
    set γ := ∑ u ∈ faceNbrs x T' F a, g s {a.1, u} with hγ
    have key : ∀ w : faceVerts x T' F, (faceGraph x T' F).Reachable a w →
        ∀ u ∈ faceNbrs x T' F w, g s {w.1, u} = γ := by
      intro w haw
      rw [SimpleGraph.reachable_iff_reflTransGen] at haw
      induction haw with
      | refl =>
        intro u hu
        obtain ⟨a', ha', h1⟩ := hpt ⟨hF, hy, hyF⟩
        obtain rfl : a' = a := Subtype.ext (ha'.trans ha.symm)
        obtain ⟨u₀, hu₀⟩ := card_eq_one.1 h1
        rw [hγ, hu₀, sum_singleton, show u = u₀ by simpa [hu₀] using hu]
      | @tail v w _ hvw ih =>
        intro u hu
        have hvn : v.1 ∈ faceNbrs x T' F w :=
          mem_faceNbrs.2 ⟨(hvw.symm : (faceGraph x T' F).Adj w v), (mem_faceVerts.1 v.2).2⟩
        have hwn : w.1 ∈ faceNbrs x T' F v :=
          mem_faceNbrs.2 ⟨hvw, (mem_faceVerts.1 w.2).2⟩
        have hprev : g s {w.1, v.1} = γ := by
          rw [pair_comm]; exact ih _ hwn
        rcases h.card_cast_eq hF w with ⟨h1, -⟩ | ⟨h2, hnr⟩
        · obtain rfl : u = v.1 := card_le_one.1 h1.le u hu v.1 hvn
          exact hprev
        rcases eq_or_ne u v.1 with rfl | hne
        · exact hprev
        have hsum : ∑ u ∈ faceNbrs x T' F w, g s {w.1, u} = 0 := by
          refine Eq.trans (Eq.symm ?_) (hgv s hs w.1)
          refine sum_eq_single_of_mem F (mem_facesAt.2 ⟨hF, (mem_faceVerts.1 w.2).2⟩)
            fun G hG hGF => ?_
          obtain ⟨hG, hwG⟩ := mem_facesAt.1 hG
          exfalso
          obtain ⟨t, ht, hFt, hF3⟩ := K.mem_triangles.1 hF
          obtain ⟨t', ht', hGt, hG3⟩ := K.mem_triangles.1 hG
          have hwi := hK.convexHull_inter ht ht' hFt hGt ⟨(mem_faceVerts.1 w.2).2, hwG⟩
          have h2' : (F ∩ G).card ≤ 2 := Nat.le_of_lt_succ ((card_lt_card
            ((Finset.ssubset_iff_of_subset inter_subset_left).2 (not_subset.1 fun hsub =>
              hGF (eq_of_subset_of_card_le (fun z hz => (mem_inter.1 (hsub hz)).2)
                (by omega)).symm))).trans_eq hF3)
          obtain ⟨e, hie, heF, he2⟩ := exists_subsuperset_card_eq
            (inter_subset_left : F ∩ G ⊆ F) h2' (by omega)
          exact hnr ⟨e, heF, he2, convexHull_mono (Set.image_mono (coe_subset.2 hie)) hwi⟩
        have hpair : faceNbrs x T' F w = {v.1, u} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hvn, hu]) (by rw [h2, card_pair (Ne.symm hne)])).symm
        rw [hpair, sum_pair (Ne.symm hne)] at hsum
        rw [← CharTwo.add_eq_zero.1 hsum]
        exact hprev
    obtain ⟨b', hb', h1⟩ := hpt hzi
    obtain rfl : b' = b := Subtype.ext (hb'.trans hb.symm)
    obtain ⟨u, hu⟩ := card_eq_one.1 h1
    simp only [cs]
    rw [if_pos ⟨hzi, hFs⟩, if_pos ⟨⟨hF, hy, hyF⟩, hFs⟩, ← hb', ← ha, hu, sum_singleton]
    exact key _ hab u (by simp [hu])
  have hcyc : ∀ s ∈ K.tets, cs s ∈ h.pattern.cyclesIn s := by
    intro s hs
    refine ⟨⟨⟨fun F y hi => if_neg fun e => hi e.1, fun F y hi => ?_⟩, ?_⟩,
      fun F y hFs => if_neg fun e => hFs e.2⟩
    · by_cases hFs : F ⊆ s
      · exact hpartner s hs F y hi hFs
      · simp [cs, hFs]
    refine LinearMap.mem_ker.2 (funext fun y => ?_)
    change ∑ F ∈ K.trianglesAt y.1, cs s F y = 0
    by_cases hy : y ∈ h.pattern.pts
    swap
    · exact sum_eq_zero fun F _ => if_neg fun e => hy e.1.2.1
    obtain ⟨hv, -⟩ := pointOf_spec hy
    obtain ⟨hvV, hve⟩ := mem_faceVerts.1 hv
    refine Eq.trans ?_ (hgv s hs (pointOf x T' y))
    rw [h.filter_faces_eq (mem_edgePoints.1 hy).1 hvV hve]
    refine sum_congr rfl fun F hF => ?_
    obtain ⟨hF, hyF⟩ := mem_filter.1 hF
    by_cases hFs : F ⊆ s
    · exact if_pos ⟨⟨hF, hy, hyF⟩, hFs⟩
    · rw [show cs s F y = 0 from if_neg fun e => hFs e.2]
      refine (sum_eq_zero fun u hu => ?_).symm
      refine hgF s hs F hF hFs _ (mem_faceNbrs.1 hu).1 fun w hw => ?_
      rcases mem_insert.1 hw with rfl | hw
      exacts [convexHull_mono (Set.image_mono (coe_subset.2 hyF)) hve,
        mem_singleton.1 hw ▸ (mem_faceNbrs.1 hu).2]
  have hsum : ∑ s ∈ K.tets, cs s = c := by
    funext F y
    simp only [Finset.sum_apply]
    by_cases hi : h.pattern.IsIncidence F y
    swap
    · rw [hc.1.1 F y hi, sum_eq_zero fun s _ => if_neg fun e => hi e.1]
    obtain ⟨a, ha, h1⟩ := hpt hi
    obtain ⟨u, hu⟩ := card_eq_one.1 h1
    have humem : u ∈ faceNbrs x T' F a := by simp [hu]
    have hd := (mem_faceNbrs.1 humem).1
    obtain ⟨hF, hy, hyF⟩ := hi
    have : ∀ s ∈ K.tets, cs s F y = g s {a.1, u} := fun s hs => by
      simp only [cs]
      by_cases hFs : F ⊆ s
      · rw [if_pos ⟨⟨hF, hy, hyF⟩, hFs⟩, ← ha, hu, sum_singleton]
      · rw [if_neg fun e => hFs e.2, hgF s hs F hF hFs _ hd (honF humem)]
    rw [sum_congr rfl this, hgsum _ hd, h.edgeChain_eq hc.1 hF hd (honF humem)]
    exact h.arcValue_eq hc.1 hF hy hyF ha (SimpleGraph.Reachable.refl a)
  rw [← hsum]
  exact Submodule.sum_mem _ fun s hs => Submodule.mem_iSup_of_mem s
    (Submodule.mem_iSup_of_mem hs (hcyc s hs))

end IsCutDisc

end Canon.DiscPattern
