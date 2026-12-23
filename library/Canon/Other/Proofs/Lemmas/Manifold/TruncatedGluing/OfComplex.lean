import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The gluing of an ordered complex with ideal vertices

An oriented singular 3-manifold with a set of ideal vertices is a gluing of its tetrahedra, each
face glued to the one with which it shares a triangle. When the links of the vertices are
connected, the simplices of the gluing are those of the complex and its glued space is the part of
the realisation left by cutting off the ideal vertices.

## Main definitions

* `Canon.TruncatedGluing.idealSpace`, `Canon.TruncatedGluing.truncationSet`: the truncated
  realisation and the triangles left by the cuts.
* `Canon.TruncatedGluing.gluingOfComplex`: the gluing.
* `Canon.TruncatedGluing.vertexEquiv`, `interiorVertexEquiv`, `edgeEquiv`, `faceEquiv`: its
  simplices.
* `Canon.TruncatedGluing.gluedHomeomorph`: its glued space.
-/

noncomputable section

open Set Function Finset

namespace Canon.TruncatedGluing

variable {V : Type} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V) (I : Set V)

/-- The realisation with the ideal vertices cut off, each where its barycentric coordinate
is `2/3`. -/
def idealSpace : Set (ChainMail.Space S) := {x | ∀ i ∈ I, x.1 i ≤ 2 / 3}

/-- The points where the ideal vertices are cut off. -/
def truncationSet : Set (ChainMail.Space S) :=
  {x | x ∈ idealSpace S I ∧ ∃ i ∈ I, x.1 i = 2 / 3}

/-- The other face on the triangle of a face of a tetrahedron. -/
def coface (f : S.Simplex 3 × Fin 4) : S.Simplex 3 × Fin 4 :=
  (S.existsUnique_coface (f.1.face f.2) (-S.inducedSign f)).choose

variable {S} {I}

theorem face_coface (f : S.Simplex 3 × Fin 4) :
    (coface S f).1.face (coface S f).2 = f.1.face f.2 :=
  (S.existsUnique_coface (f.1.face f.2) (-S.inducedSign f)).choose_spec.1.1

theorem inducedSign_coface (f : S.Simplex 3 × Fin 4) :
    S.inducedSign (coface S f) = -S.inducedSign f :=
  (S.existsUnique_coface (f.1.face f.2) (-S.inducedSign f)).choose_spec.1.2

/-- A face with the same triangle and the opposite sign is the coface. -/
theorem eq_coface {f g : S.Simplex 3 × Fin 4} (hf : g.1.face g.2 = f.1.face f.2)
    (hs : S.inducedSign g = -S.inducedSign f) : g = coface S f :=
  (S.existsUnique_coface (f.1.face f.2) (-S.inducedSign f)).choose_spec.2 g ⟨hf, hs⟩

theorem coface_coface (f : S.Simplex 3 × Fin 4) : coface S (coface S f) = f :=
  (eq_coface (face_coface f).symm (by rw [inducedSign_coface, neg_neg])).symm

theorem coface_ne (f : S.Simplex 3 × Fin 4) : coface S f ≠ f := fun h => by
  have h' := inducedSign_coface f
  rw [h] at h'
  rcases Int.units_eq_one_or (S.inducedSign f) with e | e <;> rw [e] at h' <;>
    exact absurd h' (by decide)

variable (S) in
/-- The map of vertices of a face onto its coface. -/
def cofacePerm (f : S.Simplex 3 × Fin 4) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv' f.2).trans (finSuccEquiv' (coface S f).2).symm

theorem cofacePerm_opposite (f : S.Simplex 3 × Fin 4) : cofacePerm S f f.2 = (coface S f).2 := by
  simp [cofacePerm]

theorem cofacePerm_coface (f : S.Simplex 3 × Fin 4) :
    cofacePerm S (coface S f) = (cofacePerm S f).symm := by
  rw [cofacePerm, coface_coface]
  exact Equiv.ext fun _ => rfl

/-- Glued corners are one vertex of the complex. -/
theorem coface_vertex (f : S.Simplex 3 × Fin 4) {v : Fin 4} (hv : v ≠ f.2) :
    (coface S f).1.1 (cofacePerm S f v) = f.1.1 v := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hv
  rw [show cofacePerm S f (f.2.succAbove l) = (coface S f).2.succAbove l by simp [cofacePerm]]
  exact congrArg (fun s : S.Simplex 2 => s.1 l) (face_coface f)

/-- A set of vertices of a tetrahedron that misses a vertex lies in the coface at it. -/
theorem subset_coface {t : S.Simplex 3} {s : Finset V} (ht : s ⊆ t.vertices) {i : Fin 4}
    (hi : t.1 i ∉ s) :
    s ⊆ (coface S (t, i)).1.vertices ∧
      (coface S (t, i)).1.1 (coface S (t, i)).2 ∉ s := by
  have h : s ⊆ (coface S (t, i)).1.vertices.erase
      ((coface S (t, i)).1.1 (coface S (t, i)).2) := by
    rw [← OrderedSimplicialComplex.Simplex.vertices_face, face_coface,
      OrderedSimplicialComplex.Simplex.vertices_face]
    exact fun v hv => Finset.mem_erase.2 ⟨fun e => hi (e ▸ hv), ht hv⟩
  exact ⟨fun v hv => Finset.mem_of_mem_erase (h hv), fun hj => Finset.notMem_erase _ _ (h hj)⟩

/-- A face with at least two vertices lies in a tetrahedron. -/
theorem exists_tetrahedron {s : Finset V} (hs : s ∈ S.faces) (h2 : 2 ≤ s.card) :
    ∃ t : S.Simplex 3, s ⊆ t.vertices := by
  induction hk : 4 - s.card generalizing s with
  | zero =>
    have h4 : s.card = 4 := le_antisymm (S.isSingularManifold.card_le s hs) (by omega)
    obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex
      (K := S.toOrderedSimplicialComplex)
      (n := 3) hs h4
    exact ⟨t, ht.ge⟩
  | succ k ih =>
    obtain ⟨v, hv, hf⟩ :
        (SimplicialComplex.linkVertices S.toAbstractSimplicialComplex s).Nonempty := by
      rcases (show s.card = 2 ∨ s.card = 3 by omega) with h | h
      · obtain ⟨v⟩ := (S.isSingularManifold.edge_link_connected s hs h).nonempty
        exact ⟨v, v.2⟩
      · exact Set.nonempty_of_ncard_ne_zero
          (by rw [S.isSingularManifold.triangle_link s hs h]; omega)
    obtain ⟨t, ht⟩ := ih hf (by rw [Finset.card_insert_of_notMem hv]; omega)
      (by rw [Finset.card_insert_of_notMem hv]; omega)
    exact ⟨t, (Finset.subset_insert v s).trans ht⟩

/-- A face with at least two vertices, or any one when the link of a vertex is non-empty, lies in a
tetrahedron. -/
theorem exists_tetrahedron_of_linked
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    {s : Finset V} (hs : s ∈ S.faces) : ∃ t : S.Simplex 3, s ⊆ t.vertices := by
  rcases le_or_gt 2 s.card with h | h
  · exact exists_tetrahedron hs h
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega)
    (S.toAbstractSimplicialComplex.isRelLowerSet_faces hs).1.card_pos)
  obtain ⟨⟨w, hw, hf⟩⟩ := (hlink v).nonempty
  obtain ⟨t, ht⟩ := exists_tetrahedron hf (by rw [Finset.card_insert_of_notMem hw]; simp)
  exact ⟨t, (Finset.subset_insert w _).trans ht⟩

theorem exists_notMem {t : S.Simplex 3} {s : Finset V} (h : s.card < 4) : ∃ i, t.1 i ∉ s := by
  by_contra! hc
  have := Finset.card_le_card (s := t.vertices) (t := s) fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact hc i
  rw [t.card_vertices] at this
  omega

/-- A property passing across the faces that contain a set of at least three vertices holds at all
the tetrahedra round it. -/
theorem forall_tetrahedron_of_three {s : Finset V} (h3 : 3 ≤ s.card) (P : S.Simplex 3 → Prop)
    (step : ∀ t i, s ⊆ t.vertices → t.1 i ∉ s → P t → P (coface S (t, i)).1)
    {t t' : S.Simplex 3}
    (ht : s ⊆ t.vertices) (ht' : s ⊆ t'.vertices) (hP : P t) : P t' := by
  rcases (Finset.card_le_card ht).eq_or_lt with h | h
  · have e : t = t' := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (((Finset.eq_of_subset_of_card_le ht h.ge).symm).trans
        (Finset.eq_of_subset_of_card_le ht' (by rw [h, t.card_vertices, t'.card_vertices])))
    exact e ▸ hP
  rw [t.card_vertices] at h
  have face_eq : ∀ (u : S.Simplex 3) (k : Fin 4), s ⊆ u.vertices → u.1 k ∉ s →
      (u.face k).vertices = s := fun u k hu hk => by
    rw [OrderedSimplicialComplex.Simplex.vertices_face]
    refine (Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_erase.2
      ⟨fun e => hk (by rwa [e] at hv), hu hv⟩) ?_).symm
    have hc := Finset.card_erase_of_mem (s := u.vertices) (a := u.1 k)
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    rw [u.card_vertices] at hc
    rw [hc]
    omega
  obtain ⟨i, hi⟩ := exists_notMem (t := t) h
  obtain ⟨j, hj⟩ := exists_notMem (t := t') h
  have hf : t'.face j = t.face i := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    ((face_eq t' j ht' hj).trans (face_eq t i ht hi).symm)
  by_cases hs : S.inducedSign (t', j) = S.inducedSign (t, i)
  · have e : (t', j) = (t, i) :=
      (S.existsUnique_coface (t.face i) (S.inducedSign (t, i))).unique ⟨hf, hs⟩ ⟨rfl, rfl⟩
    obtain rfl : t' = t := congrArg Prod.fst e
    exact hP
  · have e : (t', j) = coface S (t, i) :=
      eq_coface (f := (t, i)) (g := (t', j)) hf (Int.units_ne_iff_eq_neg.1 hs)
    obtain rfl : t' = (coface S (t, i)).1 := congrArg Prod.fst e
    exact step t i ht hi hP

/-- A property passing across the faces that contain a set with connected link holds at all the
tetrahedra round it when it does so round the sets that are one larger. -/
theorem forall_tetrahedron_of_connected {s : Finset V} (h2 : s.card ≤ 2)
    (hconn : (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex s).Connected)
    (P : S.Simplex 3 → Prop)
    (hP' : ∀ u ∉ s, ∀ t t', insert u s ⊆ OrderedSimplicialComplex.Simplex.vertices t →
      insert u s ⊆ OrderedSimplicialComplex.Simplex.vertices t' → P t → P t')
    {t t' : S.Simplex 3} (ht : s ⊆ t.vertices) (ht' : s ⊆ t'.vertices) (hP : P t) : P t' := by
  have mem : ∀ u : S.Simplex 3, s ⊆ u.vertices →
      ∃ w : SimplicialComplex.linkVertices S.toAbstractSimplicialComplex s,
        insert w.1 s ⊆ u.vertices := by
    intro u hu
    obtain ⟨i, hi⟩ := exists_notMem (t := u) (s := s) (by omega)
    have hsub : insert (u.1 i) s ⊆ u.vertices :=
      Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hu
    exact ⟨⟨_, hi, (S.isRelLowerSet_faces u.2.2).2 hsub (Finset.insert_nonempty _ _)⟩, hsub⟩
  obtain ⟨a, ha⟩ := mem t ht
  obtain ⟨b, hb⟩ := mem t' ht'
  obtain ⟨p⟩ := hconn.preconnected a b
  suffices key : ∀ u v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex s).Walk u v →
      ∀ t t', insert u.1 s ⊆ OrderedSimplicialComplex.Simplex.vertices t →
        insert v.1 s ⊆ OrderedSimplicialComplex.Simplex.vertices t' → P t → P t' from
    key a b p t t' ha hb hP
  intro u v p
  induction p with
  | @nil u => exact fun t t' => hP' u.1 u.2.1 t t'
  | @cons u v w h _ ih =>
    intro t t' hu hw hPt
    rw [SimplicialComplex.linkGraph, SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, hf⟩ := h
    have hf' : insert u.1 (insert v.1 s) ∈ S.faces := hf.elim id fun e => by
      rwa [Finset.insert_comm] at e
    obtain ⟨t₁, ht₁⟩ := exists_tetrahedron hf' (by
      rw [Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.2 hne, u.2.1]),
        Finset.card_insert_of_notMem v.2.1]
      omega)
    have hv₁ : insert v.1 s ⊆ t₁.vertices := (Finset.subset_insert _ _).trans ht₁
    exact ih t₁ t' hv₁ hw (hP' u.1 u.2.1 t t₁ hu
      ((Finset.insert_subset_insert _ (Finset.subset_insert _ _)).trans ht₁) hPt)

/-- A property passing across the faces that contain a set of at least two vertices holds at all
the tetrahedra round it. -/
theorem forall_tetrahedron_of_two {s : Finset V} (h2 : 2 ≤ s.card) (P : S.Simplex 3 → Prop)
    (step : ∀ t i, s ⊆ t.vertices → t.1 i ∉ s → P t → P (coface S (t, i)).1)
    {t t' : S.Simplex 3}
    (ht : s ⊆ t.vertices) (ht' : s ⊆ t'.vertices) (hP : P t) : P t' := by
  rcases h2.eq_or_lt with h | h
  · have hs : s.Nonempty := Finset.card_pos.1 (by omega)
    refine forall_tetrahedron_of_connected h.ge (S.isSingularManifold.edge_link_connected s
      ((S.isRelLowerSet_faces t.2.2).2 ht hs) h.symm) P
      (fun u hu t t' => forall_tetrahedron_of_three
        (by rw [Finset.card_insert_of_notMem hu]; omega) P
        fun t i hsub hi => step t i ((Finset.subset_insert u s).trans hsub)
          fun e => hi (Finset.mem_insert_of_mem e)) ht ht' hP
  · exact forall_tetrahedron_of_three h P step ht ht' hP

/-- With connected vertex links, a property passing across the faces that contain a non-empty set
of vertices holds at all the tetrahedra round it. -/
theorem forall_tetrahedron
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    {s : Finset V} (hs : s.Nonempty) (P : S.Simplex 3 → Prop)
    (step : ∀ t i, s ⊆ t.vertices → t.1 i ∉ s → P t → P (coface S (t, i)).1)
    {t t' : S.Simplex 3}
    (ht : s ⊆ t.vertices) (ht' : s ⊆ t'.vertices) (hP : P t) : P t' := by
  rcases le_or_gt 2 s.card with h | h
  · exact forall_tetrahedron_of_two h P step ht ht' hP
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega) hs.card_pos)
  exact forall_tetrahedron_of_connected (by simp) (hlink v) P
    (fun u hu t t' => forall_tetrahedron_of_two
      (by rw [Finset.card_insert_of_notMem hu]; simp) P
      fun t i hsub hi => step t i ((Finset.subset_insert u _).trans hsub)
        fun e => hi (Finset.mem_insert_of_mem e)) ht ht' hP

variable (S I) in
/-- The tetrahedra of the complex, truncated at the ideal vertices and glued along their common
triangles. -/
abbrev gluingOfComplex : TetrahedralGluing where
  Tetrahedron := S.Simplex 3
  partner := coface S
  vertexMap := cofacePerm S
  partner_partner := coface_coface
  partner_ne := coface_ne
  vertexMap_opposite := cofacePerm_opposite
  vertexMap_partner := cofacePerm_coface
  IsIdealCorner t v := t.1 v ∈ I
  isIdealCorner_glue f v hv := by rw [coface_vertex f hv]

/-- The vertex of the complex at a vertex of the gluing. -/
def vertexOf : (gluingOfComplex S I).Vertex → V :=
  Quot.lift (fun a => a.1.1 a.2) fun a b => by
    rintro ⟨i, hi, rfl⟩
    exact (coface_vertex (a.1, i) (Ne.symm hi)).symm

theorem vertexOf_bijective
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    Bijective (vertexOf (S := S) (I := I)) := by
  refine ⟨fun x y => ?_, fun v => ?_⟩
  · induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    intro h
    replace h : a.1.1 a.2 = b.1.1 b.2 := h
    refine forall_tetrahedron hlink (Finset.singleton_nonempty (a.1.1 a.2))
      (fun t => ∀ c, t.1 c = a.1.1 a.2 → (gluingOfComplex S I).vertex a.1 a.2 =
        (gluingOfComplex S I).vertex t c) (fun t i ht hi hP c hc => ?_)
      (t := a.1) (t' := b.1)
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (Finset.singleton_subset_iff.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (fun c hc => by rw [a.1.injective hc]) b.2 h.symm
    obtain ⟨d, rfl⟩ := (cofacePerm S (t, i)).surjective c
    have hdi : d ≠ i := by
      rintro rfl
      rw [cofacePerm_opposite (t, d)] at hc
      exact (subset_coface ht hi).2 (Finset.mem_singleton.2 hc)
    exact (hP d ((coface_vertex (t, i) hdi).symm.trans hc)).trans
      (Quot.sound ⟨i, hdi.symm, rfl⟩)
  · obtain ⟨⟨w, hw, hf⟩⟩ := (hlink v).nonempty
    obtain ⟨t, ht⟩ := exists_tetrahedron hf (by rw [Finset.card_insert_of_notMem hw]; simp)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    exact ⟨(gluingOfComplex S I).vertex t i, hi⟩

/-- A vertex of the gluing is ideal exactly when it is an ideal vertex of the complex. -/
theorem isIdeal_iff_vertexOf_mem (x : (gluingOfComplex S I).Vertex) :
    x.IsIdeal ↔ vertexOf x ∈ I := by
  induction x using Quot.ind with | mk a => ?_
  exact (gluingOfComplex S I).isIdeal_vertex_iff a.1 a.2

/-- The vertices of the gluing are those of the complex. -/
def vertexEquiv
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    (gluingOfComplex S I).Vertex ≃ V :=
  Equiv.ofBijective _ (vertexOf_bijective hlink)

theorem vertexEquiv_vertex
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (t : S.Simplex 3) (v : Fin 4) :
    vertexEquiv hlink ((gluingOfComplex S I).vertex t v) = t.1 v := rfl

/-- The interior vertices of the gluing are the vertices that are not ideal. -/
def interiorVertexEquiv
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    (gluingOfComplex S I).InteriorVertex ≃ {v : V // v ∉ I} :=
  (vertexEquiv hlink).subtypeEquiv fun x => not_congr (isIdeal_iff_vertexOf_mem x)

theorem inf_lt_sup_of_not_isDiag (z : TetrahedralGluing.LocalEdge) : z.1.inf < z.1.sup := by
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | h a b =>
    simp only [Sym2.mk_isDiag_iff] at hz
    simpa using inf_lt_sup.2 hz

/-- An edge of a tetrahedron as a simplex of the complex. -/
def localEdge (t : S.Simplex 3) (z : TetrahedralGluing.LocalEdge) : S.Simplex 1 :=
  t.edge z.1.inf z.1.sup (inf_lt_sup_of_not_isDiag z)

theorem mem_localEdge {t : S.Simplex 3} {z : TetrahedralGluing.LocalEdge} {v : V} :
    v ∈ (localEdge t z).vertices ↔ ∃ a ∈ z.1, t.1 a = v := by
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | h a b =>
    simp only [localEdge, OrderedSimplicialComplex.Simplex.edge,
      OrderedSimplicialComplex.Simplex.vertices, Finset.mem_image, Finset.mem_univ, true_and,
      Sym2.mem_iff]
    rcases le_total a b with h | h <;> simp [Fin.exists_fin_two, h, or_comm, eq_comm]

/-- The simplex of the complex at an edge of the gluing. -/
def edgeOf : (gluingOfComplex S I).Edge → S.Simplex 1 :=
  Quot.lift (fun a => localEdge a.1 a.2) fun a b => by
    rintro ⟨i, hi, h1, h2⟩
    refine OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun v => ?_)
    rw [mem_localEdge, mem_localEdge, h1, h2]
    simp only [Sym2.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun c => and_congr_right fun hc => ?_
    show a.1.1 c = v ↔ (coface S (a.1, i)).1.1 (cofacePerm S (a.1, i) c) = v
    rw [coface_vertex (a.1, i) (v := c) (fun e => hi (by rw [show c = i from e] at hc; exact hc))]

theorem edgeOf_bijective : Bijective (edgeOf (S := S) (I := I)) := by
  refine ⟨fun x y => ?_, fun e => ?_⟩
  · induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    intro h
    replace h : localEdge a.1 a.2 = localEdge b.1 b.2 := h
    refine forall_tetrahedron_of_two (s := (localEdge a.1 a.2).vertices)
      (by rw [OrderedSimplicialComplex.Simplex.card_vertices])
      (fun t => ∀ z, localEdge t z = localEdge a.1 a.2 →
        (Quot.mk _ a : (gluingOfComplex S I).Edge) = Quot.mk _ (t, z))
      (fun t i ht hi hP z hz => ?_) (t := a.1) (t' := b.1) (fun v hv => ?_) (fun v hv => ?_)
      (fun z hz => ?_) b.2 h.symm
    · let z' : TetrahedralGluing.LocalEdge := ⟨z.1.map (cofacePerm S (t, i)).symm,
        fun hd => z.2 ((Sym2.isDiag_map (cofacePerm S (t, i)).symm.injective).1 hd)⟩
      have hzi : i ∉ z'.1 := fun hm => by
        obtain ⟨c, hc, hci⟩ := Sym2.mem_map.1 hm
        have : c = (coface S (t, i)).2 := by
          rw [← cofacePerm_opposite (t, i), ← (cofacePerm S (t, i)).apply_symm_apply c, hci]
        exact (subset_coface ht hi).2 (hz ▸ mem_localEdge.2 ⟨c, hc, congrArg _ this⟩)
      have hmap : z.1 = z'.1.map (cofacePerm S (t, i)) := by
        simp [z', Sym2.map_map]
      refine (hP z'
        (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun v => ?_))).trans
        (Quot.sound ⟨i, hzi, rfl, hmap⟩)
      rw [← hz, mem_localEdge, mem_localEdge, hmap]
      simp only [Sym2.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      rw [coface_vertex (t, i) (v := c) (fun e => hzi (by rw [show c = i from e] at hc; exact hc))]
    · obtain ⟨c, -, hc⟩ := mem_localEdge.1 hv
      exact hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c)
    · obtain ⟨c, -, hc⟩ := mem_localEdge.1 (h ▸ hv)
      exact hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c)
    · refine congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext (Sym2.ext fun c => ?_)))
      have hc := congrArg (fun e : S.Simplex 1 => a.1.1 c ∈ e.vertices) hz
      simp only [mem_localEdge, a.1.injective.eq_iff, exists_eq_right] at hc
      exact (iff_of_eq hc).symm
  · obtain ⟨t, ht⟩ := exists_tetrahedron e.2.2 (le_of_eq e.card_vertices.symm)
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (ht (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (ht (Finset.mem_image_of_mem _ (Finset.mem_univ 1)))
    have hab : a ≠ b := fun h => absurd (e.injective (ha.symm.trans (h ▸ hb))) (by decide)
    refine ⟨(gluingOfComplex S I).edge t a b hab,
      OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun v => ?_)⟩
    show v ∈ (localEdge t ⟨s(a, b), _⟩).vertices ↔ _
    rw [mem_localEdge]
    simp [OrderedSimplicialComplex.Simplex.vertices, Fin.exists_fin_two, ha, hb]

variable (S I) in
/-- The edges of the gluing are those of the complex. -/
def edgeEquiv : (gluingOfComplex S I).Edge ≃ S.Simplex 1 :=
  Equiv.ofBijective _ edgeOf_bijective

theorem edgeEquiv_edge (t : S.Simplex 3) {a b : Fin 4} (h : a < b) :
    edgeEquiv S I ((gluingOfComplex S I).edge t a b h.ne) = t.edge a b h := by
  show localEdge t ⟨s(a, b), by simpa using h.ne⟩ = _
  refine OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun v => ?_)
  rw [mem_localEdge]
  simp [OrderedSimplicialComplex.Simplex.edge, OrderedSimplicialComplex.Simplex.vertices,
    Fin.exists_fin_two]

/-- The triangle of the complex at a face of the gluing. -/
def faceOf : (gluingOfComplex S I).Face → S.Simplex 2 :=
  Quot.lift (fun f => f.1.face f.2) fun f g h => by
    subst h
    exact (face_coface f).symm

theorem faceOf_bijective : Bijective (faceOf (S := S) (I := I)) := by
  refine ⟨fun x y => ?_, fun s => ?_⟩
  · induction x using Quot.ind with | mk f => ?_
    induction y using Quot.ind with | mk g => ?_
    intro h
    replace h : f.1.face f.2 = g.1.face g.2 := h
    refine ((gluingOfComplex S I).face_eq_iff f g).2 ?_
    by_cases hs : S.inducedSign g = S.inducedSign f
    · exact Or.inl ((S.existsUnique_coface (f.1.face f.2) (S.inducedSign f)).unique
        ⟨h.symm, hs⟩ ⟨rfl, rfl⟩)
    · exact Or.inr (eq_coface h.symm (Int.units_ne_iff_eq_neg.1 hs))
  · obtain ⟨f, hf, -⟩ := (S.existsUnique_coface s 1).exists
    exact ⟨(gluingOfComplex S I).face f, hf⟩

variable (S I) in
/-- The faces of the gluing are the triangles of the complex. -/
def faceEquiv : (gluingOfComplex S I).Face ≃ S.Simplex 2 :=
  Equiv.ofBijective _ faceOf_bijective

theorem faceEquiv_face (f : S.Simplex 3 × Fin 4) :
    faceEquiv S I ((gluingOfComplex S I).face f) = f.1.face f.2 := rfl

/-- A point of a truncated tetrahedron in the realisation. -/
def pointOf (p : (gluingOfComplex S I).TruncatedPieces) : idealSpace S I :=
  ⟨p.1.1.toRealization p.1.2, fun v hv => by
    obtain ⟨⟨t, x⟩, hp⟩ := p
    by_cases hvt : v ∈ t.vertices
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hvt
      rw [OrderedSimplicialComplex.Simplex.toRealization_apply]
      exact hp k hv
    · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hvt]
      norm_num⟩

/-- A point whose weight at the vertex opposite a face vanishes is the same point seen from the
other tetrahedron at the face. -/
theorem toRealization_coface {t : S.Simplex 3} {i : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (hx : x i = 0) (hy : ∀ v, y (cofacePerm S (t, i) v) = x v) :
    (coface S (t, i)).1.toRealization y = t.toRealization x := by
  refine Subtype.ext (funext fun v => ?_)
  have hj : y (coface S (t, i)).2 = 0 := by rw [← cofacePerm_opposite (t, i), hy, hx]
  by_cases hv : v ∈ (coface S (t, i)).1.vertices
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c, rfl⟩ := (cofacePerm S (t, i)).surjective k
    rw [OrderedSimplicialComplex.Simplex.toRealization_apply, hy]
    by_cases hc : c = i
    · subst hc
      by_cases hvt : (coface S (t, c)).1.1 (cofacePerm S (t, c) c) ∈ t.vertices
      · obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hvt
        rw [← hd, OrderedSimplicialComplex.Simplex.toRealization_apply]
        by_cases hdc : d = c
        · rw [hdc]
        · rw [← coface_vertex (t, c) hdc] at hd
          exact absurd ((cofacePerm S (t, c)).injective ((coface S (t, c)).1.injective hd)) hdc
      · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hvt, hx]
    · rw [coface_vertex (t, i) hc, OrderedSimplicialComplex.Simplex.toRealization_apply]
  · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hv]
    by_cases hvt : v ∈ t.vertices
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hvt
      rw [OrderedSimplicialComplex.Simplex.toRealization_apply]
      by_cases hdi : d = i
      · rw [hdi, hx]
      · exact absurd (coface_vertex (t, i) hdi ▸
          Finset.mem_image_of_mem _ (Finset.mem_univ _)) hv
    · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hvt]

/-- The point of the realisation at a point of the glued space. -/
def gluedMap : (gluingOfComplex S I).GluedSpace → idealSpace S I :=
  Quot.lift pointOf fun p q => by
    rintro ⟨i, h0, h1, h2⟩
    refine Subtype.ext ?_
    show p.1.1.toRealization p.1.2 = q.1.1.toRealization q.1.2
    rw [h1]
    exact (toRealization_coface h0 h2).symm

theorem continuous_gluedMap : Continuous (gluedMap (S := S) (I := I)) := by
  refine continuous_quot_lift _ (Continuous.subtype_mk ?_ _)
  exact (continuous_sigma (f := fun z : Σ _ : S.Simplex 3, stdSimplex ℝ (Fin 4) =>
    z.1.toRealization z.2) fun t => t.toRealization.continuous).comp continuous_subtype_val

/-- The weights on a tetrahedron of a point of the realisation that lies in it. -/
theorem exists_toRealization_eq {t : S.Simplex 3} {y : ChainMail.Space S}
    (h : ∀ v, v ∉ t.vertices → y.1 v = 0) : ∃ x, t.toRealization x = y := by
  obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
  have hsum : ∑ k, y.1 (t.1 k) = 1 := by
    rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ t.vertices) fun v _ hv => h v hv]
    exact (Finset.sum_image fun a _ b _ e => t.injective e).symm
  refine ⟨⟨fun k => y.1 (t.1 k), fun k => hy.1.1 _, hsum⟩, Subtype.ext (funext fun v => ?_)⟩
  by_cases hv : v ∈ t.vertices
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    rw [OrderedSimplicialComplex.Simplex.toRealization_apply]
    rfl
  · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hv, h v hv]

theorem gluedMap_bijective
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    Bijective (gluedMap (S := S) (I := I)) := by
  refine ⟨fun x y => ?_, fun y => ?_⟩
  · induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => ?_
    intro h
    replace h : p.1.1.toRealization p.1.2 = q.1.1.toRealization q.1.2 := congrArg Subtype.val h
    set y : ChainMail.Space S := p.1.1.toRealization p.1.2
    let s : Finset V := Finset.univ.filter fun v => y.1 v ≠ 0
    have hsub : ∀ (t : S.Simplex 3) x, t.toRealization x = y → s ⊆ t.vertices :=
      fun t x e v hv =>
      by_contra fun hn => (Finset.mem_filter.1 hv).2 (e ▸
        OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero t x hn)
    have hs : s.Nonempty := by
      by_contra hs
      obtain ⟨_, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      have h0 : ∀ v, y.1 v = 0 := fun v => by_contra fun hv =>
        hs ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
      simpa [h0] using hy.1.2
    refine forall_tetrahedron hlink hs
      (fun t => ∀ r : (gluingOfComplex S I).TruncatedPieces, r.1.1 = t →
        t.toRealization r.1.2 = y →
        (Quot.mk _ p : (gluingOfComplex S I).GluedSpace) = Quot.mk _ r)
      (fun t i ht hi hP r hr1 hry => ?_) (t := p.1.1) (t' := q.1.1) (hsub _ _ rfl)
      (hsub _ _ h.symm) (fun r hr1 hry => ?_) q rfl h.symm
    · obtain ⟨⟨u, x'⟩, hr⟩ := r
      subst hr1
      obtain ⟨hsub', hj⟩ := subset_coface ht hi
      obtain ⟨x, hx⟩ := exists_toRealization_eq (t := t) (y := y) fun v hv =>
        by_contra fun hn =>
        hv (ht (Finset.mem_filter.2 ⟨Finset.mem_univ v, hn⟩))
      have hxi : x i = 0 := by
        rw [← OrderedSimplicialComplex.Simplex.toRealization_apply t x i, hx]
        exact by_contra fun hn => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)
      have hxx' : ∀ v, x' (cofacePerm S (t, i) v) = x v := fun v => by
        rw [← OrderedSimplicialComplex.Simplex.toRealization_apply t x v, hx,
          ← OrderedSimplicialComplex.Simplex.toRealization_apply (coface S (t, i)).1 x'
            (cofacePerm S (t, i) v)]
        refine (congrArg (fun z : ChainMail.Space S => z.1 _) hry).trans ?_
        by_cases hv : v = i
        · subst hv
          rw [cofacePerm_opposite (t, v)]
          exact (by_contra fun hn => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩) :
            y.1 _ = 0).trans
            (by_contra fun hn => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩) :
            y.1 (t.1 v) = 0).symm
        · rw [coface_vertex (t, i) hv]
      let r' : (gluingOfComplex S I).TruncatedPieces := ⟨⟨t, x⟩, fun v hv => by
        by_cases hvi : v = i
        · rw [hvi, hxi]
          norm_num
        · rw [← hxx' v]
          exact hr _ ((gluingOfComplex S I).isIdealCorner_glue (t, i) v hvi |>.1 hv)⟩
      exact (hP r' rfl hx).trans (Quot.sound ⟨i, hxi, rfl, hxx'⟩)
    · refine congrArg (Quot.mk _) (Subtype.ext ?_)
      obtain ⟨⟨t, x⟩, hp⟩ := p
      obtain ⟨⟨t', x'⟩, hr⟩ := r
      change t' = t at hr1
      subst t'
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k => ?_)))
      exact ((OrderedSimplicialComplex.Simplex.toRealization_apply t x k).symm.trans
        (congrArg (fun z : ChainMail.Space S => z.1 (t.1 k)) hry.symm)).trans
        (OrderedSimplicialComplex.Simplex.toRealization_apply t x' k)
  · obtain ⟨⟨y, hy⟩, hyI⟩ := y
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_linked hlink hs
    obtain ⟨x, hx⟩ := exists_toRealization_eq (t := t) (y := ⟨y, hy⟩) fun v hv =>
      hys.2 v fun h => hv (ht h)
    refine ⟨Quot.mk _ ⟨⟨t, x⟩, fun k hk => ?_⟩, Subtype.ext hx⟩
    rw [← OrderedSimplicialComplex.Simplex.toRealization_apply t x k, hx]
    exact hyI _ hk

/-- The glued space of the gluing is the truncated realisation. -/
def gluedHomeomorph
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    (gluingOfComplex S I).GluedSpace ≃ₜ idealSpace S I :=
  haveI := (gluingOfComplex S I).compactSpace_gluedSpace
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (gluedMap_bijective hlink))
    continuous_gluedMap

theorem gluedHomeomorph_mk
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (p : (gluingOfComplex S I).TruncatedPieces) :
    (gluedHomeomorph hlink (Quot.mk _ p) : ChainMail.Space S) = p.1.1.toRealization p.1.2 := rfl

/-- The truncation triangles of the gluing are the cuts at the ideal vertices. -/
theorem gluedHomeomorph_mem_truncationSet_iff
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (z : (gluingOfComplex S I).GluedSpace) :
    (gluedHomeomorph hlink z : ChainMail.Space S) ∈ truncationSet S I ↔
      z ∈ (gluingOfComplex S I).truncationTriangles := by
  constructor
  · rintro ⟨-, v, hv, h23⟩
    induction z using Quot.ind with | mk p => ?_
    rw [gluedHomeomorph_mk] at h23
    by_cases hvt : v ∈ p.1.1.vertices
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hvt
      rw [OrderedSimplicialComplex.Simplex.toRealization_apply] at h23
      exact ⟨p, rfl, k, hv, h23⟩
    · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hvt] at h23
      norm_num at h23
  · rintro ⟨p, rfl, k, hk, h23⟩
    exact ⟨(gluedHomeomorph hlink (Quot.mk _ p)).2, p.1.1.1 k, hk,
      (OrderedSimplicialComplex.Simplex.toRealization_apply _ _ k).trans h23⟩

end Canon.TruncatedGluing

end
