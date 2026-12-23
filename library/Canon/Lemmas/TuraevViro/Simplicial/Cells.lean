/-
The edges and vertices of an oriented complex glued from its tetrahedra.
-/
import Canon.Lemmas.TuraevViro.Simplicial.Gluing
import Mathlib.Data.Sym.Sym2.Order

/-!
# The edges and vertices of an oriented complex glued from its tetrahedra

The sides of the tetrahedra of a complex `K` are identified along the triangles that two of them
share. If any two tetrahedra at a simplex of `K` are joined through triangles at this simplex, then
the edges and the vertices of the glued tetrahedra are those of `K`.

## Main results

* `PreAbstractSimplicialComplex.exists_areGlued_iff`: the tetrahedra glued to a side.
* `PreAbstractSimplicialComplex.bijective_cellEdge`: the edges of the glued tetrahedra.
* `PreAbstractSimplicialComplex.bijOn_cellVertex`: the vertices of the glued tetrahedra.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

variable (K) in
omit [K.IsOrdered] in
/-- Two tetrahedra share a triangle that contains `s`. -/
def ShareTriangle (s : Finset V) (σ τ : K.OrdTetrahedron) : Prop :=
  s ⊆ σ.verts ∩ τ.verts ∧ (σ.verts ∩ τ.verts).card = 3

variable (K) in
omit [K.IsOrdered] in
/-- The simplex `s` lies in a tetrahedron, and any two tetrahedra at `s` are joined through
triangles at `s`. -/
def HasConnectedLink (s : Finset V) : Prop :=
  (∃ σ : K.OrdTetrahedron, s ⊆ σ.verts) ∧ ∀ σ τ : K.OrdTetrahedron, s ⊆ σ.verts → s ⊆ τ.verts →
    Relation.ReflTransGen (K.ShareTriangle s) σ τ

/-- The vertices of an ordered tetrahedron increase. -/
theorem OrdTetrahedron.toFun_lt_toFun (σ : K.OrdTetrahedron) {i j : Fin 4} (h : i < j) :
    σ.toFun i < σ.toFun j := by
  have h02 := σ.lt02
  have h13 := σ.lt13
  have h03 := σ.lt03
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hf⟩ := σ
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | assumption

/-- The edge between two corners of an ordered tetrahedron. -/
def OrdTetrahedron.edge (σ : K.OrdTetrahedron) (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    K.OrdEdge :=
  ⟨(σ.toFun e.1.inf, σ.toFun e.1.sup),
    σ.toFun_lt_toFun (by revert e; decide), mem_faces_of_subset σ.verts_mem (by
      rw [← σ.image_toFun]
      simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩

/-- The vertices of the edge between two corners. -/
theorem OrdTetrahedron.verts_edge (σ : K.OrdTetrahedron) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (σ.edge ⟨d.edge, d.edge_mem⟩).verts = {σ.toFun d.fst, σ.toFun d.snd} := by
  change ({σ.toFun (min d.fst d.snd), σ.toFun (max d.fst d.snd)} : Finset V) = _
  rcases le_total d.fst d.snd with h | h <;> simp [h, Finset.pair_comm]

omit [K.IsOrdered] in
/-- The vertices read from a side are those of its tetrahedron. -/
theorem sideVertices_mem_verts (x : K.Side) (i : Fin 4) : sideVertices P x i ∈ x.1.verts :=
  image_sideVertices P x ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)

omit [K.IsOrdered] in
/-- The ends of a side are vertices of its tetrahedron. -/
theorem ends_subset_verts (x : K.Side) :
    {sideVertices P x 1, sideVertices P x 2} ⊆ x.1.verts :=
  Finset.insert_subset (sideVertices_mem_verts x 1)
    (Finset.singleton_subset_iff.2 (sideVertices_mem_verts x 2))

omit [K.IsOrdered] in
/-- The ends of a side span an edge of the complex. -/
theorem ends_mem_faces (x : K.Side) : {sideVertices P x 1, sideVertices P x 2} ∈ K.faces :=
  mem_faces_of_subset x.1.verts_mem (ends_subset_verts x) (Finset.insert_nonempty _ _)

/-- The edge of a side runs between its two ends. -/
theorem verts_edge_side (x : K.Side) : (x.1.edge ((cellSphere P x.1).edge x.2)).verts =
    {sideVertices P x 1, sideVertices P x 2} := by
  rw [(cellSphere_apply P x.1 x.2).2.1]
  exact x.1.verts_edge x.2

variable (P) in
/-- The triangle to the left of a side. -/
noncomputable def sideTriangle (x : K.Side) : Finset V :=
  {sideVertices P x 1, sideVertices P x 2, sideVertices P x 3}

omit [K.IsOrdered] in
/-- Glued sides have the same triangle to the left. -/
theorem AreGlued.sideTriangle_eq {x y : K.Side} (h : AreGlued P x y) :
    sideTriangle P y = sideTriangle P x := by
  rw [sideTriangle, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  exact Finset.insert_comm _ _ _

omit [K.IsOrdered] in
/-- The vertices of a tetrahedron are those of the triangle to the left of a side and one more. -/
theorem insert_sideTriangle (x : K.Side) :
    insert (sideVertices P x 0) (sideTriangle P x) = x.1.verts := by
  rw [← image_sideVertices P x]
  ext v
  simp [sideTriangle, Fin.exists_fin_succ, eq_comm]

variable (hP : K.IsOrientation P)
include hP

/-- The vertices read from a side are distinct. -/
theorem injective_sideVertices (x : K.Side) : Function.Injective (sideVertices P x) :=
  (hP.1 _ (sideVertices_mem hP x)).1

/-- The first vertex is not on the triangle. -/
theorem sideVertices_zero_notMem (x : K.Side) : sideVertices P x 0 ∉ sideTriangle P x := by
  simp [sideTriangle, (injective_sideVertices hP x).eq_iff]

/-- The triangle has three vertices. -/
theorem card_sideTriangle (x : K.Side) : (sideTriangle P x).card = 3 := by
  have h := Finset.card_insert_of_notMem (sideVertices_zero_notMem hP x)
  rw [insert_sideTriangle, x.1.card_verts] at h
  omega

/-- The sides of a triangle are glued to those of the same triangle in the other tetrahedra. -/
theorem exists_areGlued_iff {x : K.Side} {w : V} : (∃ y, AreGlued P x y ∧ sideVertices P y 0 = w) ↔
    w ∉ x.1.verts ∧ insert w (sideTriangle P x) ∈ K.faces := by
  have hinj := injective_sideVertices hP x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← insert_sideTriangle (P := P), Finset.mem_insert, not_or, ← hy.sideTriangle_eq,
      insert_sideTriangle]
    exact ⟨⟨hy.ne hP, sideVertices_zero_notMem hP y⟩, y.1.verts_mem⟩
  · rintro ⟨hw, hf⟩
    rw [← insert_sideTriangle (P := P), Finset.mem_insert, not_or] at hw
    have hv := sideVertices_mem hP x
    have himg := image_sideVertices P x
    set v := sideVertices P x
    have h1 : v ∘ Equiv.swap 1 2 ∉ P := fun h =>
      absurd (((hP.2.1 v hinj (himg ▸ x.1.verts_mem) _).1 h).1 hv) (by decide)
    let v' := Function.update (v ∘ Equiv.swap 1 2) 0 w
    have himg' : Finset.univ.image v' = insert w (sideTriangle P x) := by
      ext z
      simp [v', v, sideTriangle, Fin.exists_fin_succ, eq_comm, Equiv.swap_apply_def]
      tauto
    have hinj' : Function.Injective v' := by
      rw [← Set.injOn_univ, ← Finset.coe_univ]
      refine Finset.injOn_of_card_image_eq ?_
      rw [himg', Finset.card_insert_of_notMem hw.2, card_sideTriangle hP, Finset.card_fin]
    have h2 : v' ∈ P := by
      by_contra h
      refine h1 ((hP.2.2.1 _ _ (hinj.comp (Equiv.injective _)) ?_ hinj' (himg' ▸ hf) ?_
        fun i hi => (Function.update_of_ne hi _ _).symm).2 h)
      · rw [← Finset.image_image, Finset.image_univ_equiv, himg]
        exact x.1.verts_mem
      · exact fun h => hw.1 (h.trans (Function.update_self _ _ _)).symm
    obtain ⟨y, hy, -⟩ := existsUnique_sideVertices hP h2
    exact ⟨y, fun i hi => (congrFun hy i).trans (Function.update_of_ne hi _ _),
      (congrFun hy 0).trans (Function.update_self _ _ _)⟩

omit hP [K.IsOrdered] in
/-- Every edge of a triangle on the boundary of a tetrahedron is a side of it. -/
theorem exists_side {σ : K.OrdTetrahedron} {a b u : V} (ha : a ∈ σ.verts) (hb : b ∈ σ.verts)
    (hu : u ∈ σ.verts) (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u) :
    ∃ x : K.Side, x.1 = σ ∧ sideVertices P x 0 = u ∧
      (sideVertices P x 1 = a ∧ sideVertices P x 2 = b ∨
        sideVertices P x 1 = b ∧ sideVertices P x 2 = a) := by
  rw [← σ.image_toFun] at ha hb hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨s, -, h⟩ := exists_cellSphere_eq P σ
  obtain ⟨d, hd0, hd⟩ := exists_cornersFrom s i j l (ne_of_apply_ne _ hab) (ne_of_apply_ne _ hau)
    (ne_of_apply_ne _ hbu)
  rw [← h] at hd0 hd
  exact ⟨⟨σ, d⟩, rfl, congrArg σ.toFun hd0,
    hd.imp (And.imp (congrArg σ.toFun) (congrArg σ.toFun))
      (And.imp (congrArg σ.toFun) (congrArg σ.toFun))⟩

omit hP [K.IsOrdered] in
/-- A tetrahedron has a side from any of its vertices to any other one. -/
theorem exists_side_of_mem {σ : K.OrdTetrahedron} {a b : V} (ha : a ∈ σ.verts) (hb : b ∈ σ.verts)
    (hab : a ≠ b) : ∃ x : K.Side, x.1 = σ ∧ sideVertices P x 1 = a ∧ sideVertices P x 2 = b := by
  rw [← σ.image_toFun] at ha hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨⟨σ, ⟨(i, j), ne_of_apply_ne _ hab⟩⟩, rfl, rfl, rfl⟩

/-- Two tetrahedra with a common triangle are glued along each edge of it. -/
theorem exists_areGlued {σ τ : K.OrdTetrahedron} {a b : V} (hab : a ≠ b)
    (ha : a ∈ σ.verts ∩ τ.verts) (hb : b ∈ σ.verts ∩ τ.verts)
    (h3 : (σ.verts ∩ τ.verts).card = 3) : ∃ x y : K.Side, x.1 = σ ∧ y.1 = τ ∧ AreGlued P x y ∧
      (sideVertices P x 1 = a ∧ sideVertices P x 2 = b ∨
        sideVertices P x 1 = b ∧ sideVertices P x 2 = a) := by
  obtain ⟨u, hu, hσ⟩ := Finset.exists_eq_insert_iff.2
    ⟨Finset.inter_subset_left (s₁ := σ.verts) (s₂ := τ.verts), by rw [h3, σ.card_verts]⟩
  obtain ⟨w, hw, hτ⟩ := Finset.exists_eq_insert_iff.2
    ⟨Finset.inter_subset_right (s₁ := σ.verts) (s₂ := τ.verts), by rw [h3, τ.card_verts]⟩
  obtain ⟨x, rfl, rfl, hx⟩ := exists_side (P := P) (Finset.mem_inter.1 ha).1
    (Finset.mem_inter.1 hb).1 (hσ ▸ Finset.mem_insert_self u _) hab (ne_of_mem_of_not_mem ha hu)
    (ne_of_mem_of_not_mem hb hu)
  have ht : sideTriangle P x = x.1.verts ∩ τ.verts := by
    rw [← Finset.erase_insert (sideVertices_zero_notMem hP x), insert_sideTriangle]
    exact (congrArg (Finset.erase · _) hσ.symm).trans (Finset.erase_insert hu)
  obtain ⟨y, hy, hy0⟩ := (exists_areGlued_iff hP (x := x) (w := w)).2 ⟨fun h =>
    hw (Finset.mem_inter.2 ⟨h, hτ ▸ Finset.mem_insert_self w _⟩), by rw [ht, hτ]; exact τ.verts_mem⟩
  refine ⟨x, y, rfl, OrdTetrahedron.verts_injective ?_, hy, hx⟩
  rw [← insert_sideTriangle (P := P), hy.sideTriangle_eq, hy0, ht, hτ]

end PreAbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

open TuraevViro

variable {V : Type} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)

/-- The sides of triangles in two tetrahedra are the interior ones. -/
theorem isInterior_iff {x : K.Side} : (cellGluing hP).IsInterior x ↔ ∃ y, AreGlued P x y :=
  glueSide_ne_iff hP

/-- The edge of the complex that an edge of the glued tetrahedra gives. -/
noncomputable def cellEdge : (cellGluing hP).MEdge → K.OrdEdge :=
  Quot.lift (fun e => OrdTetrahedron.edge e.1 e.2) fun e e' ⟨x, hx, he, he'⟩ => by
    obtain ⟨y, hy⟩ := (isInterior_iff hP).1 hx
    have hxy : (cellGluing hP).glue x = y := hy.glueSide_eq hP
    rw [hxy] at he'
    subst he he'
    refine OrdEdge.verts_injective ((verts_edge_side x).trans
      (Eq.trans ?_ (verts_edge_side y).symm))
    rw [hy 1 (by decide), hy 2 (by decide)]
    exact Finset.pair_comm _ _

/-- The vertex of the complex that a vertex of the glued tetrahedra gives. -/
noncomputable def cellVertex : (cellGluing hP).MVertex → V :=
  Quot.lift (fun w => OrdTetrahedron.toFun w.1 w.2) fun w w' ⟨x, hx, hw, hw'⟩ => by
    obtain ⟨y, hy⟩ := (isInterior_iff hP).1 hx
    have hxy : (cellGluing hP).glue x = y := hy.glueSide_eq hP
    rw [hxy] at hw'
    subst hw hw'
    have h : ∀ z : K.Side, z.1.toFun ((cellSphere P z.1).vert z.2) = sideVertices P z 1 := fun z =>
      congrArg z.1.toFun (cellSphere_apply P z.1 z.2).1
    refine (h x).trans (Eq.trans ?_ ((h _).trans (congrFun (sideVertices_flip P y) 1)).symm)
    exact (hy 2 (by decide)).symm

omit hP in
/-- A side is determined by its tetrahedron and its two ends. -/
theorem side_ext {x y : K.Side} (h : x.1 = y.1) (h1 : sideVertices P x 1 = sideVertices P y 1)
    (h2 : sideVertices P x 2 = sideVertices P y 2) : x = y := by
  obtain ⟨σ, d⟩ := x
  obtain ⟨τ, e⟩ := y
  obtain rfl : σ = τ := h
  exact congrArg _ (SimpleGraph.Dart.ext _ _
    (Prod.ext (σ.toFun_injective h1) (σ.toFun_injective h2)))

/-- A side and the turned one glued to it run along one edge in the same direction. -/
theorem AreGlued.sameDirection {x y z : K.Side} (h : AreGlued P x y) (hz : z.1 = y.1)
    (h1 : sideVertices P z 1 = sideVertices P x 1) (h2 : sideVertices P z 2 = sideVertices P x 2) :
    (cellGluing hP).SameDirection x z := by
  refine ⟨(isInterior_iff hP).2 ⟨y, h⟩,
    Eq.trans ?_ (congrArg (cellGluing hP).flip (h.glueSide_eq hP)).symm⟩
  have hf := sideVertices_flip P y
  exact side_ext (P := P) hz (h1.trans ((congrFun hf 1).trans (h 2 (by decide))).symm)
    (h2.trans ((congrFun hf 2).trans (h 1 (by decide))).symm)

/-- Identified sides have the same ends. -/
theorem sideVertices_eq_of_sameDirection {x z : K.Side} (h : (cellGluing hP).SameDirection x z) :
    sideVertices P x 1 = sideVertices P z 1 ∧ sideVertices P x 2 = sideVertices P z 2 := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨y, hy⟩ := (isInterior_iff hP).1 hx
  have hf := sideVertices_flip P y
  have hg : (cellGluing hP).flip ((cellGluing hP).glue x) = ⟨y.1, (cellSphere P y.1).flip y.2⟩ :=
    congrArg (cellGluing hP).flip (hy.glueSide_eq hP)
  rw [hg]
  exact ⟨((congrFun hf 1).trans (hy 2 (by decide))).symm,
    ((congrFun hf 2).trans (hy 1 (by decide))).symm⟩

/-- Sides along one edge in the same direction are identified if their tetrahedra are joined through
triangles at the edge. -/
theorem mk_sameDirection_eq {x y : K.Side} (h1 : sideVertices P x 1 = sideVertices P y 1)
    (h2 : sideVertices P x 2 = sideVertices P y 2) (h : Relation.ReflTransGen
      (K.ShareTriangle {sideVertices P x 1, sideVertices P x 2}) x.1 y.1) :
    Quot.mk (cellGluing hP).SameDirection x = Quot.mk _ y := by
  generalize hτ : y.1 = τ at h
  induction h generalizing y with
  | refl => exact congrArg (Quot.mk (cellGluing hP).SameDirection) (side_ext (P := P) hτ.symm h1 h2)
  | @tail σ τ hσ hστ ih =>
    have hab : sideVertices P x 1 ≠ sideVertices P x 2 :=
      fun h => absurd (injective_sideVertices hP x h) (by decide)
    obtain ⟨z, w, rfl, rfl, hzw, ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩⟩ := exists_areGlued hP hab
      (hστ.1 (Finset.mem_insert_self _ _)) (hστ.1 (by simp)) hστ.2
    · exact (ih hz1.symm hz2.symm rfl).trans
        (Quot.sound (hzw.sameDirection hP hτ (h1.symm.trans hz1.symm) (h2.symm.trans hz2.symm)))
    · have hf := sideVertices_flip P z
      have hw1 : sideVertices P w 1 = sideVertices P x 1 := (hzw 1 (by decide)).trans hz2
      have hw2 : sideVertices P w 2 = sideVertices P x 2 := (hzw 2 (by decide)).trans hz1
      obtain rfl : y = w := side_ext (P := P) hτ (h1.symm.trans hw1.symm) (h2.symm.trans hw2.symm)
      have hz1' := (congrFun hf 1).trans hz2
      have hz2' := (congrFun hf 2).trans hz1
      exact (ih hz1'.symm hz2'.symm rfl).trans (Quot.sound (hzw.symm.sameDirection hP
        (z := ⟨z.1, (cellSphere P z.1).flip z.2⟩) rfl (hz1'.trans h1) (hz2'.trans h2))).symm

/-- Sides of one tetrahedron that start at one vertex start at the same corner. -/
theorem vertexOf_eq_of_fst_eq {x y : K.Side} (h : x.1 = y.1)
    (h1 : sideVertices P x 1 = sideVertices P y 1) :
    (cellGluing hP).vertexOf x = (cellGluing hP).vertexOf y := by
  obtain ⟨σ, d⟩ := x
  obtain ⟨τ, e⟩ := y
  obtain rfl : σ = τ := h
  exact congrArg (fun i : Fin 4 => Quot.mk (cellGluing hP).SameVertex ⟨σ, i⟩)
    ((cellSphere_apply P σ d).1.trans
      ((σ.toFun_injective h1).trans (cellSphere_apply P σ e).1.symm))

/-- Sides that start at one vertex of the complex start at one vertex of the glued tetrahedra if
their tetrahedra are joined through triangles at the vertex. -/
theorem vertexOf_eq {x y : K.Side} (h1 : sideVertices P x 1 = sideVertices P y 1)
    (h : Relation.ReflTransGen (K.ShareTriangle {sideVertices P x 1}) x.1 y.1) :
    (cellGluing hP).vertexOf x = (cellGluing hP).vertexOf y := by
  have hs : ∀ {x z : K.Side}, (cellGluing hP).SameDirection x z →
      (cellGluing hP).vertexOf x = (cellGluing hP).vertexOf z := by
    rintro x _ ⟨hx, rfl⟩
    exact Quot.sound ⟨x, hx, rfl, rfl⟩
  generalize hτ : y.1 = τ at h
  induction h generalizing y with
  | refl => exact vertexOf_eq_of_fst_eq hP hτ.symm h1
  | @tail σ τ hσ hστ ih =>
    have ha := hστ.1 (Finset.mem_singleton_self _)
    obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (s := σ.verts ∩ τ.verts) (by rw [hστ.2]; decide)
      (sideVertices P x 1)
    obtain ⟨z, w, rfl, rfl, hzw, ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩⟩ := exists_areGlued hP hab.symm ha hb hστ.2
    · have hf := sideVertices_flip P w
      refine (ih hz1.symm rfl).trans ((hs (hzw.sameDirection hP
        (z := ⟨w.1, (cellSphere P w.1).flip w.2⟩) rfl ?_ ?_)).trans
        (vertexOf_eq_of_fst_eq hP hτ.symm ?_))
      · exact (congrFun hf 1).trans (hzw 2 (by decide))
      · exact (congrFun hf 2).trans (hzw 1 (by decide))
      · exact (congrFun hf 1).trans ((hzw 2 (by decide)).trans (hz1.trans h1))
    · have hf := sideVertices_flip P z
      have hw := (hzw 1 (by decide)).trans hz2
      refine (ih (y := ⟨z.1, (cellSphere P z.1).flip z.2⟩)
        ((congrFun hf 1).trans hz2).symm rfl).trans ((hs (hzw.symm.sameDirection hP
          (z := ⟨z.1, (cellSphere P z.1).flip z.2⟩) rfl ?_ ?_)).symm.trans
        (vertexOf_eq_of_fst_eq hP hτ.symm (hw.trans h1)))
      · exact (congrFun hf 1).trans (hzw 1 (by decide)).symm
      · exact (congrFun hf 2).trans (hzw 2 (by decide)).symm

/-- The edge of the complex along which a side runs. -/
theorem verts_cellEdge (x : K.Side) : (cellEdge hP ((cellGluing hP).edgeOf x)).verts =
    {sideVertices P x 1, sideVertices P x 2} :=
  verts_edge_side x

/-- The vertex of the complex at which a side starts. -/
theorem cellVertex_vertexOf (x : K.Side) :
    cellVertex hP ((cellGluing hP).vertexOf x) = sideVertices P x 1 :=
  congrArg x.1.toFun (cellSphere_apply P x.1 x.2).1

/-- **The edges of the glued tetrahedra are those of the complex** if these have connected links. -/
theorem bijective_cellEdge (h : ∀ e : K.OrdEdge, K.HasConnectedLink e.verts) :
    Function.Bijective (cellEdge hP) := by
  have hsurj : Function.Surjective (cellGluing hP).edgeOf := by
    rintro ⟨σ, e⟩
    obtain ⟨d, rfl⟩ := ((cellGluing hP).sphere σ).edge_surjective e
    exact ⟨⟨σ, d⟩, rfl⟩
  have hflip : ∀ x, (cellGluing hP).edgeOf ((cellGluing hP).flip x) = (cellGluing hP).edgeOf x :=
    fun x => congrArg (fun e => Quot.mk (cellGluing hP).SameEdge ⟨x.1, e⟩)
      ((((cellGluing hP).sphere x.1).edge_eq_iff x.2 _).2 (.inr rfl)).symm
  have hl : ∀ x y, (cellGluing hP).SameDirection x y →
      (cellGluing hP).edgeOf x = (cellGluing hP).edgeOf y := by
    rintro x _ ⟨hx, rfl⟩
    exact (Quot.sound ⟨x, hx, rfl, rfl⟩).trans (hflip _).symm
  have key : ∀ x y : K.Side, sideVertices P x 1 = sideVertices P y 1 →
      sideVertices P x 2 = sideVertices P y 2 →
      (cellGluing hP).edgeOf x = (cellGluing hP).edgeOf y := fun x y h1 h2 => by
    refine congrArg (Quot.lift _ hl) (mk_sameDirection_eq hP h1 h2 ?_)
    rw [← verts_cellEdge hP]
    refine (h _).2 _ _ ?_ ?_ <;> rw [verts_cellEdge hP]
    exacts [ends_subset_verts x, h1 ▸ h2 ▸ ends_subset_verts y]
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    have hv := (verts_cellEdge hP x).symm.trans
      ((congrArg OrdEdge.verts hab).trans (verts_cellEdge hP y))
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Set.pair_eq_pair_iff.1
      (by simpa using congrArg (fun s : Finset V => (s : Set V)) hv)
    · exact key x y h1 h2
    · have hf := sideVertices_flip P y
      exact (key x ⟨y.1, (cellSphere P y.1).flip y.2⟩ (h1.trans (congrFun hf 1).symm)
        (h2.trans (congrFun hf 2).symm)).trans (hflip y)
  · intro e
    obtain ⟨σ, hσ⟩ := (h e).1
    obtain ⟨x, -, h1, h2⟩ := exists_side_of_mem (P := P) (hσ (Finset.mem_insert_self e.1.1 _))
      (hσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self e.1.2)))
      (IsOrdered.ne_of_lt e.2.2 (Finset.mem_insert_self _ _) e.2.1)
    exact ⟨(cellGluing hP).edgeOf x, OrdEdge.verts_injective
      ((verts_cellEdge hP x).trans (congrArg₂ (fun a b : V => ({a, b} : Finset V)) h1 h2))⟩

/-- **The vertices of the glued tetrahedra are those of the complex** if these have connected
links. -/
theorem bijOn_cellVertex (h : ∀ a ∈ K.vertices, K.HasConnectedLink {a}) :
    Set.BijOn (cellVertex hP) Set.univ K.vertices := by
  have hsurj : Function.Surjective (cellGluing hP).vertexOf := by
    rintro ⟨σ, e⟩
    obtain ⟨d, rfl⟩ := ((cellGluing hP).sphere σ).vert_surjective e
    exact ⟨⟨σ, d⟩, rfl⟩
  have hmem : ∀ x : K.Side, sideVertices P x 1 ∈ x.1.verts := fun x => sideVertices_mem_verts x 1
  have hv : ∀ x : K.Side, sideVertices P x 1 ∈ K.vertices := fun x => mem_faces_of_subset
    x.1.verts_mem (Finset.singleton_subset_iff.2 (hmem x)) (Finset.singleton_nonempty _)
  refine ⟨fun a _ => ?_, fun a _ b _ hab => ?_, fun a ha => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj a
    exact (cellVertex_vertexOf hP x).symm ▸ hv x
  · obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    have h1 := (cellVertex_vertexOf hP x).symm.trans (hab.trans (cellVertex_vertexOf hP y))
    exact vertexOf_eq hP h1 ((h _ (hv x)).2 _ _ (Finset.singleton_subset_iff.2 (hmem x))
      (Finset.singleton_subset_iff.2 (h1 ▸ hmem y)))
  · obtain ⟨σ, hσ⟩ := (h a ha).1
    rw [← σ.image_toFun, Finset.singleton_subset_iff] at hσ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hσ
    exact ⟨Quot.mk _ ⟨σ, i⟩, trivial, rfl⟩

end PreAbstractSimplicialComplex
