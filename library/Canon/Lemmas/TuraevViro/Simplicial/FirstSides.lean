/-
Directions of the edges and first sides of the triangles of a complex glued from its tetrahedra.
-/
import Canon.Lemmas.TuraevViro.GluedFaces
import Canon.Lemmas.TuraevViro.Simplicial.Cells

/-!
# Directions and first sides on a complex glued from its tetrahedra

On the combinatorial 3-manifold of an oriented complex the edges are directed from the larger to the
smaller vertex, and the triangles are read from given vertices of them.

## Main definitions

* `PreAbstractSimplicialComplex.OrdTetrahedron.triangle`: the triangle opposite to a corner.
* `PreAbstractSimplicialComplex.cellManifold`: the combinatorial 3-manifold.
* `PreAbstractSimplicialComplex.cellOrientation`: the directions of the edges.
* `PreAbstractSimplicialComplex.cellFirstSides`: the first sides of the triangles.
-/

open Published3.CombinatorialMap (tetrahedron)

namespace PreAbstractSimplicialComplex

section Triangle

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

/-- The triangle of an ordered tetrahedron opposite to a corner. -/
def OrdTetrahedron.triangle (σ : K.OrdTetrahedron) : Fin 4 → K.OrdTriangle :=
  ![σ.face0, σ.face1, σ.face2, σ.face3]

/-- The triangle opposite to a corner has the other three vertices. -/
theorem OrdTetrahedron.verts_triangle (σ : K.OrdTetrahedron) (i : Fin 4) :
    (σ.triangle i).verts = σ.verts.erase (σ.toFun i) := by
  have h : ∀ i, σ.toFun i ∉ (σ.triangle i).verts ∧
      insert (σ.toFun i) (σ.triangle i).verts = σ.verts := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := σ.ne_of_verts
    constructor
    · fin_cases i <;>
        simp [toFun, triangle, OrdTriangle.verts, face0, face1, face2, face3, h1, h2, h3, h4, h5,
          h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
    · ext v
      fin_cases i <;>
        simp [toFun, triangle, OrdTriangle.verts, verts, face0, face1, face2, face3] <;> tauto
  rw [← (h i).2, Finset.erase_insert (h i).1]

/-- Every triangle in a tetrahedron is opposite to a corner. -/
theorem OrdTetrahedron.exists_triangle_eq (σ : K.OrdTetrahedron) {t : K.OrdTriangle}
    (h : t.verts ⊆ σ.verts) : ∃ i, σ.triangle i = t := by
  obtain ⟨v, hv, ht⟩ := Finset.exists_eq_insert_iff.2 ⟨h, by rw [t.card_verts, σ.card_verts]⟩
  obtain ⟨i, -, rfl⟩ :=
    Finset.mem_image.1 (σ.image_toFun.trans ht.symm ▸ Finset.mem_insert_self v _)
  exact ⟨i, OrdTriangle.verts_injective (by rw [σ.verts_triangle, ← ht, Finset.erase_insert hv])⟩

/-- The triangle to the left of a side is the one opposite to the corner that names the face. -/
theorem verts_triangle_face (hP : K.IsOrientation P) (x : K.Side) :
    (x.1.triangle ((cellSphere P x.1).face x.2)).verts = sideTriangle P x := by
  rw [OrdTetrahedron.verts_triangle, ← insert_sideTriangle (P := P)]
  exact Finset.erase_insert (sideVertices_zero_notMem hP x)

/-- A triangle on the boundary sphere has one side that starts at a given one of its corners. -/
theorem existsUnique_face_eq_fst_eq : ∀ (s : ℤˣ) (i j : Fin 4), j ≠ i →
    ∃! d : (⊤ : SimpleGraph (Fin 4)).Dart,
      (if s = 1 then tetrahedron else tetrahedron.mirror).face d = i ∧ d.fst = j := by
  unfold ExistsUnique
  decide +kernel

/-- A triangle of a tetrahedron has one side that starts at a given one of its vertices. -/
theorem existsUnique_side (P : Set (Fin 4 → V)) (σ : K.OrdTetrahedron) {i : Fin 4} {a : V}
    (ha : a ∈ (σ.triangle i).verts) : ∃! d : (⊤ : SimpleGraph (Fin 4)).Dart,
      (cellSphere P σ).face d = i ∧ σ.toFun d.fst = a := by
  rw [σ.verts_triangle, Finset.mem_erase, ← σ.image_toFun] at ha
  obtain ⟨hne, hj⟩ := ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨s, -, h⟩ := exists_cellSphere_eq P σ
  rw [h]
  simpa only [σ.toFun_injective.eq_iff] using
    existsUnique_face_eq_fst_eq s i j (ne_of_apply_ne _ hne)

/-- The sides of the triangles of a tetrahedron that start at given vertices of the triangles. -/
noncomputable def cornerBase (P : Set (Fin 4 → V)) {c : K.OrdTriangle → V} (hc : ∀ t, c t ∈ t.verts)
    (σ : K.OrdTetrahedron) :
    {b : Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart // ∀ i, (cellSphere P σ).face (b i) = i} :=
  ⟨fun i => (existsUnique_side P σ (hc (σ.triangle i))).choose, fun i =>
    (existsUnique_side P σ (hc (σ.triangle i))).choose_spec.1.1⟩

/-- A side that starts at the given vertex of its triangle is the first one. -/
theorem cornerBase_eq {c : K.OrdTriangle → V} (hc : ∀ t, c t ∈ t.verts) {σ : K.OrdTetrahedron}
    {d : (⊤ : SimpleGraph (Fin 4)).Dart}
    (h : σ.toFun d.fst = c (σ.triangle ((cellSphere P σ).face d))) :
    (cornerBase P hc σ).1 ((cellSphere P σ).face d) = d :=
  ((existsUnique_side P σ (hc (σ.triangle ((cellSphere P σ).face d)))).choose_spec.2 d
    ⟨rfl, h⟩).symm

/-- The first sides start at the given vertices. -/
theorem toFun_cornerBase {c : K.OrdTriangle → V} (hc : ∀ t, c t ∈ t.verts) (σ : K.OrdTetrahedron)
    (i : Fin 4) : σ.toFun ((cornerBase P hc σ).1 i).fst = c (σ.triangle i) :=
  (existsUnique_side P σ (hc (σ.triangle i))).choose_spec.1.2

/-- The first side of a triangle depends on the vertex of this triangle alone. -/
theorem cornerBase_congr {c c' : K.OrdTriangle → V} (hc : ∀ t, c t ∈ t.verts)
    (hc' : ∀ t, c' t ∈ t.verts) {σ : K.OrdTetrahedron} {i : Fin 4}
    (h : c (σ.triangle i) = c' (σ.triangle i)) :
    (cornerBase P hc σ).1 i = (cornerBase P hc' σ).1 i := by
  have h1 := cornerBase_eq (P := P) hc (σ := σ) (d := (cornerBase P hc' σ).1 i)
    ((toFun_cornerBase hc' σ i).trans (by rw [(cornerBase P hc' σ).2 i, h]))
  rwa [(cornerBase P hc' σ).2 i] at h1

/-- The other end of an edge has the opposite direction. -/
theorem decide_symm_lt : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
    decide (d.symm.snd < d.symm.fst) = !decide (d.snd < d.fst) := by
  decide +kernel

/-- Glued sides have opposite directions. -/
theorem AreGlued.decide_lt {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    {P : Set (Fin 4 → V)} (hP : K.IsOrientation P) {x y : K.Side} (h : AreGlued P x y) :
    decide (y.2.snd < y.2.fst) = !decide (x.2.snd < x.2.fst) := by
  have key : ∀ z : K.Side, z.2.snd < z.2.fst ↔ sideVertices P z 2 < sideVertices P z 1 := fun z =>
    (StrictMono.lt_iff_lt (f := z.1.toFun) fun _ _ h => z.1.toFun_lt_toFun h).symm
  have hne : sideVertices P x 1 ≠ sideVertices P x 2 :=
    fun h => absurd (injective_sideVertices hP x h) (by decide)
  rw [← decide_not, decide_eq_decide, key, key, not_lt, h 1 (by decide), h 2 (by decide)]
  exact hne.le_iff_lt.symm

/-- The first side of a triangle, seen from the next tetrahedron, is glued to the last one. -/
theorem AreGlued.cornerBase_eq (hP : K.IsOrientation P) {c : K.OrdTriangle → V}
    (hc : ∀ t, c t ∈ t.verts) {x y : K.Side} (h : AreGlued P x y) {σ : K.OrdTetrahedron} {i : Fin 4}
    (hx : nextSide P x = ⟨σ, (cornerBase P hc σ).1 i⟩) :
    (cornerBase P hc y.1).1 ((cellSphere P y.1).face y.2) = y.2 := by
  have hn := sideVertices_nextSide P x
  have hi : (cellSphere P σ).face ((cornerBase P hc σ).1 i) = i := (cornerBase P hc σ).2 i
  refine PreAbstractSimplicialComplex.cornerBase_eq hc (Eq.trans ?_
    ((toFun_cornerBase (P := P) hc σ i).trans (congrArg c (OrdTriangle.verts_injective ?_))))
  · exact ((h 1 (by decide)).trans (congrFun hn 1).symm).trans
      (congrArg (fun z : K.Side => z.1.toFun z.2.fst) hx)
  · have h1 := verts_triangle_face hP (nextSide P x)
    have h2 : sideTriangle P (nextSide P x) = sideTriangle P x := by
      rw [sideTriangle, hn, sideTriangle]
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
      exact or_rotate.symm
    rw [verts_triangle_face hP y, h.sideTriangle_eq, ← h2, ← h1, hx, hi]

end Triangle

section Manifold

open TuraevViro

variable {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}
  {hP : K.IsOrientation P} (hL : ∀ v, ((cellGluing hP).IsBoundaryVertex v →
    (cellGluing hP).twiceLinkEulerChar v = 2) ∧ (¬ (cellGluing hP).IsBoundaryVertex v →
    (cellGluing hP).twiceLinkEulerChar v = 4))

/-- The combinatorial 3-manifold of an oriented complex with spheres and discs as links. -/
noncomputable def cellManifold : CombinatorialThreeManifold :=
  ⟨cellGluing hP, hL⟩

/-- The triangle of a face of a tetrahedron. -/
def faceTriangle (i : Σ p, (cellManifold hL).Face p) : K.OrdTriangle :=
  OrdTetrahedron.triangle i.1 i.2

/-- The edges are directed from the larger to the smaller vertex. -/
noncomputable def cellOrientation : (cellManifold hL).EdgeOrientation :=
  ⟨fun x : K.Side => decide (x.2.snd < x.2.fst), fun x =>
    (congrArg (fun d : (⊤ : SimpleGraph (Fin 4)).Dart => decide (d.snd < d.fst))
      (cellSphere_apply P x.1 x.2).2.2).trans (decide_symm_lt x.2), fun x hx => by
    obtain ⟨y, hy⟩ := (isInterior_iff hP).1 hx
    exact (congrArg (fun y : K.Side => decide (y.2.snd < y.2.fst)) (hy.glueSide_eq hP)).trans
      (hy.decide_lt hP)⟩

/-- The first sides of the triangles start at given vertices of them. -/
noncomputable def cellFirstSides {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts) :
    (cellManifold hL).FirstSides :=
  ⟨fun σ => cornerBase P hc σ, fun σ i τ d hx h => by
    obtain ⟨x, hx'⟩ := surjective_nextSide P (⟨σ, (cornerBase P hc σ).1 i⟩ : K.Side)
    obtain rfl : (cellManifold hL).toCellGluing.step.symm ⟨σ, (cornerBase P hc σ).1 i⟩ = x :=
      (Equiv.symm_apply_eq _).2 hx'.symm
    obtain ⟨y, hy⟩ := (isInterior_iff hP).1 (((cellManifold hL).isInterior_step_symm).2 hx)
    obtain rfl : y = ⟨τ, d⟩ := (hy.glueSide_eq hP).symm.trans h
    exact hy.cornerBase_eq hP hc hx'⟩

end Manifold

end PreAbstractSimplicialComplex
