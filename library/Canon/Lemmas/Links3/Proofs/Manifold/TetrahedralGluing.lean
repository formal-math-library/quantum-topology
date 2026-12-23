/-
Gluings of tetrahedra with marked corners, and the triangulations that they give.
-/
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Lemmas.SharedLemmasB.Proofs.GluingEdges
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Gluings of tetrahedra and triangulations of 3-manifolds

The proofs on Turaev–Viro invariants use gluings of tetrahedra with marked corners,
`Canon.TetrahedralGluing`, and triangulations `Canon.GluedTriangulation M` of a 3-manifold `M`. This
file compares them, and their vertices, edges and glued points, with three official notions:

* `TruncatedTetrahedralGluing`, which is the same structure;
* `TetrahedralGluing`, the gluing without its marks;
* `TuraevViro.GluedTetrahedra M`, a triangulation of `M` given by a list of faces with two sides.

## Main results

* `Published3.Links.Gluing.bijective_toTruncated`: the gluings with marked corners are the same.
* `Published3.Links.Gluing.pointRel_iff_rel`: the same points are glued.
* `Published3.Links.Gluing.exists_plain_edge_equiv`: the edges of a gluing.
* `Published3.Links.Gluing.surjective_toOtherTriangulation`: the triangulations of a 3-manifold.
* `Published3.Links.Gluing.exists_triangulation_edge_equiv`: the edges of a triangulation.
* `Published3.Links.Gluing.exists_cusp_equiv`: the vertices of a gluing.
-/

noncomputable section

namespace Published3.Links.Gluing

/-- A gluing of the proofs as an official gluing of truncated tetrahedra: the data are the same. -/
@[reducible]
def toTruncated (G : Canon.TetrahedralGluing) : TruncatedTetrahedralGluing where
  ι := G.Tetrahedron
  finite := inferInstance
  toTetrahedralGluing := G.plain
  truncated := G.IsIdealCorner
  truncated_glue := G.isIdealCorner_glue

/-- An official gluing of truncated tetrahedra as a gluing of the proofs. -/
def ofTruncated (H : TruncatedTetrahedralGluing) : Canon.TetrahedralGluing where
  Tetrahedron := H.ι
  fintype := @Fintype.ofFinite _ H.finite
  partner := H.toTetrahedralGluing.partner
  vertexMap := H.toTetrahedralGluing.vertexMap
  partner_partner := H.toTetrahedralGluing.partner_partner
  partner_ne := H.toTetrahedralGluing.partner_ne
  vertexMap_opposite := H.toTetrahedralGluing.vertexMap_self
  vertexMap_partner f := (H.toTetrahedralGluing.vertexMap_partner f).trans (Equiv.Perm.inv_def _)
  IsIdealCorner := H.truncated
  isIdealCorner_glue := H.truncated_glue

/-- **Gluings of tetrahedra with marked corners.** The gluings of the proofs are the official
gluings of truncated tetrahedra, with the same data: every official one comes from exactly one of
the proofs. -/
theorem bijective_toTruncated : Function.Bijective toTruncated := by
  refine Function.bijective_iff_has_inverse.2 ⟨ofTruncated, fun G => ?_, fun H => rfl⟩
  obtain ⟨T, p, v, h₁, h₂, h₃, h₄, I, h₅⟩ := G
  simp only [ofTruncated, Canon.TetrahedralGluing.mk.injEq, heq_eq_eq, true_and, and_true]
  exact Subsingleton.elim _ _

/-- The truncated tetrahedra are the same, with the two conditions on a point in another order. -/
def pieceEquiv (G : Canon.TetrahedralGluing) : G.TruncatedPieces ≃ (toTruncated G).Pieces where
  toFun p := ⟨p.1.1, p.1.2, p.1.2.2, p.2⟩
  invFun q := ⟨⟨q.1, q.2, q.2.2.1⟩, q.2.2.2⟩

/-- **The points that are glued.** Two points of the truncated tetrahedra are glued in the proofs
exactly when they are officially. -/
theorem pointRel_iff_rel (G : Canon.TetrahedralGluing) (p q : G.TruncatedPieces) :
    G.PointRel p q ↔ (toTruncated G).rel (pieceEquiv G p) (pieceEquiv G q) :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => eq_comm

/-- **Edges of a gluing.** The edges of a gluing of the proofs are the official edges of the same
gluing without its marks, the edge of a tetrahedron between two of its vertices going to the edge
between the same vertices. -/
theorem exists_plain_edge_equiv (G : Canon.TetrahedralGluing) :
    ∃ e : G.plain.Edge ≃ G.Edge, ∀ t a b h, e (G.plain.edge t a b h) = G.edge t a b h :=
  ⟨SharedLemmasB.GluingEdges.edgeEquiv G, fun _ _ _ _ => rfl⟩

/-- Every gluing of the proofs lists the faces of an official triangulation without regard to the
order of their sides: of each pair of partners, one is taken to be the first side of the face. -/
theorem exists_toOtherGluing_eq (G : Canon.TetrahedralGluing) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : TuraevViro.GluedTetrahedra M),
      T.toOtherGluing = G := by
  classical
  let o := Fintype.equivFin (G.Tetrahedron × Fin 4)
  have hne : ∀ f, o f ≠ o (G.partner f) := fun f h => G.partner_ne f (o.injective h).symm
  let side : {f // o f < o (G.partner f)} × Bool ≃ G.Tetrahedron × Fin 4 :=
    { toFun := fun z => if z.2 then G.partner z.1.1 else z.1.1
      invFun := fun f => if h : o f < o (G.partner f) then (⟨f, h⟩, false)
        else (⟨G.partner f, by
          rw [G.partner_partner]; exact lt_of_le_of_ne (not_lt.1 h) (hne f).symm⟩, true)
      left_inv := fun ⟨⟨f, hf⟩, b⟩ => by
        cases b
        · simp [hf]
        · simp [G.partner_partner, not_lt.2 hf.le]
      right_inv := fun f => by
        dsimp only
        by_cases h : o f < o (G.partner f) <;> simp [h, G.partner_partner] }
  let T : TuraevViro.GluedTetrahedra
      (TuraevViro.GluedSpace side (fun f => G.vertexMap f.1) G.IsIdealCorner) :=
    { Tet := G.Tetrahedron
      Face := {f // o f < o (G.partner f)}
      side := side
      perm := fun f => G.vertexMap f.1
      perm_apex := fun f => G.vertexMap_opposite f.1
      ideal := G.IsIdealCorner
      ideal_perm := fun f b hb => (G.isIdealCorner_glue f.1 b hb).symm
      homeo := Homeomorph.refl _ }
  refine ⟨_, _, T, ?_⟩
  have hp : T.toOtherGluing.partner = G.partner := funext fun f => by
    obtain ⟨⟨f, b⟩, rfl⟩ := side.surjective f
    refine (T.toOtherGluing_partner_side (f, b)).trans ?_
    cases b
    · rfl
    · exact (G.partner_partner _).symm
  have hv : T.toOtherGluing.vertexMap = G.vertexMap := funext fun f => by
    obtain ⟨⟨f, b⟩, rfl⟩ := side.surjective f
    refine (T.toOtherGluing_vertexMap_side (f, b)).trans ?_
    cases b
    · rfl
    · exact (G.vertexMap_partner _).symm
  have key : ∀ p v h₁ h₂ h₃ h₄ h₅, p = G.partner → v = G.vertexMap →
      Canon.TetrahedralGluing.mk G.Tetrahedron p v h₁ h₂ h₃ h₄ G.IsIdealCorner h₅ = G := by
    rintro _ _ _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ hp hv

/-- Two triangulations of the proofs are equal when their gluings are and their homeomorphisms to
the manifold agree. -/
theorem gluedTriangulation_ext {M : Type*} [TopologicalSpace M] {S S' : Canon.GluedTriangulation M}
    (h : S.toTetrahedralGluing = S'.toTetrahedralGluing)
    (h' : ∀ p p', p ≍ p' → S.homeomorph (Quot.mk _ p) = S'.homeomorph (Quot.mk _ p')) : S = S' := by
  obtain ⟨G, e⟩ := S
  obtain ⟨G', e'⟩ := S'
  cases h
  refine congrArg _ (Subtype.ext (Homeomorph.ext ?_))
  rintro ⟨p⟩
  exact h' p p HEq.rfl

/-- **Triangulations of a 3-manifold.** Every triangulation of the proofs comes from an official
one: the same tetrahedra, gluings, ideal vertices and homeomorphism to the manifold, the faces being
listed with their sides in an order. -/
theorem surjective_toOtherTriangulation {M : Type*} [TopologicalSpace M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) :
    Function.Surjective fun T : TuraevViro.GluedTetrahedra M => T.toOtherTriangulation hM := by
  rintro ⟨G, e, he⟩
  obtain ⟨M₀, _, T, rfl⟩ := exists_toOtherGluing_eq G
  let T' : TuraevViro.GluedTetrahedra M := { T with homeo := T.otherSpaceHomeomorph.trans e }
  have h : T'.sideMap = T.sideMap := by
    funext ⟨f, b⟩
    cases b <;> rfl
  refine ⟨T', gluedTriangulation_ext ?_ fun p p' hp => ?_⟩
  · unfold TuraevViro.GluedTetrahedra.toOtherTriangulation TuraevViro.GluedTetrahedra.toOtherGluing
    simp only [h]
    rfl
  · cases hp
    rfl

/-- **Edges of a triangulation.** An official triangulation `T` of a 3-manifold and the same
triangulation in the proofs have the same edges, the edge of a tetrahedron between two of its
vertices going to the edge between the same vertices. By `surjective_toOtherTriangulation` this
covers every triangulation of the proofs. -/
theorem exists_triangulation_edge_equiv {M : Type*} [TopologicalSpace M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (T : TuraevViro.GluedTetrahedra M) :
    ∃ e : T.Edge ≃ (T.toOtherTriangulation hM).Edge, ∀ t a b h,
      e (T.edge t ⟨{a, b}, Finset.card_pair h⟩) = (T.toOtherTriangulation hM).edge t a b h :=
  ⟨T.otherEdgeEquiv, T.otherEdgeEquiv_edge⟩

/-- **Vertices of a gluing.** The vertices of a gluing of the proofs are the official cusps of the
triangulation that it comes from: both are the corners of the tetrahedra up to the gluings. By
`exists_toOtherGluing_eq` this covers every gluing of the proofs. -/
theorem exists_cusp_equiv {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M) :
    ∃ e : T.Cusp ≃ T.toOtherGluing.Vertex,
      ∀ t a, e (T.cuspAt t a) = T.toOtherGluing.vertex t a := by
  let e : T.Cusp ≃ T.toOtherGluing.Vertex :=
    { toFun := Quot.map id fun _ _ => T.vertexRel_of_vertexStep
      invFun := Quot.lift (Quot.mk _) fun _ _ h => (T.vertexStep_of_vertexRel h).elim
        (fun h => Quot.sound h) fun h => (Quot.sound h).symm
      left_inv := by rintro ⟨x⟩; rfl
      right_inv := by rintro ⟨x⟩; rfl }
  exact ⟨e, fun _ _ => rfl⟩

end Published3.Links.Gluing

end
