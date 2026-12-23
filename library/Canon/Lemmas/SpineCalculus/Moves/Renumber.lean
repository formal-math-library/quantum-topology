/-
Linked triangulations with their vertices renumbered.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy
import Canon.Lemmas.ThreeDIndex.Relabelling

/-!
# Renumbered linked triangulations

A linked triangulation with the vertices of each tetrahedron renumbered is carried to by the
identity of the space.

## Main definitions

* `SpineCalculus.LinkedTriangulation.renumber`: the renumbered linked triangulation.
* `SpineCalculus.LinkedTriangulation.carryingRenumber`: the identity carries to it.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- A point with given coordinates after renumbering. -/
theorem tetrahedronMap_relabel {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
    (σ : T.Tet → Equiv.Perm (Fin 4)) (t : T.Tet)
    (y : TuraevViro.truncatedTetrahedron ((T.relabel (Equiv.refl _) σ).ideal t)) :
    (T.relabel (Equiv.refl _) σ).tetrahedronMap t y =
      T.tetrahedronMap t (simplexPoint hT t (renamePoint (σ t)⁻¹ ⟨y.1, y.2.1⟩)) :=
  rfl

/-- Renumbering keeps quasi-regularity. -/
theorem isQuasiRegular_relabel {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
    (σ : T.Tet → Equiv.Perm (Fin 4)) : (T.relabel (Equiv.refl _) σ).IsQuasiRegular := by
  refine ⟨fun t a => hT.1 t _, fun t x y h => Subtype.ext (funext fun a => ?_)⟩
  rw [tetrahedronMap_relabel hT, tetrahedronMap_relabel hT] at h
  have h' := congrFun (congrArg Subtype.val (hT.2 t h)) ((σ t).symm a)
  change x.1 ((σ t) ((σ t).symm a)) = y.1 ((σ t) ((σ t).symm a)) at h'
  rwa [Equiv.apply_symm_apply] at h'

/-- The corner with the new number is the old one. -/
theorem cornerPoint_relabel {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
    (σ : T.Tet → Equiv.Perm (Fin 4)) (t : T.Tet) (a : Fin 4) :
    cornerPoint (isQuasiRegular_relabel hT σ) t (σ t a) = cornerPoint hT t a := by
  rw [cornerPoint, tetrahedronMap_relabel hT]
  exact congrArg (T.tetrahedronMap t) (congrArg (simplexPoint hT t) ((renamePoint_vertex _ _).trans
    (Subtype.ext (by simp))))

/-- An edge between two corners after renumbering. -/
theorem relabelEdge_edgeOf {T : GluedTetrahedra M} (σ : T.Tet → Equiv.Perm (Fin 4)) (t : T.Tet)
    {a b : Fin 4} (h : a ≠ b) :
    T.relabelEdge (Equiv.refl _) σ (edgeOf T t a b) =
      edgeOf (T.relabel (Equiv.refl _) σ) t (σ t a) (σ t b) := by
  rw [edgeOf_eq h, edgeOf_eq ((σ t).injective.ne h)]
  exact congrArg ((T.relabel (Equiv.refl _) σ).edge t) (Subtype.ext (by simp [Finset.image_insert]))

/-- Renumbering keeps the ends of an edge. -/
theorem edgeEnds_relabelEdge {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
    (σ : T.Tet → Equiv.Perm (Fin 4)) (e : T.Edge) :
    edgeEnds (isQuasiRegular_relabel hT σ) (T.relabelEdge (Equiv.refl _) σ e) = edgeEnds hT e := by
  obtain ⟨t, a, b, h, rfl⟩ := exists_edgeOf_eq e
  rw [relabelEdge_edgeOf σ t h, edgeEnds_edgeOf _ ((σ t).injective.ne h), edgeEnds_edgeOf _ h,
    cornerPoint_relabel, cornerPoint_relabel]

namespace LinkedTriangulation

variable (X : LinkedTriangulation M) (σ : X.tri.Tet → Equiv.Perm (Fin 4))

/-- A linked triangulation with the vertices of each tetrahedron renumbered. -/
@[reducible]
def renumber : LinkedTriangulation M where
  tri := X.tri.relabel (Equiv.refl _) σ
  quasiRegular := isQuasiRegular_relabel X.quasiRegular σ
  linkEdges := X.tri.relabelEdge (Equiv.refl _) σ '' X.linkEdges
  ncard_ends t b := by
    obtain ⟨a, rfl⟩ := (σ t).surjective b
    rw [cornerPoint_relabel X.quasiRegular σ t a]
    have h : {e ∈ X.tri.relabelEdge (Equiv.refl _) σ '' X.linkEdges |
          cornerPoint X.quasiRegular t a ∈ edgeEnds (isQuasiRegular_relabel X.quasiRegular σ) e} =
        X.tri.relabelEdge (Equiv.refl _) σ ''
          {e ∈ X.linkEdges | cornerPoint X.quasiRegular t a ∈ edgeEnds X.quasiRegular e} := by
      ext e
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hp⟩
        exact ⟨e, ⟨he, by rwa [edgeEnds_relabelEdge] at hp⟩, rfl⟩
      · rintro ⟨e, ⟨he, hp⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, by rwa [edgeEnds_relabelEdge]⟩
    rw [h, Set.ncard_image_of_injective _ (Equiv.injective _)]
    exact X.ncard_ends t a
  nonempty := X.nonempty.image _

/-- The identity carries a linked triangulation to the renumbered one. -/
def carryingRenumber : Carrying (Homeomorph.refl M) X (X.renumber σ) where
  tet := Equiv.refl _
  vertex := σ
  map_eq t x := by
    refine Eq.trans ?_ (tetrahedronMap_relabel X.quasiRegular σ t _).symm
    exact congrArg (X.tri.tetrahedronMap t) (congrArg (simplexPoint X.quasiRegular t)
      (Subtype.ext (funext fun a => (congrArg x.1 ((σ t).symm_apply_apply a)).symm)))
  link_iff t a b h := by
    show edgeOf (X.tri.relabel (Equiv.refl _) σ) t (σ t a) (σ t b) ∈ _ ↔ _
    rw [← relabelEdge_edgeOf σ t h]
    exact (Equiv.injective _).mem_set_image

end LinkedTriangulation

end SpineCalculus

end
