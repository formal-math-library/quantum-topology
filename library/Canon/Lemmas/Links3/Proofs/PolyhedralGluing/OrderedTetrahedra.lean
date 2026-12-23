import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Published3.PolyhedralGluing.Triangulation

/-!
# The complex of ordered tetrahedra is the gluing of a triangulation

The proof glues tetrahedra with labelled corners along the faces that have the same labels. These
data are an official triangulation, and its gluing of polyhedra is the complex of the proof.

## Main definition

* `Published3.Links.OrderedTetrahedra.triangulation h`: the triangulation.

## Main result

* `Published3.Links.OrderedTetrahedra.exists_equiv_ofTriangulation`
-/

namespace Published3.Links.OrderedTetrahedra

open NormalSurfaces.Knottedness Simplicial PolyhedralGluing CombinatorialMap

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- The face glued to a face, with the bijection of the corners that keeps the labels. -/
def pairing (p : Fin n × Fin 4) : Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4)) :=
  (Stage.partner v p).pmap (fun q e => (q, Stage.matchPerm h e))
    fun _ => (Stage.partner_eq_some_iff h).1

/-- The glued faces are those with the same labels. -/
theorem pairing_eq_some_iff {p q : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)} :
    pairing h p = some (q, σ) ↔ ∃ e : Stage.Matched v p q, Stage.matchPerm h e = σ := by
  simp only [pairing, Option.pmap_eq_some_iff, Stage.partner_eq_some_iff h]
  constructor
  · rintro ⟨q', e, -, h1⟩
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h1
    exact ⟨e, h2.symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨q, e, e, rfl⟩

/-- The **triangulation** of tetrahedra with labelled corners in which the faces with the same
labels are glued. -/
def triangulation : PartialGluing n where
  pairing := pairing h
  pairing_symm p q σ hp := by
    obtain ⟨e, rfl⟩ := (pairing_eq_some_iff h).1 hp
    exact (pairing_eq_some_iff h).2 ⟨e.symm, rfl⟩
  pairing_ne p q σ hp := by
    obtain ⟨e, -⟩ := (pairing_eq_some_iff h).1 hp
    exact fun hq => e.1 (congrArg Prod.fst hq)
  pairing_opposite p q σ hp := by
    obtain ⟨e, rfl⟩ := (pairing_eq_some_iff h).1 hp
    exact Stage.matchFun_opposite

/-- The triangulation is oriented. -/
theorem isOrientedGluing : IsOrientedGluing (triangulation h) := fun p q σ hp => by
  obtain ⟨e, rfl⟩ := (pairing_eq_some_iff h).1 hp
  exact Stage.sign_matchPerm h e

/-- A side of a face from its two corners. -/
def side (x : EdgeDart) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(x.1, far x), (Fin.succAbove_ne _ _).symm⟩

/-- Every side of a face of a tetrahedron is given by exactly one dart. -/
theorem bijective_side : Function.Bijective side := by decide +kernel

/-- The next side, the other side of the edge and the face. -/
theorem side_rot_flip : ∀ x, side (rot (flip x)) = tetrahedron.dual.rot (side x) ∧
    side (flip x) = tetrahedron.flip (side x) ∧ tetrahedron.face (side x) = apex x := by
  decide +kernel

/-- The side to which a side is glued. -/
theorem side_mapEdge : ∀ (σ : Equiv.Perm (Fin 4)) (x : EdgeDart),
    side (mapEdge σ (flip x)) = glueSide σ (side x) := by
  decide +kernel

/-- The sides of the faces of the complex are those of the triangulation. -/
noncomputable def sideEquiv :
    Fin h.simplicialComplex.size ≃ Fin n × (⊤ : SimpleGraph (Fin 4)).Dart :=
  (edgeDartEquiv n).trans ((Equiv.refl _).prodCongr (Equiv.ofBijective _ bijective_side))

/-- The sides to which the sides of the complex are glued, in coordinates. -/
theorem side_glueFun (y : Fin n × EdgeDart) :
    ((glueFun v y).1, side (glueFun v y).2) = gluedSide (triangulation h) (y.1, side y.2) := by
  have hp : (triangulation h).pairing (y.1, tetrahedron.face (side y.2)) =
      pairing h (y.1, apex y.2) := by rw [(side_rot_flip y.2).2.2]; rfl
  by_cases hk : kindOf v y = .glued
  · obtain ⟨q, e⟩ := exists_matched_of_kind h hk
    rw [(glueFun_of_matched h e).2.1, side_mapEdge]
    exact (gluedSide_of_eq_some (x := (y.1, side y.2))
      (hp.trans ((pairing_eq_some_iff h).2 ⟨e, rfl⟩))).symm
  · rw [glueFun_eq_self hk]
    refine (gluedSide_of_eq_none (hp.trans ?_)).symm
    simpa [pairing, kindOf] using hk

/-- **The complex of ordered tetrahedra is the gluing of polyhedra of a triangulation**: the sides
of the faces correspond, with the next sides, the other sides of the edges and the sides to which
they are glued. -/
theorem exists_equiv_ofTriangulation :
    ∃ e : Fin h.simplicialComplex.size ≃ Fin n × (⊤ : SimpleGraph (Fin 4)).Dart, ∀ x,
      e (h.simplicialComplex.next x) = (ofTriangulation (isOrientedGluing h)).next (e x) ∧
      e (h.simplicialComplex.flip x) = (ofTriangulation (isOrientedGluing h)).flip (e x) ∧
      e (h.simplicialComplex.glue x) = (ofTriangulation (isOrientedGluing h)).glue (e x) := by
  let c (y : Fin n × EdgeDart) : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart := (y.1, side y.2)
  refine ⟨sideEquiv h, fun x => ⟨?_, ?_, ?_⟩⟩
  · refine (congrArg c (edgeDartEquiv_lift _ _)).trans ?_
    refine (congrArg (fun y => c (y.1, rot y.2)) (edgeDartEquiv_lift flip x)).trans ?_
    exact Prod.ext rfl (side_rot_flip _).1
  · exact (congrArg c (edgeDartEquiv_lift _ _)).trans (Prod.ext rfl (side_rot_flip _).2.1)
  · exact (congrArg c (edgeDartEquiv_gluePerm h _)).trans (side_glueFun h _)

end Published3.Links.OrderedTetrahedra
