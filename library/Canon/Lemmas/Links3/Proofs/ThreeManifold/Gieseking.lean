/-
The Gieseking manifold from two gluings of a tetrahedron.
-/
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Published3.ThreeManifold.Gieseking

/-!
# The Gieseking manifold from two gluings of a tetrahedron

The triangulation by one tetrahedron with a Klein bottle cusp that serves as an example in the
proofs is the ideal triangulation of the Gieseking manifold with its vertices renumbered.

## Main definitions

* `Published3.Links.Gieseking.Renaming`: a renaming of the tetrahedra, faces and vertices of one
  triangulation that gives another.
* `Published3.Links.Gieseking.Renaming.homeo`: the triangulated spaces are then homeomorphic.
* `Published3.Links.Gieseking.renumbering`: the two triangulations by one tetrahedron.
-/

open Equiv TuraevViro
open TuraevViro.GluedTetrahedra.IndexExamples (nonorientable)

noncomputable section

namespace Published3.Links.Gieseking

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A renaming of the tetrahedra and the faces of the triangulation `T`, and of the vertices of each
tetrahedron, that gives the triangulation `T'`. -/
structure Renaming (T : GluedTetrahedra M) (T' : GluedTetrahedra M') where
  /-- The new names of the tetrahedra. -/
  tet : T.Tet ≃ T'.Tet
  /-- The new names of the faces. -/
  face : T.Face ≃ T'.Face
  /-- The new numbers of the vertices of each tetrahedron. -/
  num : T.Tet → Perm (Fin 4)
  /-- The sides of each face correspond, in their order. -/
  side : ∀ f b,
    T'.side (face f, b) = (tet (T.side (f, b)).1, num (T.side (f, b)).1 (T.side (f, b)).2)
  /-- The gluing maps correspond. -/
  perm : ∀ f a,
    T'.perm (face f) (num (T.side (f, false)).1 a) = num (T.side (f, true)).1 (T.perm f a)
  /-- The ideal vertices correspond. -/
  ideal : ∀ t a, T'.ideal (tet t) (num t a) ↔ T.ideal t a

namespace Renaming

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (R : Renaming T T')

/-- The renaming read backwards. -/
def symm : Renaming T' T where
  tet := R.tet.symm
  face := R.face.symm
  num t := (R.num (R.tet.symm t)).symm
  side f b := by
    obtain ⟨f, rfl⟩ := R.face.surjective f
    simp [R.side]
  perm f a := by
    obtain ⟨f, rfl⟩ := R.face.surjective f
    simp [R.side, Equiv.eq_symm_apply, ← R.perm]
  ideal t a := by
    obtain ⟨t, rfl⟩ := R.tet.surjective t
    simp [← R.ideal]

/-- The point of a tetrahedron with the same barycentric coordinates at the renumbered vertices. -/
def coords (t : T.Tet) (x : truncatedTetrahedron (T.ideal t)) :
    truncatedTetrahedron (T'.ideal (R.tet t)) :=
  ⟨fun a => x.1 ((R.num t).symm a),
    ⟨fun _ => x.2.1.1 _, (Equiv.sum_comp (R.num t).symm x.1).trans x.2.1.2⟩,
    fun a ha => x.2.2 _ ((R.ideal _ _).1 (by simpa using ha))⟩

/-- The renamed points of all tetrahedra. -/
def point (p : Σ t, truncatedTetrahedron (T.ideal t)) : Σ t, truncatedTetrahedron (T'.ideal t) :=
  ⟨R.tet p.1, R.coords p.1 p.2⟩

/-- Glued points have glued images. -/
theorem glueStep_point {p q : Σ t, truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal p q) :
    GlueStep T'.side T'.perm T'.ideal (R.point p) (R.point q) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := q
  obtain ⟨f, rfl : t = _, hx, rfl : t' = _, hy⟩ := h
  refine ⟨R.face f, by rw [R.side]; rfl, ?_, by rw [R.side]; rfl, ?_⟩
  · rw [R.side]
    simpa [point, coords] using hx
  · funext a
    obtain ⟨a, rfl⟩ := (T'.perm (R.face f)).surjective a
    obtain ⟨a, rfl⟩ := (R.num (T.side (f, false)).1).surjective a
    rw [Function.comp_apply, symm_apply_apply, R.perm]
    simpa [point, coords] using congrFun hy (T.perm f a)

/-- Renaming back gives the old point. -/
theorem symm_point (p : Σ t, truncatedTetrahedron (T.ideal t)) : R.symm.point (R.point p) = p := by
  obtain ⟨t, x⟩ := p
  exact Sigma.subtype_ext (by simp [point, coords, symm]) (by funext a; simp [point, coords, symm])

/-- Renaming forth gives the new point. -/
theorem point_symm (p : Σ t, truncatedTetrahedron (T'.ideal t)) :
    R.point (R.symm.point p) = p := by
  obtain ⟨t, x⟩ := p
  exact Sigma.subtype_ext (by simp [point, coords, symm]) (by funext a; simp [point, coords, symm])

/-- In each tetrahedron the new coordinates depend continuously on the old ones. -/
theorem continuous_coords (t : T.Tet) : Continuous (R.coords t) := by
  unfold coords
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  exact (continuous_apply _).comp continuous_subtype_val

/-- The new point depends continuously on the old one. -/
theorem continuous_point : Continuous R.point :=
  Continuous.sigma_map (f₁ := R.tet) R.continuous_coords

/-- The spaces glued from the tetrahedra are homeomorphic. -/
def gluedHomeo : GluedSpace T.side T.perm T.ideal ≃ₜ GluedSpace T'.side T'.perm T'.ideal where
  toFun := Quot.map R.point fun _ _ => R.glueStep_point
  invFun := Quot.map R.symm.point fun _ _ => R.symm.glueStep_point
  left_inv := Quot.ind fun p => congrArg (Quot.mk _) (R.symm_point p)
  right_inv := Quot.ind fun p => congrArg (Quot.mk _) (R.point_symm p)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp R.continuous_point)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp R.symm.continuous_point)

/-- The triangulated spaces are homeomorphic, by the renaming of the points of each tetrahedron. -/
def homeo : M ≃ₜ M' :=
  T.homeo.symm.trans (R.gluedHomeo.trans T'.homeo)

/-- A point of a tetrahedron goes to the point with the same coordinates at the renumbered
vertices. -/
theorem homeo_mk (p : Σ t, truncatedTetrahedron (T.ideal t)) :
    R.homeo (T.homeo (Quot.mk _ p)) = T'.homeo (Quot.mk _ (R.point p)) :=
  congrArg (fun x => T'.homeo (R.gluedHomeo x)) (T.homeo.symm_apply_apply (Quot.mk _ p))

end Renaming

/-- The triangulation of the proofs is that of the Gieseking manifold with the vertices `0, 1, 2, 3`
of the tetrahedron renumbered as `1, 3, 2, 0`. -/
def renumbering : Renaming nonorientable gieseking where
  tet := .ofUnique _ _
  face := .refl _
  num _ := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
  side := by decide
  perm := by decide
  ideal _ _ := Iff.rfl

/-- The renumbering of the vertices is even. -/
theorem sign_num (t : Fin 1) : Perm.sign (renumbering.num t) = 1 := by
  decide +revert

end Published3.Links.Gieseking
