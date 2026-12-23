/-
The double of a tetrahedron and its reflection.
-/
import Canon.Lemmas.Links3.ThreeDIndex.TurnedCopy

/-!
# The double of a tetrahedron

Two ideal tetrahedra with all faces in common have a reflection that exchanges them and fixes the
faces.

* `Double.bipyramid`, `Double.move`: the two tetrahedra as a bipyramid, and the 2–3 move on them.
* `Double.reflection`: the reflection.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.Double

open SpineCalculus

/-- The sides of the four faces. -/
def side : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := (p.2, if p.2 then Equiv.swap 0 1 p.1 else p.1)
  invFun q := (if q.1 then Equiv.swap 0 1 q.2 else q.2, q.1)
  left_inv := by decide
  right_inv := by decide

/-- The space of two ideal tetrahedra with all faces in common. The vertices `0` and `1` of one are
the vertices `1` and `0` of the other. -/
abbrev Space : Type := GluedSpace side (fun _ => Equiv.swap 0 1) fun _ _ => True

/-- The triangulation of this space by the two tetrahedra. -/
abbrev gluing : GluedTetrahedra Space where
  Tet := Bool
  Face := Fin 4
  side := side
  perm _ := Equiv.swap 0 1
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The two tetrahedra as a bipyramid. -/
def bipyramid : Bipyramid gluing where
  tet := ![false, true]
  tet_injective := by decide
  order := ![1, Equiv.swap 1 2 * Equiv.swap 1 3]
  sign_order := by decide
  glue := by decide +kernel

/-- The 2–3 move on the two tetrahedra, in the same space. -/
abbrev move : TwoThreeMove gluing (bipyramid.subdivide fun _ _ => trivial) :=
  bipyramid.twoThreeMove fun _ _ => trivial

/-- The point with the same coordinates in the other tetrahedron. -/
def reflectPoint (p : Σ _ : Bool, IdealPiece) : Σ _ : Bool, IdealPiece :=
  ⟨!p.1, permPoint (Equiv.swap 0 1) p.2⟩

/-- Reflecting twice changes nothing. -/
theorem reflectPoint_reflectPoint (p : Σ _ : Bool, IdealPiece) :
    reflectPoint (reflectPoint p) = p := by
  simp [reflectPoint, permPoint_permPoint, permPoint_one]

/-- The reflection fixes the faces. -/
theorem mk_reflectPoint {p : Σ _ : Bool, IdealPiece} {a : Fin 4} (h : p.2.1 a = 0) :
    (Quot.mk _ (reflectPoint p) : Space) = Quot.mk _ p := by
  obtain ⟨t, x⟩ := p
  cases t
  · exact (Quot.sound ⟨a, rfl, h, rfl, rfl⟩).symm
  · refine Quot.sound ⟨Equiv.swap 0 1 a, rfl, ?_, rfl, funext fun b => ?_⟩
    · exact (permPoint_apply_apply _ _ _).trans h
    · exact (permPoint_apply_apply (Equiv.swap 0 1) x b).symm

/-- The reflection respects the gluings. -/
theorem mk_reflectPoint_eq (p q : Σ _ : Bool, IdealPiece)
    (h : GlueStep gluing.side gluing.perm gluing.ideal p q) :
    (Quot.mk _ (reflectPoint p) : Space) = Quot.mk _ (reflectPoint q) := by
  obtain ⟨f, -, hp, -, hq⟩ := id h
  have hq' : q.2.1 (Equiv.swap 0 1 f) = 0 := by
    rw [hq]
    exact (congrArg p.2.1 (Equiv.symm_apply_apply _ f)).trans hp
  exact (mk_reflectPoint hp).trans ((Quot.sound h).trans (mk_reflectPoint hq').symm)

theorem continuous_reflectPoint : Continuous reflectPoint := by
  refine continuous_sigma fun t => (continuous_sigmaMk (i := !t)).comp ?_
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  exact (continuous_apply _).comp continuous_subtype_val

/-- **The reflection** of the double of a tetrahedron. -/
def reflection : Space ≃ₜ Space where
  toFun := Quot.lift _ mk_reflectPoint_eq
  invFun := Quot.lift _ mk_reflectPoint_eq
  left_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) (reflectPoint_reflectPoint p)
  right_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) (reflectPoint_reflectPoint p)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_reflectPoint)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_reflectPoint)

end TuraevViro.GluedTetrahedra.Double

end
