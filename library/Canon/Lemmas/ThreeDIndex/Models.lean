/-
Small ideal triangulations on which the notions of the 3D index are tested.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp

/-!
# Small ideal triangulations

* `twistedDouble`, `orientedDouble`, `nonorientable`, `foldedTetrahedron`, `unbalanced`: small
  gluings.
* `twoCusped`: two torus cusps.
* `figureEightThree`, `figureEightFour`: the figure-eight triangulation after a move.
* `quotEquiv`: the classes of a finite quotient, from a classifying function.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples
open FigureEightCusp (ofValues)

/-- The gluing maps of `twistedDouble`. -/
@[reducible] def twistedDoublePerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide),
    ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)]

/-- The sides of the faces of `twistedDouble`. -/
@[reducible] def twistedDoubleSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := if p.2 then ![(true, 0), (true, 1), (true, 2), (true, 3)] p.1
    else ![(false, 0), (false, 1), (false, 2), (false, 3)] p.1
  invFun q := if q.1 then ![(0, true), (1, true), (2, true), (3, true)] q.2 else
    ![(0, false), (1, false), (2, false), (3, false)] q.2
  left_inv := by decide
  right_inv := by decide

/-- Two tetrahedra with one torus cusp and a normal torus or Klein bottle that is not a vertex link. -/
abbrev twistedDouble :
    GluedTetrahedra (GluedSpace twistedDoubleSide twistedDoublePerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := twistedDoubleSide
  perm := twistedDoublePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `orientedDouble`. -/
@[reducible] def orientedDoublePerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `orientedDouble`. -/
@[reducible] def orientedDoubleSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := if p.2 then ![(true, 1), (true, 0), (true, 2), (true, 3)] p.1
    else ![(false, 0), (false, 1), (false, 2), (false, 3)] p.1
  invFun q := if q.1 then ![(1, true), (0, true), (2, true), (3, true)] q.2 else
    ![(0, false), (1, false), (2, false), (3, false)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The double of a tetrahedron, numbered so that the gluings respect orientations: its four cusps are spheres. -/
abbrev orientedDouble :
    GluedTetrahedra (GluedSpace orientedDoubleSide orientedDoublePerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := orientedDoubleSide
  perm := orientedDoublePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `nonorientable`. -/
@[reducible] def nonorientablePerm : Fin 2 → Equiv.Perm (Fin 4) :=
  ![ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide),
    ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)]

/-- The sides of the faces of `nonorientable`. -/
@[reducible] def nonorientableSide : Fin 2 × Bool ≃ Fin 1 × Fin 4 where
  toFun p := if p.2 then ![(0, 0), (0, 3)] p.1
    else ![(0, 1), (0, 2)] p.1
  invFun q := (![![(0, true), (0, false), (1, false), (1, true)]] : Fin 1 → Fin 4 → Fin 2 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- One tetrahedron glued to itself with one Klein bottle cusp, as in the Gieseking manifold. -/
abbrev nonorientable :
    GluedTetrahedra (GluedSpace nonorientableSide nonorientablePerm fun _ _ => True) where
  Tet := Fin 1
  Face := Fin 2
  side := nonorientableSide
  perm := nonorientablePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `foldedTetrahedron`. -/
@[reducible] def foldedTetrahedronPerm : Fin 2 → Equiv.Perm (Fin 4) :=
  ![ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)]

/-- The sides of the faces of `foldedTetrahedron`. -/
@[reducible] def foldedTetrahedronSide : Fin 2 × Bool ≃ Fin 1 × Fin 4 where
  toFun p := if p.2 then ![(0, 3), (0, 1)] p.1
    else ![(0, 2), (0, 0)] p.1
  invFun q := (![![(1, false), (1, true), (0, false), (0, true)]] : Fin 1 → Fin 4 → Fin 2 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- One tetrahedron glued to itself so that its cusp is a sphere. -/
abbrev foldedTetrahedron :
    GluedTetrahedra (GluedSpace foldedTetrahedronSide foldedTetrahedronPerm fun _ _ => True) where
  Tet := Fin 1
  Face := Fin 2
  side := foldedTetrahedronSide
  perm := foldedTetrahedronPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `unbalanced`. -/
@[reducible] def unbalancedPerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)]

/-- The sides of the faces of `unbalanced`. -/
@[reducible] def unbalancedSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(0, 1), (2, 1), (1, 3), (1, 0), (2, 2), (0, 0)] p.1
    else ![(0, 2), (1, 2), (2, 3), (1, 1), (2, 0), (0, 3)] p.1
  invFun q := (![![(5, true), (0, true), (0, false), (5, false)],
    ![(3, true), (3, false), (1, false), (2, true)],
    ![(4, false), (1, true), (4, true), (2, false)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Three tetrahedra with two cusps, of Euler characteristics `2` and `-2`. -/
abbrev unbalanced :
    GluedTetrahedra (GluedSpace unbalancedSide unbalancedPerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := unbalancedSide
  perm := unbalancedPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `figureEightThree`. -/
@[reducible] def figureEightThreePerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `figureEightThree`. -/
@[reducible] def figureEightThreeSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(1, 3), (1, 0), (2, 1), (2, 0), (2, 3), (2, 2)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(1, true), (4, false), (5, false), (0, true)],
    ![(3, true), (2, true), (5, true), (4, true)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- The triangulation by three tetrahedra that a 2–3 move makes from `figureEight`. -/
abbrev figureEightThree :
    GluedTetrahedra (GluedSpace figureEightThreeSide figureEightThreePerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := figureEightThreeSide
  perm := figureEightThreePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `figureEightFour`. -/
@[reducible] def figureEightFourPerm : Fin 8 → Equiv.Perm (Fin 4) :=
  ![ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `figureEightFour`. -/
@[reducible] def figureEightFourSide : Fin 8 × Bool ≃ Fin 4 × Fin 4 where
  toFun p := if p.2 then ![(2, 3), (2, 2), (1, 1), (1, 3), (3, 3), (3, 2), (3, 1), (3, 0)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 0), (2, 1)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(4, false), (2, true), (5, false), (3, true)],
    ![(6, false), (7, false), (1, true), (0, true)],
    ![(7, true), (6, true), (5, true), (4, true)]] : Fin 4 → Fin 4 → Fin 8 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- The triangulation by four tetrahedra that a 0–2 move makes from `figureEight`. -/
abbrev figureEightFour :
    GluedTetrahedra (GluedSpace figureEightFourSide figureEightFourPerm fun _ _ => True) where
  Tet := Fin 4
  Face := Fin 8
  side := figureEightFourSide
  perm := figureEightFourPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `twoCusped`. -/
@[reducible] def twoCuspedPerm : Fin 8 → Equiv.Perm (Fin 4) :=
  ![ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide),
    ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)]

/-- The sides of the faces of `twoCusped`. -/
@[reducible] def twoCuspedSide : Fin 8 × Bool ≃ Fin 4 × Fin 4 where
  toFun p := if p.2 then ![(1, 2), (3, 0), (1, 1), (2, 2), (2, 0), (3, 2), (3, 1), (3, 3)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 1), (2, 3)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(4, false), (2, true), (0, true), (5, false)],
    ![(4, true), (6, false), (3, true), (7, false)],
    ![(1, true), (6, true), (5, true), (7, true)]] : Fin 4 → Fin 4 → Fin 8 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Four tetrahedra with two torus cusps. -/
abbrev twoCusped :
    GluedTetrahedra (GluedSpace twoCuspedSide twoCuspedPerm fun _ _ => True) where
  Tet := Fin 4
  Face := Fin 8
  side := twoCuspedSide
  perm := twoCuspedPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- If every element other than the root of its class is related to one of smaller rank, then two
elements are identified in the quotient exactly when they have the same class. -/
theorem quot_mk_eq_iff {α κ : Type*} {r : α → α → Prop} (cls : α → κ)
    (hcls : ∀ x y, r x y → cls x = cls y) (root : κ → α) (rank : α → ℕ)
    (h : ∀ x, x = root (cls x) ∨ ∃ y, rank y < rank x ∧ (r x y ∨ r y x)) (x y : α) :
    Quot.mk r x = Quot.mk r y ↔ cls x = cls y := by
  have reach : ∀ n x, rank x = n → Quot.mk r x = Quot.mk r (root (cls x)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      obtain he | ⟨y, hy, hr⟩ := h x
      · exact congrArg _ he
      · have hxy : Quot.mk r x = Quot.mk r y :=
          hr.elim (fun a => Quot.sound a) fun a => (Quot.sound a).symm
        have hc : cls x = cls y := hr.elim (hcls x y) fun a => (hcls y x a).symm
        rw [hxy, hc]
        exact ih _ (hx ▸ hy) y rfl
  refine ⟨fun e => congrArg (Quot.lift cls hcls) e, fun e => ?_⟩
  rw [reach _ x rfl, reach _ y rfl, e]

/-- The quotient is in bijection with the classes. -/
def quotEquiv {α κ : Type*} {r : α → α → Prop} (cls : α → κ)
    (hcls : ∀ x y, r x y → cls x = cls y) (root : κ → α) (rank : α → ℕ)
    (h : ∀ x, x = root (cls x) ∨ ∃ y, rank y < rank x ∧ (r x y ∨ r y x))
    (hroot : ∀ c, cls (root c) = c) : Quot r ≃ κ where
  toFun := Quot.lift cls hcls
  invFun c := Quot.mk r (root c)
  left_inv q := by
    induction q using Quot.ind with
    | _ x => exact (quot_mk_eq_iff cls hcls root rank h (root (cls x)) x).2 (hroot (cls x))
  right_inv := hroot

/-- The signed arcs of a meridian of the figure-eight knot: two arcs, as in `shortLoop`. -/
@[reducible] def meridianWeight (t : Bool) (a c : Fin 4) : ℤ :=
  if (t, a, c) = (false, 0, 1) then 1 else if (t, a, c) = (true, 2, 0) then -1 else 0

/-- The signed arcs of a longitude of the figure-eight knot: eight arcs, one in each triangle. -/
@[reducible] def longitudeWeight (t : Bool) (a c : Fin 4) : ℤ :=
  if c = (if t then ![1, 0, 1, 0] a else ![2, 0, 0, 2] a) then (if t then 1 else -1) else 0

end TuraevViro.GluedTetrahedra.IndexExamples

end
