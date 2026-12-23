/-
Two ideal triangulations by two tetrahedra, with their edges.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Lemmas.TuraevViro.EdgeClasses

/-!
# The ideal doubled tetrahedron and the figure-eight triangulation

Both are triangulations of the space that they glue, stated reducibly so that their finite
combinatorics can be decided.

* `doubled`: `doubledTetrahedron` with all vertices ideal; its six edges.
* `figureEight`: two tetrahedra glued by four odd permutations, the triangulation of the
  complement of the figure-eight knot; its two edges.
-/

namespace TuraevViro.IdealExamples

open GluedTetrahedra

/-- The doubled tetrahedron with all vertices ideal. -/
abbrev doubled :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- It is the doubled tetrahedron of the lemma library. -/
theorem doubled_eq : doubled = doubledTetrahedron fun _ => True := rfl

/-- Its edges are those of a tetrahedron. -/
theorem edge_doubled_eq_iff (t t' : Bool) (s s' : TetEdge) :
    doubled.edge t s = doubled.edge t' s' ↔ s = s' :=
  ⟨fun h =>
    (congrArg (doubledTetrahedron.edgeEquiv fun _ => True) h : s = s'),
    fun h => h ▸ (doubledTetrahedron.edgeEquiv fun _ => True).injective (by
      rw [show doubled.edge t s = (doubledTetrahedron fun _ => True).edge t s from rfl,
        show doubled.edge t' s = (doubledTetrahedron fun _ => True).edge t' s from rfl,
        doubledTetrahedron.edgeEquiv_edge, doubledTetrahedron.edgeEquiv_edge])⟩

/-- The gluing maps of the four faces of the figure-eight triangulation. -/
@[reducible] def figureEightPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 1, 3, 2], ![1, 2, 3, 0], ![2, 3, 1, 0], ![2, 1, 0, 3]] f
  invFun := ![![0, 1, 3, 2], ![3, 0, 1, 2], ![3, 2, 0, 1], ![2, 1, 0, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of its faces: the face `f` joins the side opposite to `f` of the first tetrahedron
to a side of the second. -/
@[reducible] def figureEightSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := (p.2, if p.2 then figureEightPerm p.1 p.1 else p.1)
  invFun q := (if q.1 then ![0, 2, 1, 3] q.2 else q.2, q.1)
  left_inv := by decide
  right_inv := by decide

/-- The triangulation of the complement of the figure-eight knot by two ideal tetrahedra. -/
abbrev figureEight :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := figureEightSide
  perm := figureEightPerm
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Whether an edge of a tetrahedron lies on the first of the two edges of the triangulation. -/
@[reducible] def onFirstEdge (x : Bool × TetEdge) : Bool :=
  decide ((x.1, x.2.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
    (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4))))

/-- One gluing step along an edge, from either tetrahedron to the other. -/
@[reducible] def edgeWalk (x : Bool × TetEdge) : Bool × TetEdge :=
  if x.1 then
    (false, ⟨x.2.1.image (figureEightPerm (if 3 ∉ x.2.1 then 3 else if 1 ∉ x.2.1 then 2 else
      1)).symm, (Finset.card_image_of_injective _ (Equiv.injective _)).trans x.2.2⟩)
  else
    (true, ⟨x.2.1.image (figureEightPerm (if 0 ∉ x.2.1 then 0 else if 1 ∉ x.2.1 then 1 else 2)),
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans x.2.2⟩)

/-- The figure-eight triangulation has two edges, told apart by `onFirstEdge`. -/
theorem edge_figureEight_eq_iff (t t' : Bool) (s s' : TetEdge) :
    figureEight.edge t s = figureEight.edge t' s' ↔ onFirstEdge (t, s) = onFirstEdge (t', s') := by
  constructor
  · intro h
    have hc : ∀ x y : Bool × TetEdge, figureEight.EdgeStep x y → onFirstEdge x = onFirstEdge y := by
      unfold GluedTetrahedra.EdgeStep
      decide +kernel
    exact congrArg (Quot.lift _ hc) h
  · intro h
    have hstep : ∀ x : Bool × TetEdge,
        figureEight.edge (edgeWalk x).1 (edgeWalk x).2 = figureEight.edge x.1 x.2 := by
      intro x
      have e : ∀ x : Bool × TetEdge, (∃ f : Fin 4, x.1 = (figureEightSide (f, false)).1 ∧
          (figureEightSide (f, false)).2 ∉ x.2.1 ∧ (edgeWalk x).1 = (figureEightSide (f, true)).1 ∧
            (edgeWalk x).2.1 = x.2.1.image (figureEightPerm f)) ∨
          ∃ f : Fin 4, (edgeWalk x).1 = (figureEightSide (f, false)).1 ∧
            (figureEightSide (f, false)).2 ∉ (edgeWalk x).2.1 ∧
              x.1 = (figureEightSide (f, true)).1 ∧
                x.2.1 = (edgeWalk x).2.1.image (figureEightPerm f) := by
        decide +kernel
      rcases e x with h | h
      · exact (Quot.sound h).symm
      · exact Quot.sound h
    have hreach : ∀ x : Bool × TetEdge, ∃ k : Fin 5, edgeWalk^[k] x =
        if onFirstEdge x then (false, ⟨{0, 1}, rfl⟩) else (false, ⟨{0, 2}, rfl⟩) := by
      decide +kernel
    have hwalk : ∀ (k : ℕ) (x : Bool × TetEdge),
        figureEight.edge (edgeWalk^[k] x).1 (edgeWalk^[k] x).2 = figureEight.edge x.1 x.2 := by
      intro k
      induction k with
      | zero => exact fun x => rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply, ih, hstep]
    obtain ⟨k, hk⟩ := hreach (t, s)
    obtain ⟨k', hk'⟩ := hreach (t', s')
    rw [h] at hk
    have e1 := hwalk k (t, s)
    have e2 := hwalk k' (t', s')
    rw [hk] at e1
    rw [hk'] at e2
    exact e1.symm.trans e2

/-- Every edge of the figure-eight triangulation is that of `{0, 1}` or that of `{0, 2}` in the
first tetrahedron. -/
theorem edge_cases (e : figureEight.Edge) :
    e = figureEight.edge false ⟨{0, 1}, rfl⟩ ∨ e = figureEight.edge false ⟨{0, 2}, rfl⟩ := by
  induction e using Quot.ind with
  | _ x =>
    cases h : onFirstEdge x
    · exact Or.inr ((edge_figureEight_eq_iff _ _ _ _).2 (h.trans (by decide)))
    · exact Or.inl ((edge_figureEight_eq_iff _ _ _ _).2 (h.trans (by decide)))

end TuraevViro.IdealExamples
