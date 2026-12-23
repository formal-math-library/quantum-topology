/-
Small gluings of ideal tetrahedra, with their edges.
-/
import Canon.Lemmas.TuraevViro.IdealExamples

/-!
# Small gluings of ideal tetrahedra

* The figure-eight triangulation has two edges.
* `ForcedAngle`: two tetrahedra, one vertex and two edges, of valence five and seven, glued
  without regard to orientations.
* `DegreeOne`: two tetrahedra with an edge of valence one.
* `SphereCusp`: an oriented gluing of one tetrahedron with two edges, whose cusp is a sphere.
* `TwoCopies`, `EmptyGluing`: two copies of the figure-eight triangulation, and no tetrahedra.
-/

noncomputable section

namespace TuraevViro.IdealExamples

open GluedTetrahedra

/-- The two edges differ. -/
theorem edges_figureEight_ne :
    figureEight.edge false ⟨{0, 1}, rfl⟩ ≠ figureEight.edge false ⟨{0, 2}, rfl⟩ := by
  rw [Ne, edge_figureEight_eq_iff]
  decide

/-- As many edges as tetrahedra. -/
theorem card_edges_figureEight :
    Fintype.card figureEight.Edge = Fintype.card figureEight.Tet := by
  classical
  have h : (Finset.univ : Finset figureEight.Edge) =
      {figureEight.edge false ⟨{0, 1}, rfl⟩, figureEight.edge false ⟨{0, 2}, rfl⟩} := by
    ext x; rcases edge_cases x with rfl | rfl <;> simp
  rw [← Finset.card_univ, h, Finset.card_pair edges_figureEight_ne]
  rfl

end TuraevViro.IdealExamples

namespace TuraevViro.GluedTetrahedra.ForcedAngle

/-- The sides of the four faces. -/
def side : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p :=
    if p.2 then (![false, false, true, false] p.1, ![1, 3, 2, 0] p.1)
    else (![true, true, true, false] p.1, ![3, 0, 1, 2] p.1)
  invFun q :=
    if q.1 then ![(1, false), (2, false), (2, true), (0, false)] q.2
    else ![(3, true), (0, true), (3, false), (1, true)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps of the four faces. -/
def perm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 3, 2, 1], ![3, 0, 2, 1], ![1, 2, 0, 3], ![1, 2, 0, 3]] f
  invFun := ![![0, 3, 2, 1], ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 1, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The gluing, as a triangulation of the space that it glues. -/
abbrev gluing : GluedTetrahedra (GluedSpace side perm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edges of tetrahedra that form the edge of valence five. -/
abbrev five : Finset (Bool × Finset (Fin 4)) :=
  {(false, {0, 1}), (false, {1, 2}), (true, {0, 3}), (true, {1, 3}), (true, {2, 3})}

/-- The representative of valence five or seven. -/
abbrev rep (b : Bool) : TetEdge := if b then ⟨{0, 1}, rfl⟩ else ⟨{0, 2}, rfl⟩

/-- One step towards a representative. -/
def walk (x : Bool × TetEdge) : Bool × TetEdge :=
  if x.1 then
    if x.2.1 = {1, 3} then (false, ⟨{0, 1}, rfl⟩)
    else if x.2.1 = {2, 3} then (false, ⟨{1, 2}, rfl⟩)
    else if x.2.1 = {0, 3} then (true, ⟨{1, 3}, rfl⟩)
    else if x.2.1 = {0, 1} then (true, ⟨{0, 2}, rfl⟩)
    else (false, ⟨{0, 2}, rfl⟩)
  else if x.2.1 = {1, 2} then (false, ⟨{0, 1}, rfl⟩)
    else if x.2.1 = {0, 3} then (true, ⟨{0, 1}, rfl⟩)
    else if x.2.1 = {1, 3} then (false, ⟨{0, 3}, rfl⟩)
    else if x.2.1 = {2, 3} then (true, ⟨{1, 2}, rfl⟩)
    else x

/-- A step of the walk around an edge stays on its class. -/
theorem edge_walk (x : Bool × TetEdge) :
    gluing.edge (walk x).1 (walk x).2 = gluing.edge x.1 x.2 := by
  have h : ∀ x : Bool × TetEdge, walk x = x ∨
      (∃ f : Fin 4, x.1 = (side (f, false)).1 ∧ (side (f, false)).2 ∉ x.2.1 ∧
        (walk x).1 = (side (f, true)).1 ∧ (walk x).2.1 = x.2.1.image (perm f)) ∨
      ∃ f : Fin 4, (walk x).1 = (side (f, false)).1 ∧ (side (f, false)).2 ∉ (walk x).2.1 ∧
        x.1 = (side (f, true)).1 ∧ x.2.1 = (walk x).2.1.image (perm f) := by
    decide +kernel
  rcases h x with h | h | h
  · rw [h]
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- Every side lies in the class of one of the two representatives. -/
theorem edge_eq_rep (t : Bool) (s : TetEdge) :
    gluing.edge t s = gluing.edge false (rep (decide ((t, s.1) ∈ five))) := by
  have hr : ∀ x : Bool × TetEdge, walk (walk (walk (walk x))) =
      (false, rep (decide ((x.1, x.2.1) ∈ five))) := by decide +kernel
  have h := congrArg (fun y : Bool × TetEdge => gluing.edge y.1 y.2) (hr (t, s))
  simpa only [edge_walk] using h

/-- The two representative edges differ. -/
theorem edge_rep_ne : gluing.edge false (rep true) ≠ gluing.edge false (rep false) := by
  intro h
  have hc : ∀ x y : Bool × TetEdge, gluing.EdgeStep x y →
      decide ((x.1, x.2.1) ∈ five) = decide ((y.1, y.2.1) ∈ five) := by
    unfold GluedTetrahedra.EdgeStep
    decide +kernel
  have h' : decide (((false, {0, 1}) : Bool × Finset (Fin 4)) ∈ five) =
      decide (((false, {0, 2}) : Bool × Finset (Fin 4)) ∈ five) := congrArg (Quot.lift _ hc) h
  exact absurd h' (by decide)

/-- The gluing has just the two representative edges. -/
theorem edge_cases (e : gluing.Edge) :
    e = gluing.edge false (rep true) ∨ e = gluing.edge false (rep false) := by
  induction e using Quot.ind with
  | _ x =>
    rw [show Quot.mk gluing.EdgeStep x = gluing.edge x.1 x.2 from rfl, edge_eq_rep]
    cases decide ((x.1, x.2.1) ∈ five) <;> simp

end TuraevViro.GluedTetrahedra.ForcedAngle

namespace TuraevViro.GluedTetrahedra.DegreeOne

/-- The sides of the four faces. -/
def side : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p :=
    if p.2 then (![false, true, false, false] p.1, ![3, 0, 2, 1] p.1)
    else (![true, true, true, false] p.1, ![1, 3, 2, 0] p.1)
  invFun q :=
    if q.1 then ![(1, true), (0, false), (2, false), (1, false)] q.2
    else ![(3, false), (3, true), (2, true), (0, true)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps of the four faces. -/
def perm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![1, 3, 0, 2], ![2, 3, 1, 0], ![1, 0, 2, 3], ![1, 0, 3, 2]] f
  invFun := ![![2, 0, 3, 1], ![3, 2, 0, 1], ![1, 0, 2, 3], ![1, 0, 3, 2]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- A gluing with an edge of valence one, whose angle is forced to be `2`; it has an index
structure. -/
abbrev gluing : GluedTetrahedra (GluedSpace side perm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edge of valence one. -/
abbrev single (x : Bool × Finset (Fin 4)) : Bool := decide (x = (false, {2, 3}))

/-- The representatives of the two edges. -/
abbrev rep (b : Bool) : TetEdge := if b then ⟨{2, 3}, rfl⟩ else ⟨{0, 1}, rfl⟩

/-- One step towards a representative. -/
def walk (x : Bool × TetEdge) : Bool × TetEdge :=
  if x.1 then
    if x.2.1 = {1, 2} then (true, ⟨{0, 2}, rfl⟩)
    else if x.2.1 = {2, 3} then (true, ⟨{0, 1}, rfl⟩)
    else if x.2.1 = {1, 3} then (true, ⟨{1, 2}, rfl⟩)
    else if x.2.1 = {0, 3} then (false, ⟨{1, 3}, rfl⟩)
    else (false, ⟨{0, 1}, rfl⟩)
  else if x.2.1 = {0, 2} then (true, ⟨{2, 3}, rfl⟩)
    else if x.2.1 = {0, 3} then (true, ⟨{1, 3}, rfl⟩)
    else if x.2.1 = {1, 3} then (false, ⟨{0, 2}, rfl⟩)
    else if x.2.1 = {1, 2} then (false, ⟨{0, 3}, rfl⟩)
    else x

/-- A step of the walk around an edge stays on its class. -/
theorem edge_walk (x : Bool × TetEdge) :
    gluing.edge (walk x).1 (walk x).2 = gluing.edge x.1 x.2 := by
  have h : ∀ x : Bool × TetEdge, walk x = x ∨
      (∃ f : Fin 4, x.1 = (side (f, false)).1 ∧ (side (f, false)).2 ∉ x.2.1 ∧
        (walk x).1 = (side (f, true)).1 ∧ (walk x).2.1 = x.2.1.image (perm f)) ∨
      ∃ f : Fin 4, (walk x).1 = (side (f, false)).1 ∧ (side (f, false)).2 ∉ (walk x).2.1 ∧
        x.1 = (side (f, true)).1 ∧ x.2.1 = (walk x).2.1.image (perm f) := by
    decide +kernel
  rcases h x with h | h | h
  · rw [h]
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- Every side lies in the class of one of the two representatives. -/
theorem edge_eq_rep (t : Bool) (s : TetEdge) :
    gluing.edge t s = gluing.edge false (rep (single (t, s.1))) := by
  have hr : ∀ x : Bool × TetEdge, walk (walk (walk (walk (walk x)))) =
      (false, rep (single (x.1, x.2.1))) := by decide +kernel
  have h := congrArg (fun y : Bool × TetEdge => gluing.edge y.1 y.2) (hr (t, s))
  simpa only [edge_walk] using h

/-- The two representative edges differ. -/
theorem edge_rep_ne : gluing.edge false (rep true) ≠ gluing.edge false (rep false) := by
  intro h
  have hc : ∀ x y : Bool × TetEdge, gluing.EdgeStep x y →
      single (x.1, x.2.1) = single (y.1, y.2.1) := by
    unfold GluedTetrahedra.EdgeStep
    decide +kernel
  have h' : single (false, {2, 3}) = single (false, {0, 1}) := congrArg (Quot.lift _ hc) h
  exact absurd h' (by decide)

/-- The gluing has just the two representative edges. -/
theorem edge_cases (e : gluing.Edge) :
    e = gluing.edge false (rep true) ∨ e = gluing.edge false (rep false) := by
  induction e using Quot.ind with
  | _ x =>
    rw [show Quot.mk gluing.EdgeStep x = gluing.edge x.1 x.2 from rfl, edge_eq_rep]
    cases single (x.1, x.2.1) <;> simp

end TuraevViro.GluedTetrahedra.DegreeOne

namespace TuraevViro.GluedTetrahedra.SphereCusp

/-- The sides of the two faces. -/
def side : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), if p.1 = 0 then (if p.2 then 1 else 0) else (if p.2 then 3 else 2))
  invFun q := ![(0, false), (0, true), (1, false), (1, true)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps of the two faces: a transposition and a four-cycle. -/
def perm (f : Fin 2) : Equiv.Perm (Fin 4) where
  toFun := ![![1, 0, 2, 3], ![1, 2, 3, 0]] f
  invFun := ![![1, 0, 2, 3], ![3, 0, 1, 2]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- One tetrahedron glued to itself with two edges: its only cusp is a sphere. -/
abbrev gluing : GluedTetrahedra (GluedSpace side perm fun _ _ => True) where
  Tet := Unit
  Face := Fin 2
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Whether an edge of the tetrahedron is `{2, 3}`, which is glued to itself alone. -/
abbrev single (x : Unit × TetEdge) : Bool := decide (x.2.1 = {2, 3})

/-- The two edges differ. -/
theorem edge_ne :
    gluing.edge () ⟨{2, 3}, rfl⟩ ≠ gluing.edge () ⟨{0, 1}, rfl⟩ := fun h => by
  have hc : ∀ x y : Unit × TetEdge, gluing.EdgeStep x y → single x = single y := by
    unfold GluedTetrahedra.EdgeStep
    decide +kernel
  have h' : single ((), ⟨{2, 3}, rfl⟩) = single ((), ⟨{0, 1}, rfl⟩) :=
    congrArg (Quot.lift _ hc) h
  exact absurd h' (by decide)

/-- There are more edges than tetrahedra. -/
theorem card_edge_ne : Fintype.card gluing.Edge ≠ Fintype.card gluing.Tet := fun h => by
  have : Subsingleton gluing.Edge := Fintype.card_le_one_iff_subsingleton.1 (h.le.trans le_rfl)
  exact edge_ne (Subsingleton.elim _ _)

end TuraevViro.GluedTetrahedra.SphereCusp

namespace TuraevViro.GluedTetrahedra.TwoCopies

open IdealExamples

/-- The sides of two copies of the figure-eight triangulation, told apart by a Boolean. -/
@[reducible] def side : (Bool × Fin 4) × Bool ≃ (Bool × Bool) × Fin 4 where
  toFun p := ((p.1.1, (figureEightSide (p.1.2, p.2)).1), (figureEightSide (p.1.2, p.2)).2)
  invFun q := ((q.1.1, (figureEightSide.symm (q.1.2, q.2)).1),
    (figureEightSide.symm (q.1.2, q.2)).2)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Two disjoint copies of the figure-eight triangulation. -/
abbrev gluing : GluedTetrahedra (GluedSpace side (fun f => figureEightPerm f.2) fun _ _ => True) where
  Tet := Bool × Bool
  Face := Bool × Fin 4
  side := side
  perm f := figureEightPerm f.2
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Vertices of different copies are not glued. -/
theorem not_connected :
    ¬ ∃ x, ∀ y, Relation.EqvGen gluing.VertexStep x y := by
  rintro ⟨x, h⟩
  have hc : ∀ a b, Relation.EqvGen gluing.VertexStep a b → a.1.1 = b.1.1 := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨f, ha, -, rfl⟩ := hab
      exact (congrArg Prod.fst ha).trans rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := hc _ _ (h ((!x.1.1, false), 0))
  simp at this

/-- The edges are those of each copy. -/
def edgeEquiv : gluing.Edge ≃ Bool × figureEight.Edge where
  toFun := Quot.lift (fun x => (x.1.1, figureEight.edge x.1.2 x.2)) fun x y h => by
    obtain ⟨f, hx, hn, hy, hi⟩ := h
    exact Prod.ext ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
      (Quot.sound ⟨f.2, congrArg Prod.snd hx, hn, congrArg Prod.snd hy, hi⟩)
  invFun p := Quot.lift (fun x => gluing.edge (p.1, x.1) x.2) (fun x y h => by
    obtain ⟨f, hx, hn, hy, hi⟩ := h
    exact Quot.sound ⟨(p.1, f), Prod.ext rfl hx, hn, Prod.ext rfl hy, hi⟩) p.2
  left_inv e := by induction e using Quot.ind with | _ x => rfl
  right_inv := by
    rintro ⟨b, e⟩
    induction e using Quot.ind with | _ x => rfl

/-- As many edges as tetrahedra, in two copies. -/
theorem card_edge : Fintype.card gluing.Edge = Fintype.card gluing.Tet := by
  rw [Fintype.card_congr edgeEquiv, Fintype.card_prod, card_edges_figureEight]
  rfl

end TuraevViro.GluedTetrahedra.TwoCopies

namespace TuraevViro.GluedTetrahedra.EmptyGluing

/-- The gluing of no tetrahedra. -/
abbrev gluing :
    GluedTetrahedra (GluedSpace (Equiv.equivOfIsEmpty (Empty × Bool) (Empty × Fin 4))
      (fun f => Empty.elim f) fun _ _ => True) where
  Tet := Empty
  Face := Empty
  side := Equiv.equivOfIsEmpty _ _
  perm f := Empty.elim f
  perm_apex f := f.elim
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end TuraevViro.GluedTetrahedra.EmptyGluing

end
