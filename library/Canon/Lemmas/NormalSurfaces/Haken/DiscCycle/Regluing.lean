/-
The data of a regluing of named coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LiftNaming
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TracePotential
import Canon.Lemmas.NormalSurfaces.Haken.ExactSurface

/-!
# Regluings

A regluing consists of two layers of regions of a naming, the kept sheets and copies of sheets,
each unchanged along patches, and is glued at crossing curves where a layer ends: there it goes
over to the sheet of the twin, in the layer that ends at the twin.  The copies lie beside their
sheets on the side of the middles of these curves.  In a face the intervals of the two layers
between arcs and points, continued in this way, form chords between the points of the layers, and
these chords, with the changes of the face and of the tetrahedron, are the new surface.

## Main definitions

* `NormalSurfaces.Haken.jumpsIn`, `presentSide`: a layer ends at a trace; the side it is on.
* `NormalSurfaces.Haken.IsVertexColour`, `upColour`, `middleColour`: colours of vertices, beyond
  a sheet and of the middle of a trace.
* `NormalSurfaces.Haken.Naming.Regluing`: the two layers.
* `NormalSurfaces.Haken.Naming.Regluing.Node`, `sidePerm`, `sheetPerm`: the points of the layers.
* `NormalSurfaces.Haken.Naming.Regluing.Link`, `IsPairing`: the chords.
* `NormalSurfaces.Haken.Naming.Regluing.slot`, `endsBelow`: the order of the points on an edge.
* `NormalSurfaces.Haken.Naming.Regluing.IsTight`: what exactness of the new surface needs.
* `NormalSurfaces.Haken.Naming.Regluing.lift`: the regluing of the lifted naming.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- A layer ends at a trace. -/
def jumpsIn (m : CellFlag x × ℕ → Bool) (p : CellFlag x × ℕ) : Prop :=
  m p ≠ m (p.1, p.2 + 1)

/-- The summand on whose side of a trace a layer that ends there is. -/
def presentSide (m : CellFlag x × ℕ → Bool) (p : CellFlag x × ℕ) : Bool :=
  m (traceSide p true)

/-- A layer ends at a trace exactly when it differs on the two sides. -/
theorem jumpsIn_iff (m : CellFlag x × ℕ → Bool) (p : CellFlag x × ℕ) (j : Bool) :
    jumpsIn m p ↔ m (traceSide p j) ≠ m (traceSide p (!j)) := by
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> cases j <;>
    simp [jumpsIn, traceSide, h, eq_comm]

/-- A value kept along patches changes along a trace curve everywhere or nowhere. -/
theorem Naming.jumpsIn_congr {g : TetrahedralGluing τ}
    {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
    {m : CellFlag x × ℕ → Bool} (hpatch : ∀ a b, N.patchSetoid a b → m a = m b)
    {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) : jumpsIn m p ↔ jumpsIn m q := by
  rw [jumpsIn_iff m p true, jumpsIn_iff m q true, hpatch _ _ (N.patchSetoid_traceSide h true),
    hpatch _ _ (N.patchSetoid_traceSide h (!true))]

/-- A layer that ends at a trace is on its present side. -/
theorem jumpsIn.mem_presentSide {m : CellFlag x × ℕ → Bool} {p : CellFlag x × ℕ}
    (h : jumpsIn m p) :
    m (traceSide p (presentSide m p)) = true ∧ m (traceSide p (!presentSide m p)) = false := by
  have h' := (jumpsIn_iff m p true).1 h
  unfold presentSide
  cases e : m (traceSide p true) <;> simp [e] at h' ⊢ <;> simp [h']

/-- The colour of the middle of a trace, from colours of the vertices that differ along an edge by
the number of its points. -/
def middleColour (u : τ → Fin 4 → ZMod 2) (p : CellFlag x × ℕ) : ZMod 2 :=
  u p.1.tetrahedron p.1.corner + (middleNumber p.1.index p.2 false).1

/-- Colours of the vertices that differ along an edge by the number of its points, modulo two. -/
structure IsVertexColour (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (u : τ → Fin 4 → ZMod 2) :
    Prop where
  /-- Glued vertices have one colour. -/
  glue : ∀ f i, i ≠ f.2 → u (g.partner f).1 (g.vertexMap f i) = u f.1 i
  /-- Along an edge the colour changes at every point. -/
  edge : ∀ o : OrientedEdge τ, u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 = edgeCount x o

/-- The colour beyond the sheet of a flag, away from its corner. -/
def upColour (u : τ → Fin 4 → ZMod 2) (φ : CellFlag x) : ZMod 2 :=
  u φ.tetrahedron φ.corner + (φ.index + 1 : ℕ)

/-- The middle of a trace is beyond its sheet when the trace is even, else before it. -/
theorem middleColour_eq (u : τ → Fin 4 → ZMod 2) (p : CellFlag x × ℕ) :
    middleColour u p = upColour u p.1 + (p.2 : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h
  · have h2 : (p.2 : ZMod 2) = 0 := by rw [← ZMod.natCast_mod, h, Nat.cast_zero]
    simp [middleColour, middleNumber, upColour, h, h2]
  · have h2 : (p.2 : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, h, Nat.cast_one]
    simp [middleColour, middleNumber, upColour, h, h2, add_assoc, CharTwo.add_self_eq_zero]

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- Kept sheets and copies of sheets, glued over at the curves where they end. -/
structure Regluing (N : Naming g hx) (u : τ → Fin 4 → ZMod 2) where
  /-- The regions of the kept layer, for `false`, and of the copies, for `true`. -/
  mem : Bool → CellFlag x × ℕ → Bool
  /-- A layer is a union of patches. -/
  patch : ∀ ℓ p q, N.patchSetoid p q → mem ℓ p = mem ℓ q
  /-- Where a layer ends, a layer ends at the twin. -/
  twin : ∀ ℓ p, N.IsTrace p.1 p.2 → jumpsIn (mem ℓ) p → ∃ ℓ', jumpsIn (mem ℓ') (N.twin p)
  /-- No copy lies beside a trace where the kept layer ends. -/
  absent : ∀ p, N.IsTrace p.1 p.2 → jumpsIn (mem false) p → ∀ j, mem true (traceSide p j) = false
  /-- The colour of the middles. -/
  side₀ : ZMod 2
  /-- The middles of all ends have one colour: the copies lie to that side. -/
  middle : ∀ ℓ p, N.IsTrace p.1 p.2 → jumpsIn (mem ℓ) p → middleColour u p = side₀
  /-- The copies turn their colours round. -/
  flip : Bool
  /-- At twins the layers are on one geometric side unless one of them turns the colours round. -/
  junction : ∀ ℓ ℓ' p, N.IsTrace p.1 p.2 → jumpsIn (mem ℓ) p → jumpsIn (mem ℓ') (N.twin p) →
    presentSide (mem ℓ') (N.twin p) =
      ((!presentSide (mem ℓ) p) ^^ ((ℓ && flip) ^^ (ℓ' && flip)))

namespace Regluing

variable {N : Naming g hx} {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- At a trace one layer ends at most. -/
theorem layer_unique {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) {ℓ ℓ' : Bool}
    (h : jumpsIn (R.mem ℓ) p) (h' : jumpsIn (R.mem ℓ') p) : ℓ = ℓ' := by
  have key : ¬ (jumpsIn (R.mem false) p ∧ jumpsIn (R.mem true) p) := fun ⟨hf, ht⟩ =>
    (jumpsIn_iff _ p true).1 ht (by rw [R.absent p hp hf, R.absent p hp hf])
  cases ℓ <;> cases ℓ'
  exacts [rfl, absurd ⟨h, h'⟩ key, absurd ⟨h', h⟩ key, rfl]

/-- A point of a layer, at a flag. -/
abbrev Node : Type :=
  {n : Bool × CellFlag x // R.mem n.1 (n.2, flagHeight N.point n.2) = true}

/-- The segment of a layer at its point. -/
def nodeSeg (n : R.Node) : Bool × CellFlag x × ℕ := (n.1.1, n.1.2, flagHeight N.point n.1.2)

/-- A layer at the point in the other face. -/
theorem mem_sideFlip {n : Bool × CellFlag x}
    (h : R.mem n.1 (n.2, flagHeight N.point n.2) = true) :
    R.mem n.1 (n.2.sideFlip, flagHeight N.point n.2.sideFlip) = true := by
  rw [(N.flagHeight_piece_sideFlip n.2).2, ← R.patch n.1 _ _ (Relation.EqvGen.rel
    (n.2, flagHeight N.point n.2) _ (Or.inr (Or.inl
      ⟨⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩)))]
  exact h

/-- A layer at the point in the other tetrahedron. -/
theorem mem_sheetFlip {n : Bool × CellFlag x}
    (h : R.mem n.1 (n.2, flagHeight N.point n.2) = true) :
    R.mem n.1 (g.sheetFlip hx n.2, flagHeight N.point (g.sheetFlip hx n.2)) = true := by
  rw [(N.flagHeight_arc_sheetFlip n.2).2, ← R.patch n.1 _ _ (Relation.EqvGen.rel
    (n.2, flagHeight N.point n.2) _ (Or.inr (Or.inr
      ⟨⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩)))]
  exact h

/-- The change of the face at the points. -/
def sidePerm : Perm R.Node :=
  Function.Involutive.toPerm
    (fun n => ⟨(n.1.1, n.1.2.sideFlip), R.mem_sideFlip (n := n.1) n.2⟩)
    fun n => Subtype.ext (Prod.ext rfl n.1.2.sideFlip_sideFlip)

/-- The change of the tetrahedron at the points. -/
def sheetPerm : Perm R.Node :=
  Function.Involutive.toPerm
    (fun n => ⟨(n.1.1, g.sheetFlip hx n.1.2), R.mem_sheetFlip (n := n.1) n.2⟩)
    fun n => Subtype.ext (Prod.ext rfl (g.sheetFlip_sheetFlip hx n.1.2))

/-- One interval between an arc and a point is continued by the next: on its sheet where the
layer does not end, through the middle of the arc, or over to the twin where the layer ends. -/
def Link (a b : Bool × CellFlag x × ℕ) : Prop :=
  (b = (a.1, a.2.1, a.2.2 + 1) ∧ CrossesSide a.2.1 N.arc N.point a.2.2 ∧
      R.mem a.1 a.2 = true ∧ R.mem b.1 b.2 = true) ∨
    (a.2.2 = flagHeight N.arc a.2.1 ∧ b = (a.1, a.2.1.endFlip, a.2.2) ∧
      R.mem a.1 a.2 = true) ∨
    ∃ p : CellFlag x × ℕ, CrossesSide p.1 N.arc N.point p.2 ∧
      jumpsIn (R.mem a.1) p ∧ jumpsIn (R.mem b.1) (N.twin p) ∧
      a.2 = traceSide p (presentSide (R.mem a.1) p) ∧
      b.2 = traceSide (N.twin p) (presentSide (R.mem b.1) (N.twin p))

/-- The intervals of one chord. -/
def chordSetoid : Setoid (Bool × CellFlag x × ℕ) := Relation.EqvGen.setoid R.Link

/-- A link stays in one face. -/
theorem Link.face_eq {a b : Bool × CellFlag x × ℕ} (h : R.Link a b) :
    b.2.1.tetrahedron = a.2.1.tetrahedron ∧ b.2.1.face = a.2.1.face := by
  rcases h with ⟨rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨p, -, -, -, ha, hb⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [ha, hb]
    show (N.twin p).1.tetrahedron = p.1.tetrahedron ∧ (N.twin p).1.face = p.1.face
    unfold Naming.twin
    split_ifs with h₀ h₁
    · rcases upperFlag_cases p.1 h₁ with ⟨_, e, -⟩ | ⟨-, _, e⟩
      all_goals
        show (upperFlag p.1 h₁).tetrahedron = _ ∧ (upperFlag p.1 h₁).face = _
        rw [e]
        exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- The pairing of the points of the layers by the chords. -/
structure IsPairing (e : Perm R.Node) : Prop where
  /-- It is an involution. -/
  invol : ∀ n, e (e n) = n
  /-- No point is paired with itself. -/
  ne : ∀ n, e n ≠ n
  /-- Paired points are the ends of one chord. -/
  chord : ∀ n, R.chordSetoid (R.nodeSeg n) (R.nodeSeg (e n))
  /-- A chord has no other end. -/
  eq_or_eq : ∀ n m, R.chordSetoid (R.nodeSeg n) (R.nodeSeg m) → m = n ∨ m = e n
  /-- Both sides of a face have one pairing. -/
  sheet : ∀ n, e (R.sheetPerm n) = R.sheetPerm (e n)

/-- Two paired points lie in one face. -/
theorem IsPairing.face_eq {e : Perm R.Node} (he : R.IsPairing e) (n : R.Node) :
    (e n).1.2.tetrahedron = n.1.2.tetrahedron ∧ (e n).1.2.face = n.1.2.face := by
  have key : ∀ a b, R.chordSetoid a b →
      b.2.1.tetrahedron = a.2.1.tetrahedron ∧ b.2.1.face = a.2.1.face := by
    intro a b h
    induction h with
    | rel a b h => exact h.face_eq R
    | refl a => exact ⟨rfl, rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans a b c _ _ ih ih' => exact ⟨ih'.1.trans ih.1, ih'.2.trans ih.2⟩
  exact key _ _ (he.chord n)

/-- The place of a point of a layer on its edge, from the corner of its flag: a kept sheet in
the middle of three, a copy beside it on the side of the middles. -/
def slot (n : R.Node) : ℕ :=
  if n.1.1 then
    if upColour u n.1.2 = R.side₀ then 3 * n.1.2.index + 2
    else 3 * n.1.2.index
  else 3 * n.1.2.index + 1

/-- The place of a point read in a column at its edge. -/
noncomputable def slotIn (C : Column τ) (n : R.Node) : ℕ :=
  open scoped Classical in
  if flagColumn n.1.2 = C then R.slot n else 3 * edgeCount x C.edge - 1 - R.slot n

/-- A point of a layer is on the edge of a column, in its face. -/
def InColumn (C : Column τ) (n : R.Node) : Prop :=
  flagColumn n.1.2 = C ∨ flagColumn n.1.2 = C.reverse

/-- The number modulo two of the ends of the chord at `n` in a column below a place. -/
noncomputable def endsBelow (e : Perm R.Node) (n : R.Node) (C : Column τ) (v : ℕ) : ZMod 2 :=
  open scoped Classical in
  (if R.InColumn C n ∧ R.slotIn C n < v then 1 else 0) +
    if R.InColumn C (e n) ∧ R.slotIn C (e n) < v then 1 else 0

/-- Regions of a wall joined without crossing an end of the layer `ℓ`. -/
def componentSetoid (ℓ : Bool) : Setoid (CellFlag x × ℕ) :=
  Relation.EqvGen.setoid fun a b => N.patchSetoid a b ∨
    ∃ p j, N.IsTrace p.1 p.2 ∧ ¬ jumpsIn (R.mem ℓ) p ∧ a = traceSide p j ∧
      b = traceSide p (!j)

/-- A component is in the layer or outside it. -/
theorem mem_eq_of_component {ℓ : Bool} {a b : CellFlag x × ℕ} (h : R.componentSetoid ℓ a b) :
    R.mem ℓ a = R.mem ℓ b := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨p, j, -, hn, rfl, rfl⟩
    · exact R.patch ℓ a b h
    · exact not_not.1 fun e => hn ((jumpsIn_iff _ p j).2 e)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- What keeps the new surface simply connected. -/
structure IsTight : Prop where
  /-- The absent sides at two ends of the kept layer that are twins are one component. -/
  kept_twins : ∀ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem false) p →
    jumpsIn (R.mem false) (N.twin p) →
    R.componentSetoid false (traceSide p (!presentSide (R.mem false) p))
      (traceSide (N.twin p) (!presentSide (R.mem false) (N.twin p)))
  /-- An absent component of the kept layer ends at one curve and its twin at most. -/
  kept_boundary : ∀ p q, N.IsTrace p.1 p.2 → N.IsTrace q.1 q.2 →
    jumpsIn (R.mem false) p → jumpsIn (R.mem false) q →
    R.componentSetoid false (traceSide p (!presentSide (R.mem false) p))
      (traceSide q (!presentSide (R.mem false) q)) →
    N.traceSetoid p q ∨ N.traceSetoid (N.twin p) q
  /-- A component of the copies ends at one trace curve. -/
  copy_boundary : ∀ p q, N.IsTrace p.1 p.2 → N.IsTrace q.1 q.2 →
    jumpsIn (R.mem true) p → jumpsIn (R.mem true) q →
    R.componentSetoid true (traceSide p (presentSide (R.mem true) p))
      (traceSide q (presentSide (R.mem true) q)) → N.traceSetoid p q
  /-- A component of the copies is finite. -/
  copy_finite : ∀ r, N.IsRegion r.1 r.2 → R.mem true r = true →
    {s | R.componentSetoid true r s}.Finite
  /-- The twin of an end of a copy is an end of the kept layer. -/
  copy_twin : ∀ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem true) p →
    jumpsIn (R.mem false) (N.twin p)
  /-- A finite curve where a layer ends bounds a copy, or its twin does. -/
  finite_class : ∀ ℓ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem ℓ) p →
    {q | N.traceSetoid p q}.Finite →
    jumpsIn (R.mem true) p ∨ jumpsIn (R.mem true) (N.twin p)

section Lift

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

omit [Group G] in
/-- The side of a trace, below. -/
theorem flagBelow_traceSide (p : CellFlag (liftCoordinates G x) × ℕ) (j : Bool) :
    (flagBelow (traceSide p j).1, (traceSide p j).2) = traceSide (flagBelow p.1, p.2) j :=
  rfl

/-- The regluing of the lifted naming. -/
def lift : (N.lift hκ).Regluing fun t => u t.1 where
  mem ℓ p := R.mem ℓ (flagBelow p.1, p.2)
  patch ℓ _ _ h := R.patch ℓ _ _ (N.patchSetoid_below hκ h)
  twin ℓ p hp hj := by
    obtain ⟨ℓ', h⟩ := R.twin ℓ (flagBelow p.1, p.2) ((N.isTrace_lift hκ p.1 p.2).1 hp) hj
    rw [← N.twin_below hκ] at h
    exact ⟨ℓ', h⟩
  absent p hp hj j := R.absent (flagBelow p.1, p.2) ((N.isTrace_lift hκ p.1 p.2).1 hp) hj j
  side₀ := R.side₀
  middle ℓ p hp hj := R.middle ℓ (flagBelow p.1, p.2) ((N.isTrace_lift hκ p.1 p.2).1 hp) hj
  flip := R.flip
  junction ℓ ℓ' p hp hj hj' := by
    have h := R.junction ℓ ℓ' (flagBelow p.1, p.2) ((N.isTrace_lift hκ p.1 p.2).1 hp) hj
      (by rw [← N.twin_below hκ]; exact hj')
    rw [← N.twin_below hκ] at h
    exact h

end Lift

end Regluing

end Naming

end NormalSurfaces.Haken
