/-
Gluings of tetrahedra and their state sums over a system of 6j-symbols.
-/
import Canon.Lemmas.RelativeModular.StateSum.SixJSystem
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# The state sum of a gluing

A gluing is given by its edges, each with two darts, by positively ordered tetrahedra with a dart
between any two of their vertices, and by faces that match two sides with opposite boundary
orientations. For a system of 6j-symbols, a set of colours and a weight at each edge give its
state sum.

## Main definitions

* `RelativeModular.Gluing`, `RelativeModular.dartRev`.
* `RelativeModular.SixJSystem.dartColour`, `tetColour`, `faceVector`.
* `RelativeModular.SixJSystem.gluingContraction`: the contraction of a state.
* `RelativeModular.SixJSystem.gluingValue`: the state sum.
* `RelativeModular.SixJSystem.parentPairing`, `gluingValueWith`: the state sum with a factor for
  each state and each choice of dual vectors, as used for parent faces.
-/

namespace RelativeModular

universe u₁ u₂ w₁ w

/-- The other dart of an edge. -/
def dartRev {E : Type*} (a : E × Bool) : E × Bool :=
  (a.1, !a.2)

theorem dartRev_dartRev {E : Type*} (a : E × Bool) : dartRev (dartRev a) = a := by
  simp [dartRev]

theorem dartRev_ne {E : Type*} (a : E × Bool) : dartRev a ≠ a := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [dartRev]

/-- Positively ordered tetrahedra glued along their faces, the boundary orientations of the two
sides of a face being opposite. -/
structure Gluing where
  /-- The edges. -/
  Edge : Type
  /-- The tetrahedra. -/
  Tet : Type
  /-- The faces. -/
  Face : Type
  /-- There are finitely many edges. -/
  [fintypeEdge : Fintype Edge]
  /-- There are finitely many tetrahedra. -/
  [fintypeTet : Fintype Tet]
  /-- There are finitely many faces. -/
  [fintypeFace : Fintype Face]
  /-- The dart from a vertex of a tetrahedron to another. -/
  dart : Tet → Fin 4 → Fin 4 → Edge × Bool
  /-- The reversed dart. -/
  dart_swap : ∀ t a b, a ≠ b → dart t b a = dartRev (dart t a b)
  /-- The two sides of the faces. -/
  side : Face × Bool ≃ Tet × Fin 4
  /-- The vertex of the standard boundary of the second side that meets the first vertex of that
  of the first side. -/
  shift : Face → Fin 3
  /-- The boundary of the second side is that of the first, read backwards. -/
  side_dart : ∀ f i, dart (side (f, true)).1 (faceFrame (side (f, true)).2 (shift f - i - 1))
      (faceFrame (side (f, true)).2 (shift f - i)) =
    dart (side (f, false)).1 (faceFrame (side (f, false)).2 (i + 1))
      (faceFrame (side (f, false)).2 i)

instance (K : Gluing) : Fintype K.Edge :=
  K.fintypeEdge

instance (K : Gluing) : Fintype K.Tet :=
  K.fintypeTet

instance (K : Gluing) : Fintype K.Face :=
  K.fintypeFace

namespace SixJSystem

variable {k : Type w} [Field k] {G : Type w₁} [AddCommGroup G] {X : Set G}
  (S : SixJSystem.{u₁, u₂, w₁, w} k G X)

/-- The colour of a dart, for a colour of each edge in its direction `true`. -/
def dartColour {E : Type*} (c : E → S.Colour) : E × Bool → S.Colour
  | (e, true) => c e
  | (e, false) => S.flip (c e)

theorem dartColour_dartRev {E : Type*} (c : E → S.Colour) (a : E × Bool) :
    S.dartColour c (dartRev a) = S.flip (S.dartColour c a) := by
  obtain ⟨e, b⟩ := a
  cases b
  · exact (S.flip_flip _).symm
  · rfl

variable (K : Gluing)

/-- The colours of a tetrahedron. -/
def tetColour (c : K.Edge → S.Colour) (t : K.Tet) (a b : Fin 4) : S.Colour :=
  S.dartColour c (K.dart t a b)

/-- The colours of the tetrahedra are odd. -/
theorem tetColour_swap (c : K.Edge → S.Colour) (t : K.Tet) {a b : Fin 4} (h : a ≠ b) :
    S.tetColour K c t b a = S.flip (S.tetColour K c t a b) := by
  simp only [tetColour, K.dart_swap t a b h, dartColour_dartRev]

/-- The colour of the standard boundary of a face, from its `i`th vertex to the next. -/
def faceColour (c : K.Edge → S.Colour) (f : K.Face) (i : Fin 3) : S.Colour :=
  S.tetColour K c (K.side (f, false)).1 (faceFrame (K.side (f, false)).2 i)
    (faceFrame (K.side (f, false)).2 (i + 1))

/-- The number of dual vectors of a face. -/
def faceRank (c : K.Edge → S.Colour) (f : K.Face) : ℕ :=
  S.rank (S.faceColour K c f 0) (S.faceColour K c f 1) (S.faceColour K c f 2)

/-- The dual vectors on the two sides of a face, each at the standard first vertex of its
side. -/
def faceVector (c : K.Edge → S.Colour) (f : K.Face) (r : Fin (S.faceRank K c f)) :
    Bool → S.Vec
  | false => S.vec _ _ _ r
  | true => S.rot^[(-K.shift f : Fin 3)] (S.covec _ _ _ r)

open Classical in
/-- The contraction of the symbols along the faces. -/
noncomputable def gluingContraction (c : K.Edge → S.Colour) : k :=
  ∑ r : ∀ f, Fin (S.faceRank K c f), ∏ t, S.symbol (S.tetColour K c t) fun a =>
    S.faceVector K c _ (r (K.side.symm (t, a)).1) (K.side.symm (t, a)).2

open Classical in
/-- The state sum: over the colours in the given set at each edge, the product of the weights
times the contraction. -/
noncomputable def gluingValue (Sys : K.Edge → Finset S.Colour) (wt : K.Edge → S.Colour → k) : k :=
  ∑ c ∈ Fintype.piFinset Sys, (∏ e, wt e (c e)) * S.gluingContraction K c

open Classical in
/-- The state sum with a factor `cond` for each state and each choice of the dual vectors. -/
noncomputable def gluingValueWith (Sys : K.Edge → Finset S.Colour) (wt : K.Edge → S.Colour → k)
    (cond : (c : K.Edge → S.Colour) → (∀ f, Fin (S.faceRank K c f)) → k) : k :=
  ∑ c ∈ Fintype.piFinset Sys, (∏ e, wt e (c e)) *
    ∑ r : ∀ f, Fin (S.faceRank K c f), cond c r * ∏ t, S.symbol (S.tetColour K c t) fun a =>
      S.faceVector K c _ (r (K.side.symm (t, a)).1) (K.side.symm (t, a)).2

/-- Without a factor the state sum is the usual one. -/
theorem gluingValueWith_one (Sys : K.Edge → Finset S.Colour) (wt : K.Edge → S.Colour → k) :
    S.gluingValueWith K Sys wt (fun _ _ => 1) = S.gluingValue K Sys wt := by
  simp only [gluingValueWith, gluingValue, gluingContraction, one_mul]

open Classical in
/-- The factor of a parent face, whose sides from the free vertex are the darts `a` and `b` and
whose third side is the dart `m` between their ends: for the colour of `m` the colours of `a` and
`b` are the chosen pair, weighted by the dimension of that of `m`, and one pair of dual vectors
stands for the contraction. The weights of the edges of `a` and `b` are then one. -/
noncomputable def parentPairing (f : K.Face) (a b m : K.Edge × Bool)
    (choice : S.Colour → S.Colour × S.Colour) (c : K.Edge → S.Colour)
    (r : ∀ f, Fin (S.faceRank K c f)) : k :=
  if (S.dartColour c a, S.dartColour c b) = choice (S.dartColour c m) ∧ (r f).1 = 0 then
    S.dim (S.dartColour c m) else 0

end SixJSystem

end RelativeModular
