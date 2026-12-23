/-
Caps: parts of a complex whose boundary is that of a plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Mathlib.Data.Set.Card

/-!
# Caps

A part of a complex that meets the rest in one chain of four-sided regions may be replaced by a
plate when its boundary looks like that of one. The part is taken as a complex of its own in which
these regions are lakes, the outer chain. The boundary is cut along the marks into faces: besides
the chain there must be just the faces of the ends and of the sides of the plate that are lakes,
all discs, with as many branch points of the marks as on the plate.

## Main definitions

* `PatternedComplex.faceSetoid`, `PatternedComplex.slitEuler`: the faces and their total Euler
  characteristic, each face cut open along the marks.
* `PatternedComplex.markDegree`: the number of marks that end at a vertex.
* `PatternedComplex.IsOuterChain`, `PatternedComplex.IsCap`: the chain and the test.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- Two darts of lakes are of one face: joined along rims and across unmarked edges. -/
def faceSetoid : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e =>
    C.kind d = .lake ∧ C.kind e = .lake ∧
      (e = C.next d ∨ (C.mark d = false ∧ e = C.boundaryMate d))

/-- The flags of the lakes: a dart with one of its ends. -/
abbrev LakeFlag : Type :=
  {d : Fin C.size // C.kind d = .lake} × Bool

/-- Changing the end. -/
def lakeEndPerm : Perm C.LakeFlag :=
  (Equiv.refl _).prodCongr (Bool.involutive_not.toPerm _)

/-- Turning at a corner within a lake. -/
def lakeCornerPerm : Perm C.LakeFlag :=
  let g : C.LakeFlag → C.LakeFlag
    | (d, true) => (⟨C.next d.1, by rw [next_apply, C.kind_next, d.2]⟩, false)
    | (d, false) => (⟨C.next.symm d.1, by
        rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, d.2]⟩, true)
  have hg : Function.Involutive g := fun φ => by
    obtain ⟨d, _ | _⟩ := φ <;> simp [g, -next_apply]
  hg.toPerm g

/-- Changing the lake across an unmarked edge; the sides on marks are in the boundary. -/
noncomputable def slitMatePerm : Perm C.LakeFlag :=
  let g : C.LakeFlag → C.LakeFlag := fun φ =>
    if h : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake then
      (⟨C.boundaryMate φ.1.1, h.2⟩, !φ.2) else φ
  have hg : Function.Involutive g := fun φ => by
    by_cases h : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake
    · simp [g, h, mark_boundaryMate, boundaryMate_boundaryMate, φ.1.2]
    · simp [g, h]
  hg.toPerm g

/-- The Euler characteristic of all faces together, each cut open along the marks. -/
noncomputable def slitEuler : ℤ :=
  (numCircles C.lakeCornerPerm C.slitMatePerm : ℤ) - numCircles C.lakeEndPerm C.slitMatePerm +
    numCircles C.lakeEndPerm C.lakeCornerPerm

/-- The number of ends of marks at the vertex of the tail of a dart. -/
noncomputable def markDegree (d : Fin C.size) : ℕ :=
  {e | C.kind e = .lake ∧ C.mark e = true ∧ C.vertexSetoid d e}.ncard

variable {C} in
/-- One vertex has one degree. -/
theorem markDegree_eq_of_vertexSetoid {d e : Fin C.size} (h : C.vertexSetoid d e) :
    C.markDegree d = C.markDegree e :=
  congrArg Set.ncard (Set.ext fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩)

/-- The outer chain: four-sided lakes, each named by its edge at the near end, that follow one
another across unmarked edges and have marked edges at both ends, the chain closed when `closed`
and otherwise from one marked edge to another. -/
structure IsOuterChain (out : List (Fin C.size)) (closed : Bool) : Prop where
  /-- There is a region. -/
  ne_nil : out ≠ []
  /-- No region is listed twice. -/
  nodup : (out.flatMap fun o => [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]).Nodup
  /-- The regions are lakes. -/
  kind : ∀ o ∈ out, C.kind o = .lake
  /-- They have four sides. -/
  rim : ∀ o ∈ out, C.next (C.next (C.next (C.next o))) = o
  /-- Their edges at the ends are marked. -/
  mark_ends : ∀ o ∈ out, C.mark o = true ∧ C.mark (C.next (C.next o)) = true
  /-- Each region is followed by the next. -/
  follows : ∀ p ∈ out.zip out.tail,
    C.mark (C.next p.2) = false ∧ C.boundaryMate (C.next (C.next (C.next p.1))) = C.next p.2
  /-- The chain closes, or stops at marks. -/
  ends : ∀ a ∈ out.head?, ∀ z ∈ out.getLast?, if closed then
      C.mark (C.next a) = false ∧ C.boundaryMate (C.next (C.next (C.next z))) = C.next a
    else C.mark (C.next a) = true ∧ C.mark (C.next (C.next (C.next z))) = true

/-- The faces that a plate with the given number of sides in lakes has, named by their darts: the
chain, the two ends, and the sides. -/
noncomputable def capFaces (a z : Fin C.size) (lakes : Fin 3) : List (Fin C.size) :=
  [a, C.boundaryMate a, C.boundaryMate (C.next (C.next a))] ++
    (![[], [C.boundaryMate (C.next a)],
      [C.boundaryMate (C.next a), C.boundaryMate (C.next (C.next (C.next z)))]] :
      Fin 3 → List (Fin C.size)) lakes

/-- **A cap**: its boundary is that of a plate with the given number of sides in lakes, the outer
chain standing for the glued sides. -/
structure IsCap (out : List (Fin C.size)) (lakes : Fin 3) : Prop where
  /-- The chain is a circle exactly when no side is a lake. -/
  chain : C.IsOuterChain out (decide (lakes = 0))
  /-- Lakes meet lakes only. -/
  mate_lake : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake
  /-- All near ends are in one face, and all far ends. -/
  ends : ∀ a ∈ out.head?, ∀ o ∈ out, C.faceSetoid (C.boundaryMate a) (C.boundaryMate o) ∧
    C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate (C.next (C.next o)))
  /-- The faces are those of the plate. -/
  faces : ∀ a ∈ out.head?, ∀ z ∈ out.getLast?,
    (C.capFaces a z lakes).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
      (∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) ∧
      (lakes = 1 → C.faceSetoid (C.boundaryMate (C.next a))
        (C.boundaryMate (C.next (C.next (C.next z)))))
  /-- The two ends do not meet. -/
  apart : ∀ a ∈ out.head?, ∀ d, C.mark d = true → C.faceSetoid (C.boundaryMate a) d →
    ¬ C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate d)
  /-- All faces but a closed chain are discs. -/
  euler : C.slitEuler = (![2, 4, 5] : Fin 3 → ℤ) lakes
  /-- The marks branch at most in threes. -/
  degree : ∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ)
  /-- They branch as often as on the plate. -/
  branches : {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
    (![0, 12, 18] : Fin 3 → ℕ) lakes

/-- The regions of an outer chain are named once. -/
theorem IsOuterChain.nodup_out {C : PatternedComplex} {out : List (Fin C.size)} {closed : Bool}
    (h : C.IsOuterChain out closed) : out.Nodup :=
  (List.nodup_flatMap.1 h.nodup).2.imp fun {a b} hd e => by
    subst e
    exact hd List.mem_cons_self List.mem_cons_self

end NormalSurfaces.Knottedness.PatternedComplex
