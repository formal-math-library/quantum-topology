/-
Open discs of lakes in a sheet beside a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refine
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetedEnds

/-!
# Sheet discs

A sheet disc is an open disc of whole lakes of one sheet outside a product part, bounded by rims
of the frontier of the part and by seams of the sheet, that has some rim in its frontier.  Its
frontier changes between rims and seams at most three times and has marks leaving it at one vertex
at most.

## Main definitions

* `PatternedComplex.IsExitOf`: the darts on the frontier of a set of lakes.
* `PatternedComplex.IsSeamBranch`: the vertices at which marks leave its seams.
* `PatternedComplex.IsSheetDisc`: the sheet discs.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex) (V W T A : Finset (Fin C.size))

/-- A dart of the set whose boundary mate is outside it. -/
def IsExitOf (d : Fin C.size) : Prop :=
  d ∈ A ∧ C.boundaryMate d ∉ A

/-- A seam dart of the frontier whose tail is away from the product part and has three marks. -/
def IsSeamBranch (d : Fin C.size) : Prop :=
  C.IsExitOf A d ∧ C.flip d ∉ W ∧ (∀ x, C.vertexSetoid d x → x ∉ C.productDarts V) ∧
    3 ≤ Nat.card {x // C.kind x = .lake ∧ C.mark x = true ∧ C.vertexSetoid d x}

/-- An open disc of lakes of the sheet `T` outside the product part, with rims in its frontier:
`V` are the verticals of the part and `W` its frontier regions. -/
structure IsSheetDisc : Prop where
  /-- The lakes are in the sheet. -/
  subset : A ⊆ T
  /-- The lakes are whole. -/
  next_mem : ∀ d ∈ A, C.next d ∈ A
  /-- The lakes are outside the product part. -/
  not_mem_product : ∀ d ∈ A, d ∉ C.productDarts V
  /-- The frontier runs along rims and seams. -/
  exit : ∀ d, C.IsExitOf A d → C.flip d ∈ W ∨ C.boundaryMate d ∉ T
  /-- There is a rim. -/
  exists_rim : ∃ d ∈ A, C.flip d ∈ W
  /-- The lakes are connected inside. -/
  connected : ∀ d ∈ A, ∀ e ∈ A, Relation.EqvGen
    (fun x y => x ∈ A ∧ y ∈ A ∧ (y = C.next x ∨ y = C.boundaryMate x)) d e
  /-- The open disc: twice the lakes and the inner vertices are two more than the inner darts. -/
  euler : 2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {d // d ∈ A} → Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // ∀ n, (⇑C.turn)^[n] d ∈ A ∧ C.boundaryMate ((⇑C.turn)^[n] d) ∈ A} → Fin C.size))) =
    Nat.card {d // d ∈ A ∧ C.boundaryMate d ∈ A} + 2
  /-- The frontier changes between rims and seams at most three times. -/
  changes_le : Nat.card {d // C.IsExitOf A d ∧ ∃ e, C.IsRimStep (C.IsExitOf A) d e ∧
    ¬ (C.flip d ∈ W ↔ C.flip e ∈ W)} ≤ 3
  /-- Marks leave the seams at one vertex at most. -/
  branch_unique : ∀ d e, C.IsSeamBranch V W A d → C.IsSeamBranch V W A e → C.vertexSetoid d e

end NormalSurfaces.Knottedness.PatternedComplex
