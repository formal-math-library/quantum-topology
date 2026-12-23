/-
Operators of a homotopy on one field of a function of composite fields.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.SideHomotopy

/-!
# Homotopies on one slot

On a polarised closed manifold with a homotopy on each part, the operators `h` and `π` act on
composite fields of a given word, a field with all its form degrees.  A change of one field turns a
function of several fields into another one.  The operator `h` carries the sign of moving it past
the parameter of the field.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.fieldHomotopy`: the operator `h` with its sign.
* `QuantisationTheory.BVBFV.RegularPrimitive.fieldProjection`: the operator `π`.
* `QuantisationTheory.BVBFV.RegularPrimitive.substituteSlot`: a change of one field.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (compositeDegree sideForms)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- A composite field of the word `b` in some form degree. -/
abbrev FieldValue (n : ℕ) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] (aPart : Set N)
    (b : WordKind ι) : Type :=
  Σ q : ℕ, KindForms n N aPart (b.inDegree q)

/-- The function `Φ` of fields with the map `g` applied to the field `i`. -/
def substituteSlot {k : ℕ} {c : Fin k → WordKind ι} (Φ : FieldFunction n N aPart c) (i : Fin k)
    (g : FieldValue n aPart (c i) → FieldValue n aPart (c i)) : FieldFunction n N aPart c :=
  fun q β =>
    let p := Function.update (β := fun a => FieldValue n aPart (c a)) (fun a => ⟨q a, β a⟩) i
      (g ⟨q i, β i⟩)
    Φ (fun a => (p a).1) fun a => (p a).2

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  (H : ∀ inA : Bool, SideHomotopy oN (bif inA then aPart else aPartᶜ))

/-- The operator `π` on a composite field. -/
def fieldProjection (b : WordKind ι) : FieldValue n aPart b → FieldValue n aPart b
  | ⟨q, α⟩ => ⟨q, (H b.1).projection q α⟩

/-- The operator `h` on a composite field, with the sign of the parameter; zero on functions. -/
def fieldHomotopy (b : WordKind ι) : FieldValue n aPart b → FieldValue n aPart b
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨q + 1, α⟩ =>
      ⟨q, ((((compositeDegree n b.1 b.2.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
        (H b.1).homotopy q α⟩

end QuantisationTheory.BVBFV.RegularPrimitive

end
