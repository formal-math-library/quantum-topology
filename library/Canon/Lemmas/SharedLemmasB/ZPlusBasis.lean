import Canon.RingTheory.ZPlusRing
import Canon.Skein.Diagram.Taut

/-!
# Positive bases

`Module.Basis.IsPositive`, the condition on the bases of skein algebras, is the condition
`IsZPlusBasis` on the bases of fusion rings.
-/

/-- A basis of a ring over `ℤ` is positive exactly when it is a `ℤ₊`-basis. -/
theorem SharedLemmasB.ZPlusBasis.isPositive_iff {ι A : Type*} [Ring A] (b : Module.Basis ι ℤ A) :
    b.IsPositive ↔ IsZPlusBasis b :=
  Iff.rfl
