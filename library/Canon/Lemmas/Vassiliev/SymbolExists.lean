/-
The symbol of a Vassiliev invariant of knots exists and is unique.
-/
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.SymbolUnique

/-!
# The symbol of a Vassiliev invariant is well defined

The extension of a Vassiliev invariant of order at most `d` to singular knots has the same value on
all singular knots with one chord diagram with `d` chords.

## Main results

* `Vassiliev.existsUnique_isSymbolAt_iff`
-/

open scoped Manifold

namespace Vassiliev

open Knot ChordDiagram

/-- **The symbol is well defined.**  A knot invariant has exactly one value of the symbol at a chord
diagram if it is a Vassiliev invariant of order at most the number of chords, and otherwise none. -/
theorem existsUnique_isSymbolAt_iff {A : Type*} [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A} {D : OnCircles 1} :
    (∃! r, IsSymbolAt v D r) ↔ Link.IsVassilievOfOrderLE D.order v :=
  ⟨fun ⟨_, h, _⟩ => h.1, fun hv => ⟨_, isSymbol_braidSymbol hv ⟨D, rfl⟩, fun _ hr =>
    isSymbolAt_unique hr (isSymbol_braidSymbol hv ⟨D, rfl⟩)⟩⟩

end Vassiliev
