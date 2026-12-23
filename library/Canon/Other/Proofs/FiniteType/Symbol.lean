import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Other.Proofs.FiniteType.ChordDiagram
import Mathlib.Data.List.OfFn

/-!
# Chord diagrams of singular knots and symbols of Vassiliev invariants
-/

noncomputable section

namespace Canon

open FiniteType

/-- `S.HasChordDiagram D` says that `D` is the chord diagram of the singular knot `S`: with the
`2n` parameters in `[0, 1)` of its double points listed in increasing order, the word that gives
two parameters the same chord exactly when they have the same image draws `D`.

-/
def SingularKnot.HasChordDiagram (S : SingularKnot) {n : ℕ}
    (D : ChordDiagram Skeleton.circle n) : Prop :=
  ∃ (t : Fin (2 * n) → ℝ) (a : Fin (2 * n) → Fin n) (w : ChordWord Skeleton.circle (Fin n)),
    StrictMono t ∧ (∀ x : ℝ, x ∈ Set.range t ↔ x ∈ Set.Ico 0 1 ∧ S.toFun x ∈ S.doublePoints) ∧
      (∀ i j, a i = a j ↔ S.toFun (t i) = S.toFun (t j)) ∧
        w.word (Sum.inl 0) = List.ofFn a ∧ ChordDiagram.mk w = D

/-- `IsSymbol n v f` says that `f` is the symbol of `v` in order `n`: on a chord diagram `D`
with `n` chords it takes the value of the extension of `v` on every singular knot with chord
diagram `D`.

-/
def IsSymbol {A : Type*} [AddCommGroup A] (n : ℕ) (v : KnotType → A)
    (f : ChordDiagram Skeleton.circle n → A) : Prop :=
  ∀ (S : SingularKnot) (D : ChordDiagram Skeleton.circle n), S.HasChordDiagram D →
    ∀ K : (S.doublePoints → ℤˣ) → KnotType, (∀ ε, S.IsResolution ε (K ε)) →
      S.resolutionSum K v = f D

end Canon
