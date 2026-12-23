import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.LinearFunctions.Coordinates

/-!
# Restriction of linear functions

A map from the inverse image of a sheaf `M` to the structure sheaf of `R` is a function on `R` that
is linear in `M`.  It restricts along maps to `R`.

## Main definition

* `MainEquivalence.restrictFunctions w α`: the restriction along a commutative square.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R' R Y T : Prestack k}

/-- **Restriction of functions** on `R`, linear in a sheaf `M` on `Y`, along a square. -/
def restrictFunctions {m : R' ⟶ R} {r : R ⟶ Y} {g : R' ⟶ T} {s : T ⟶ Y} (w : m ≫ r = g ≫ s)
    {M : sheafColours Y} (α : (colourPullback r).obj M ⟶ 𝟙_ _) :
    (colourPullback g).obj ((colourPullback s).obj M) ⟶ 𝟙_ _ :=
  eqToHom (colourPullback_obj_eq w M).symm ≫ (colourPullback m).map α ≫ η (colourPullback m)

end MainEquivalence

end
