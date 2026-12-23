/-
Annuli, discs and pairs of pants as morphisms in the category of chains.
-/
import Canon.Models.FurtherNotions.CircleChains
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedChains

/-!
# Annuli, discs and pairs of pants as morphisms

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.annulusHom`, `capHom`, `holesHom`: the chains of
  annuli, of a disc and of discs with round holes as morphisms.
-/

open CategoryTheory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The object of `k` circles. -/
abbrev circlesObj (k : ℕ) : OpenClosedChains K d L := ⟨circles L k⟩

/-- The annulus with the hole `E` as a morphism. -/
def annulusHom (E : RoundHoles 1) : circlesObj K d L 1 ⟶ circlesObj K d L 1 := annulus K d L E

/-- The disc with one incoming circle as a morphism. -/
def capHom : circlesObj K d L 1 ⟶ circlesObj K d L 0 := cap K d L

/-- A disc with `m` round holes as a morphism. -/
def holesHom {m : ℕ} [NeZero m] (D : RoundHoles m)
    (o : PairOrientation (outgoingEnds (D.family L 0))) :
    circlesObj K d L m ⟶ circlesObj K d L 1 := holes K d L D o

end FurtherNotions.OpenClosedModuli.OpenClosedChains

end
