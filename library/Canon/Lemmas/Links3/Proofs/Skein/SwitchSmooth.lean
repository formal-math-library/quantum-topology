/-
The bracket of the lattice vectors and the relators of the skein algebra of the torus.
-/
import Canon.Lemmas.EllipticHall.BracketBases
import Canon.Published3.Skein.SwitchSmooth

/-!
# The bracket of two lattice vectors

The proofs about the skein algebra of the torus call the global switch and smooth relation for the
vectors `x` and `y` the bracket of the pair.

## Main results

* `Published3.Links.SwitchSmooth.satisfiesBracket_iff`
-/

namespace Published3.Links.SwitchSmooth

/-- **A family satisfies the bracket of a pair of vectors if and only if the relator of the pair
vanishes on it.** -/
theorem satisfiesBracket_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] (s : Kˣ)
    (w : ℤ × ℤ → A) (x y : ℤ × ℤ) :
    EllipticHall.SatisfiesBracket s w x y ↔
      FreeAlgebra.lift K w (switchSmoothRelator s x y) = 0 := by
  simp only [switchSmoothRelator, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, sub_eq_zero]
  rfl

end Published3.Links.SwitchSmooth
