import Canon.Lemmas.RootSystem.SlTwoDatum
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation

noncomputable section

namespace RootDatumSl2

open RootPairing

/-- The integers `d_α` of `SL₂`: `d_{±α} = 1`. -/
def sl2Symmetriser : sl2.RootSymmetriser :=
  { d := fun _ ↦ 1
    symm := fun u v ↦ by simp only [sl2_pairing, Nat.cast_one, one_mul]; ring
    exists_one := fun u ↦ ⟨u, by rw [pairing_same]; norm_num, rfl⟩ }

/-- The simple root `α` as an element of the base. -/
def simpleRoot : sl2Base.support := ⟨1, Finset.mem_singleton_self 1⟩

/-- Every element of the base is `α`. -/
theorem eq_simpleRoot (x : sl2Base.support) : x = simpleRoot :=
  Subtype.ext (Finset.mem_singleton.1 x.2)

/-- The simple roots of `sl2` against the one-point index set. -/
def simpleRootEquiv : sl2Base.support ≃ Unit where
  toFun _ := ()
  invFun _ := simpleRoot
  left_inv x := (eq_simpleRoot x).symm
  right_inv _ := rfl

/-- The torus data of `SL₂` for the Drinfeld–Jimbo algebra: `A = P = (2)` (and `C = 1`). -/
abbrev gramSl2 : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

/-- The unit `2` of `ℚ`. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

end RootDatumSl2
