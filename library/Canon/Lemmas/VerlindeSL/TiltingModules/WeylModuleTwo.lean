/-
A Weyl module of quantum `SL_2` that is not a tilting module.
-/
import Canon.Lemmas.VerlindeSL.DiagonalMatrix
import Canon.Lemmas.VerlindeSL.TiltingModules.TiltingComodule

/-!
# The Weyl module of `SL_2` of highest weight two

* `VerlindeSL.hasWeylFiltration_of_isWeylComodule`: a Weyl module has a Weyl filtration.
* `VerlindeSL.exists_hasWeylFiltration_not_isTiltingComodule`: when `q ^ 2 = -1`, the Weyl module of
  `SL_2` of highest weight `2` is not a tilting module.
-/

open CategoryTheory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- A Weyl module has a Weyl filtration, with one step. -/
theorem hasWeylFiltration_of_isWeylComodule {W : FDComod ℂ (OqSL ℂ q n).1}
    (hW : IsWeylComodule W) : HasWeylFiltration W := by
  refine ⟨1, ![DiagonalMatrix.trivial q n PUnit, W], inferInstanceAs (Subsingleton PUnit),
    ⟨Iso.refl W⟩, fun k => ?_⟩
  rw [Subsingleton.elim k 0]
  exact ⟨W, (0 : DiagonalMatrix.trivial q n PUnit ⟶ W), 𝟙 W, hW, fun _ _ _ => rfl,
    fun v => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩, Function.surjective_id⟩

/-- When `q ^ 2 = -1`, there is a comodule of `O_q(SL_2)` with a Weyl filtration that is not a
tilting module: the Weyl module of highest weight `2`. -/
theorem exists_hasWeylFiltration_not_isTiltingComodule (hq : (q : ℂ) ^ 2 = -1) :
    ∃ X : FDComod ℂ (OqSL ℂ q 2).1, HasWeylFiltration X ∧ ¬ IsTiltingComodule X := by
  have hx : (CartanDatum.typeA 1).IsDominant fun _ => ((2 : ℕ) : ℤ) := fun _ => by simp
  obtain ⟨W, e, he⟩ := exists_toRep_weylModule (q := q) hx
  refine ⟨W, hasWeylFiltration_of_isWeylComodule ((isWeylComodule_iff W).2 ⟨_, hx, e, he⟩),
    fun h => ?_⟩
  have h1 := Tilting.isTilting_of_iso (CartanDatum.typeA 1) q
    (N := Tilting.rankOneWeyl (CartanDatum.typeA 1) q 2)
    (Hopf.FDRep.isoOfLinearEquiv e.symm he.symm) ((isTiltingComodule_iff W).1 h)
  refine Tilting.not_isTilting_weylModule_two (CartanDatum.typeA 1) ℂ q _ Nat.cast_ofNat ?_ h1.2
  change ((q ^ 1 : ℂˣ) : ℂ) ^ 2 = -1
  rwa [pow_one]

end VerlindeSL
