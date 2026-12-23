/-
The Kostant slice of the special linear group of degree two.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearConnected
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.StatementNotions.RegularSlice.Kostant

/-!
# The slice of `SL₂`

The line of the forms `K(e + t f, ·)` is a slice of the regular coadjoint orbits of `SL₂`.

## Main results

* `StatementNotions.slTwoSlice`: the slice.
* `StatementNotions.isKostantSlice_slTwoSlice`: it is a Kostant slice.
* `StatementNotions.isRegularSlice_slTwoSlice`: it meets each regular orbit once and transversally.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup

namespace StatementNotions

/-- The line of the forms `K(e + t f, ·)` on the Lie algebra of `SL₂`. -/
def slTwoSlice : AffineSubspace ℂ (Module.Dual ℂ (specialLinear 2).LieAlg) :=
  (slodowySlice SlTwo.isSl2Triple).map (killingForm ℂ (specialLinear 2).LieAlg).toAffineMap

/-- The members of the slice. -/
theorem mem_slTwoSlice {ν : Module.Dual ℂ (specialLinear 2).LieAlg} :
    ν ∈ slTwoSlice ↔ ∃ t, SlTwo.sliceForm t = ν := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, slodowySlice, AffineSubspace.mem_mk', LinearMap.mem_ker,
      LieAlgebra.ad_apply, vsub_eq_sub] at hy
    exact ⟨_, congrArg (killingForm ℂ _) ((congrArg (SlTwo.tangentE + ·)
      (SlTwo.eq_smul_f_of_lie_eq_zero hy)).symm.trans (add_sub_cancel SlTwo.tangentE y))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨SlTwo.tangentE + t • SlTwo.tangentF, AffineSubspace.mem_mk'.2 (by simp), rfl⟩

/-- It is a Kostant slice. -/
theorem isKostantSlice_slTwoSlice : IsKostantSlice (G := specialLinear 2) slTwoSlice :=
  ⟨SpecialLinearLie.isSemisimple 2, _, _, _,
    ⟨SlTwo.isSl2Triple, SlTwo.finrank_centralizer_e.trans SlTwo.rank_eq_one.symm⟩,
    AffineSubspace.coe_map _ _⟩

/-- So it is a slice of the regular coadjoint orbits. -/
theorem isRegularSlice_slTwoSlice : IsRegularSlice slTwoSlice := by
  have := connectedSpace_specialLinear 1
  exact isRegularSlice_of_isKostantSlice isKostantSlice_slTwoSlice

end StatementNotions

end
