import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PointShiftedField

/-!
# The structure sheaf of the point as the field

The value of the structure sheaf of the de Rham prestack of the point at the ground ring is the
field, as a shift by zero.

## Main results

* `DerivedGeometry.Prestack.isShiftedField_structureSheaf`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The structure sheaf of the point has value the field.** -/
theorem isShiftedField_structureSheaf :
    IsShiftedField 0
      (hoObj (structureSheaf (deRham (point k))) :
        hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})) := by
  let R := GroundModules.ground k
  let M := SemifreeModule.unit R.1.obj
  have h : (underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _
      (structureSheaf (deRham (point k))) = moduleObject R M := by
    refine Subtype.ext (Subtype.ext ?_)
    refine (evaluation_structureSheaf (deRham (point k)) (groundDeRhamPoint k)).trans ?_
    exact unitSection_algebraVertex R
  obtain ⟨a⟩ := nonempty_shift_shift_iso (R := R) M (add_zero (0 : ℤ))
  obtain ⟨b⟩ := nonempty_shift_add_iso (R := R) M 0 0
  exact ⟨eqToIso (congrArg hoObj h) ≪≫ a.symm ≪≫ b ≪≫
    eqToIso (congrArg (fun m => hoObj (moduleObject R (M.shift m))) (add_zero (0 : ℤ)))⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
