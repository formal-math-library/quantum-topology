/-
The affine line with the coordinate of weight one as a smooth variety.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.OpenProjective
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.LineModel
import Canon.Lemmas.StatementNotions.EquivariantSheaf.BoundedCoherent

/-!
# The affine line with the coordinate of weight one

The line, covered by itself, is a smooth variety with an action of `ℂˣ`.  Its functions and the
functions on the origin are coherent sheaves.

## Main results

* `FurtherTheory.EquivariantSheaf.isCoherent_corep_line`
* `FurtherTheory.EquivariantSheaf.isCoherent_originSheaf`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Polynomial

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- The line, covered by itself, is a smooth variety. -/
instance : IsSmoothVariety weightOneLine where
  finite := inferInstance
  nonempty := inferInstance
  exists_isLUB _ _ := ⟨PUnit.unit, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  smooth _ := show Algebra.Smooth ℂ ℂ[X] from {}
  exists_function _ := ⟨(1 : ℂ[X]), fun _ _ _ => by
    show IsLocalization.Away (1 : ℂ[X]) ℂ[X]
    exact IsLocalization.away_of_isUnit_of_bijective ℂ[X] isUnit_one Function.bijective_id⟩
  separated _ _ _ := eq_top_iff.2 fun x _ =>
    le_sup_left (α := Subalgebra ℂ ℂ[X]) (a := AlgHom.range (AlgHom.id ℂ ℂ[X])) ⟨x, rfl⟩

/-- The functions on the line, the constants having the weight `w`, are a coherent sheaf. -/
theorem isCoherent_corep_line (w : ℤ) : IsCoherent (Linear.RightModule.corep ℂ (lineAt w)) := by
  obtain ⟨C, x, hC, hx⟩ := exists_isCoherent_generator (X := weightOneLine) PUnit.unit w
  have : IsIso (corepDesc C x) := isIso_of_isIso_app _ fun A =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hx A le_rfl)
  exact hC.of_iso (asIso (corepDesc C x)).symm

/-- The functions on the origin are a coherent sheaf. -/
theorem isCoherent_originSheaf : IsCoherent originSheaf :=
  IsCoherent.cokernel shortExact_originSheaf.exact (isCoherent_corep_line 1)
    (isCoherent_corep_line 0)

end FurtherTheory.EquivariantSheaf

end
