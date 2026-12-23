import Canon.Lemmas.StandardForms.AnySize.RightAdjointsSmall
import Canon.StandardForms.AnySize.HalfDualizable

/-!
# Half dualizable objects of small targets

For small targets the half dualizable objects and the space of them are those of
`CobordismProgram.IsHalfDualizable` and `CobordismProgram.halfDualizableCore`.
-/

open CategoryTheory HigherCat

namespace StandardForms.AnySize

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

/-- For small targets the half dualizable objects are the small ones. -/
theorem isHalfDualizable_iff_small (x : (C.obj (1 : ℕ)).Obj) :
    IsHalfDualizable hC x ↔ CobordismProgram.IsHalfDualizable hC x :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    isRightAdjointHom_iff_small (C.obj (1 : ℕ)) _ _

/-- For small targets the space of half dualizable objects is the small one. -/
theorem halfDualizableCore_eq_small :
    halfDualizableCore hC = CobordismProgram.halfDualizableCore hC := by
  ext Δ s
  exact forall_congr' fun v => isHalfDualizable_iff_small hC _

end StandardForms.AnySize
