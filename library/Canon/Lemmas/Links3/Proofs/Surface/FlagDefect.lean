import Canon.Lemmas.Links3.Surface.FlagSurfaceComponents
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep
import Canon.Published3.Surface.FlagSurfaceGenus

/-!
# The defect of a surface given by flags

The proofs on patterns of curves measure a surface, given by three involutions of its flags, by its
defect: twice the number of its components less its Euler characteristic. This is the official Euler
genus plus the number of boundary components, so the Euler genus itself for the closed surfaces,
which are the only ones in these proofs. A closed surface is spherical in both senses or in neither.
Every triple of involutions in the proofs is that of an official surface, by
`Published3.FlagSurface.ofBordered`.

## Main results

* `Published3.Links.FlagDefect.defect_eq`
* `Published3.Links.FlagDefect.isSpherical_iff`
-/

open FlagSurface NormalSurfaces

namespace Published3.Links.FlagDefect

variable {Φ : Type*} (S : Published3.FlagSurface Φ)

/-- Two flags are joined by the involutions exactly when they have the same component. -/
theorem flagSetoid_iff {x y : Φ} : flagSetoid (S.switch 0) (S.switch 1) (S.switch 2) x y ↔
    S.component x = S.component y :=
  FlagSurface.mem_component_iff_flagSetoid.symm.trans ⟨fun h => (S.component_eq ⟨x, rfl⟩ h).symm,
    fun h => h.ge (MulAction.mem_orbit_self y)⟩

/-- The number of components. -/
theorem card_quotient_flagSetoid :
    Nat.card (Quotient (flagSetoid (S.switch 0) (S.switch 1) (S.switch 2))) =
      (Set.range S.component).ncard := by
  have h : flagSetoid (S.switch 0) (S.switch 1) (S.switch 2) = Setoid.ker S.component :=
    Setoid.ext fun x y => flagSetoid_iff S
  rw [h]
  exact Nat.card_congr (Setoid.quotientKerEquivRange S.component)

/-- **The defect** is the Euler genus plus the number of boundary components. -/
theorem defect_eq [Finite Φ] : FlagMove.defect (S.switch 0) (S.switch 1) (S.switch 2) =
    S.eulerGenus + Nat.card S.BoundaryComponent := by
  rw [FlagMove.defect, card_quotient_flagSetoid, ← S.eulerChar_eq, FlagSurface.eulerGenus,
    sub_add_cancel]

/-- **Spherical** closed surfaces are the same in the two senses. -/
theorem isSpherical_iff [Finite Φ] (h : S.boundary = ∅) :
    FlagMove.IsSpherical (S.switch 0) (S.switch 1) (S.switch 2) ↔ S.IsSpherical := by
  rw [FlagMove.IsSpherical, defect_eq, S.card_boundaryComponent_eq_zero fun y hy =>
    Set.eq_empty_iff_forall_notMem.1 h y hy, Nat.cast_zero, add_zero]
  exact (and_iff_right h).symm

end Published3.Links.FlagDefect
