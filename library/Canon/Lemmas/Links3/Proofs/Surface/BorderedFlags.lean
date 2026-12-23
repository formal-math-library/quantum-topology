import Canon.Lemmas.Links3.Surface.FlagSurfaceBoundary

/-!
# Surfaces with boundary given by flags

A surface with boundary that is glued from polygons is officially a `Published3.FlagSurface`, with
three switches of its flags.  Some proofs speak of three involutions of the flags with the
properties `NormalSurfaces.Knottedness.IsBorderedSurface`.  These are the switches of the official
surfaces. The double and the boundary circles are the same as well.

## Main results

* `Published3.Links.BorderedFlags.isBorderedSurface_iff`
* `Published3.Links.BorderedFlags.doubleSwap_eq`
* `Published3.Links.BorderedFlags.boundarySetoid_iff`, `exists_equiv_boundaryComponent`
-/

open NormalSurfaces.Knottedness

namespace Published3.Links.BorderedFlags

variable {Φ : Type*}

/-- **Surfaces given by flags**: the three involutions of the proofs are the switches of an official
surface. -/
theorem isBorderedSurface_iff (r₀ r₁ r₂ : Equiv.Perm Φ) :
    IsBorderedSurface r₀ r₁ r₂ ↔ ∃ S : FlagSurface Φ, S.switch = ![r₀, r₁, r₂] := by
  refine ⟨fun h => ⟨FlagSurface.ofBordered h, rfl⟩, ?_⟩
  rintro ⟨S, hS⟩
  have h := S.isBorderedSurface
  rwa [hS] at h

/-- **The double**: changing the polygon in the double of the proofs is the switch of the faces in
the official double. -/
theorem doubleSwap_eq [DecidableEq Φ] (S : FlagSurface Φ) :
    doubleSwap (S.switch 2) (S.switch_switch 2) = S.double.switch 2 :=
  S.double_switch.2.2.symm

/-- **Boundary circles**: two flags on the boundary are related by `boundarySetoid` exactly when
they lie on one official boundary component. -/
theorem boundarySetoid_iff {S : FlagSurface Φ} (x y : S.boundary) :
    boundarySetoid (S.switch 0) (S.switch 1) (S.switch 2) x y ↔
      (Quot.mk _ x : S.BoundaryComponent) = Quot.mk _ y :=
  FlagSurface.boundaryComponent_mk_eq_iff.symm

/-- **Boundary circles**: the classes of the flags on the boundary under `boundarySetoid` are the
official boundary components. -/
theorem exists_equiv_boundaryComponent (S : FlagSurface Φ) :
    ∃ e : Quotient ((boundarySetoid (S.switch 0) (S.switch 1) (S.switch 2)).comap
      ((↑) : S.boundary → Φ)) ≃ S.BoundaryComponent, ∀ x, e (Quotient.mk _ x) = Quot.mk _ x := by
  refine ⟨.ofBijective (Quotient.lift (fun x : S.boundary => (Quot.mk _ x : S.BoundaryComponent))
    fun x y h => (boundarySetoid_iff x y).1 h) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((boundarySetoid_iff x y).2 h)
  · rintro ⟨x⟩
    exact ⟨Quotient.mk _ x, rfl⟩

end Published3.Links.BorderedFlags
