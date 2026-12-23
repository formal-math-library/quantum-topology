import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Published3.Triangulation.OneAndTwoTetrahedra

/-!
# The triangulation by one rotated tetrahedron

`TuraevViro.rotatedTetrahedron` and the official `Published3.rotatedTetrahedron` are the same
triangulation of the same glued space. The first one writes the rotation of the vertices as the
addition of one.

## Main results

* `Published3.Links.RotatedTetrahedron.exists_homeomorph`
-/

open TuraevViro

namespace Published3.Links.RotatedTetrahedron

/-- The two lists of the glued sides agree. -/
private theorem rotatedTetrahedronSide_eq : rotatedTetrahedronSide = rotatedSide :=
  Equiv.ext (by decide)

/-- One tetrahedron glued by equal data. -/
private theorem exists_homeomorph_of_eq {s : Fin 2 × Bool ≃ Unit × Fin 4} (hs : s = rotatedSide)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ = finRotate 4)
    (h : ∀ f, σ (s (f, false)).2 = (s (f, true)).2) :
    ∃ e : GluedSpace s (fun _ => σ) (fun _ _ => False) ≃ₜ RotatedSpace,
      ({ Tet := Unit, Face := Fin 2, side := s, perm := fun _ => σ, perm_apex := h,
         ideal := fun _ _ => False, ideal_perm := fun _ _ _ => Iff.rfl,
         homeo := (Homeomorph.refl _).trans e } : GluedTetrahedra RotatedSpace) =
        Published3.rotatedTetrahedron := by
  subst hs hσ
  exact ⟨.refl _, rfl⟩

/-- **The triangulations agree.** The two glued spaces are the same, and with this identification
the two triangulations are equal. -/
theorem exists_homeomorph :
    ∃ e : GluedSpace rotatedTetrahedronSide (fun _ => Equiv.addRight 1) (fun _ _ => False) ≃ₜ
        RotatedSpace,
      { TuraevViro.rotatedTetrahedron with homeo := TuraevViro.rotatedTetrahedron.homeo.trans e } =
        Published3.rotatedTetrahedron :=
  exists_homeomorph_of_eq rotatedTetrahedronSide_eq (by decide) _

end Published3.Links.RotatedTetrahedron
