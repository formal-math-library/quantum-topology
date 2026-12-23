/-
A state of spheres has a sheet.
-/
import Canon.Lemmas.NormalSurfaces.Haken.SummandCandidate

/-!
# The sheet of a state of spheres

A sheet gives every crossing an element, kept by the changes of end and face and moved by the
translation at a change of tetrahedron.  Spheres have no cohomology, so a state all of whose
components are spheres has one.

## Main results

* `NormalSurfaces.State.exists_sheet_of_isSpherical`: a state of spheres has a sheet.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces

/-- **A state all of whose components are spheres has a sheet.** -/
theorem State.exists_sheet_of_isSpherical {τ G : Type} [Finite τ] [Group G]
    {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G} {N : ℕ} {Q : State g N}
    (hκ : IsEdgePlaced g κ) (hs : Q.IsSpherical) :
    ∃ V : Q.Crossing → G, (∀ φ, V (Q.endPerm φ) = V φ) ∧ (∀ φ, V (Q.sidePerm φ) = V φ) ∧
      ∀ φ, V (Q.sheetPerm φ) = V φ * κ (φ.tetrahedron, φ.face) := by
  obtain ⟨U, -, hU⟩ := hκ
  have h := Q.isFlagSurface
  have hd : IsFlagSurface Q.sheetPerm Q.sidePerm Q.endPerm :=
    { invol₀ := h.invol₂
      invol₁ := h.invol₁
      invol₂ := h.invol₀
      ne₀ := h.ne₂
      ne₁ := h.ne₁
      ne₂ := h.ne₀
      comm := fun φ => (h.comm φ).symm
      ne₀₂ := fun φ e => h.ne₀₂ φ e.symm }
  have hc : ∀ φ : Q.Crossing, (φ.edgePosition U)⁻¹⁻¹ * ((Q.sheetPerm φ).edgePosition U)⁻¹ =
      κ (φ.tetrahedron, φ.face) := fun φ => by rw [inv_inv]; exact (φ.shift_eq hU).symm
  obtain ⟨P, hP₁, hP₀, hP⟩ := FlagMove.IsSpherical.isExactSurface hd
    (FlagMove.IsSpherical.dual (Q.isSpherical_iff_defect.1 hs)) G
    (fun φ => (φ.edgePosition U)⁻¹) (fun _ => rfl) fun φ => by
      rw [hc, hc]
      show κ (φ.endFlip.tetrahedron, φ.endFlip.face) = _
      rw [φ.isOtherEnd_endFlip.2.1, φ.isOtherEnd_endFlip.2.2.1]
  exact ⟨P, hP₀, hP₁, fun φ => by rw [← (hP φ).trans (hc φ), mul_inv_cancel_left]⟩

end NormalSurfaces
