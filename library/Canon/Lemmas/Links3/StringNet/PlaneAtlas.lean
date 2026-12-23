/-
Oriented topological surfaces without boundary, and the plane.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Teichmuller.TwistCoordinate.Orientation

/-!
# The plane as an oriented surface

The charts that orient a surface without boundary cover all charts.  The identity chart orients the
plane, and an affine embedding of the complex plane is positive for this orientation.
-/

namespace Published3.PlaneAtlas

open Set

/-- The charts that orient a surface without boundary orient it as a surface with boundary. -/
theorem of_isOrientedAtlas {S : Type*} [TopologicalSpace S] {o : Set (OpenPartialHomeomorph S ℂ)}
    (h : FurtherTheory.IsOrientedAtlas o) :
    (∀ e : OpenPartialHomeomorph S ℂ, e.source ⊆ ⋃ e' ∈ o, e'.source) ∧
      ∀ e ∈ o, ∀ e' ∈ o, ∀ x ∈ e.source ∩ e'.source,
        IsOrientationPreservingAt (e' ∘ e.symm) (e x) :=
  ⟨fun _ x _ => let ⟨e, he, hx⟩ := h.1 x; mem_iUnion₂.2 ⟨e, he, hx⟩, h.2⟩

/-- The identity chart orients the plane. -/
theorem isOrientedAtlas : FurtherTheory.IsOrientedAtlas {OpenPartialHomeomorph.refl ℂ} := by
  refine ⟨fun x => ⟨_, rfl, mem_univ x⟩, ?_⟩
  rintro e rfl e' rfl x -
  exact isOrientationPreservingAt_id x

/-- The identity chart as an orientation of the plane. -/
theorem isOriented : (∀ e : OpenPartialHomeomorph ℂ ℂ, e.source ⊆
    ⋃ e' ∈ ({OpenPartialHomeomorph.refl ℂ} : Set (OpenPartialHomeomorph ℂ ℂ)), e'.source) ∧
      ∀ e ∈ ({OpenPartialHomeomorph.refl ℂ} : Set (OpenPartialHomeomorph ℂ ℂ)),
        ∀ e' ∈ ({OpenPartialHomeomorph.refl ℂ} : Set (OpenPartialHomeomorph ℂ ℂ)),
          ∀ x ∈ e.source ∩ e'.source, IsOrientationPreservingAt (e' ∘ e.symm) (e x) :=
  of_isOrientedAtlas isOrientedAtlas

/-- An affine map with nonzero slope is positive in the identity chart. -/
theorem isOrientationPreservingAt {c : ℂ} (hc : c ≠ 0) (d z : ℂ) :
    ∃ e ∈ ({OpenPartialHomeomorph.refl ℂ} : Set (OpenPartialHomeomorph ℂ ℂ)),
      c * z + d ∈ e.source ∧ IsOrientationPreservingAt (e ∘ fun z => c * z + d) z :=
  ⟨_, rfl, mem_univ _, BordismPresentation.GenusZero.isOrientationPreservingAt_affine hc d z⟩

end Published3.PlaneAtlas
