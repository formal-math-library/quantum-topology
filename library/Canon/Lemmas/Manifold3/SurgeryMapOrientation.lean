/-
A surgery map determines the orientation of the result of the surgery.
-/
import Canon.Manifold3.SurgeryMap

/-!
# A surgery map determines the orientation of the result

The relation `Manifold3.IsSurgeryMap oY T p q oM g` asks the restriction of `g` to the complement
of the link to preserve orientation.  So the same map is not a surgery map for the reversed
orientation of the result, as soon as the complement of the link has a point.

## Main results

* `Manifold3.IsSurgeryMap.not_neg`: a surgery map for the orientation `oM` is not one for `-oM`.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- A surgery map for an orientation of the result of the surgery is not a surgery map for the
reversed orientation, if the complement of the link has a point: at that point the map preserves
orientation for only one of the two. -/
theorem IsSurgeryMap.not_neg {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {p q : Fin n → ℤ} {oM : Manifold.Orientation I' M} {g : Y → M}
    (h : IsSurgeryMap oY T p q oM g) (hne : Nonempty L.complement) :
    ¬ IsSurgeryMap oY T p q (-oM) g := by
  intro h'
  obtain ⟨x⟩ := hne
  obtain ⟨-, -, -, -, -, -, -, ⟨oU, hU1, hU2⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, ⟨oU', hU1', hU2'⟩, -⟩ := h'
  obtain ⟨A, hA, hA'⟩ := hU1 x
  obtain ⟨A₁, hA₁, hA₁'⟩ := hU1' x
  have hAA : A = A₁ := LinearEquiv.ext fun v => (hA v).trans (hA₁ v).symm
  subst hAA
  have hx : oU.toFun x = oU'.toFun x :=
    (Orientation.map _ A).injective ((Orientation.reindex _ _ _).injective (hA'.trans hA₁'.symm))
  obtain ⟨B, hB, hB'⟩ := hU2 x
  obtain ⟨B₁, hB₁, hB₁'⟩ := hU2' x
  have hBB : B = B₁ := LinearEquiv.ext fun v => (hB v).trans (hB₁ v).symm
  subst hBB
  rw [hx] at hB'
  exact Module.Ray.ne_neg_self _ (hB'.symm.trans hB₁')

end Manifold3
