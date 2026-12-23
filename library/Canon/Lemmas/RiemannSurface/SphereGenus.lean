/-
The Riemann sphere has genus zero.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Lemmas.RiemannSurface.PolygonSphere

/-!
# The sphere has genus zero

The polygon model of the closed surface of genus zero is homeomorphic to `OnePoint ℂ`, so this
sphere has genus zero.
-/

noncomputable section

namespace Canon.Models.RiemannSphereOnePoint

/-- A space homeomorphic to the sphere has genus zero. -/
theorem hasGenus_zero_of_homeomorph {S : Type*} [TopologicalSpace S] (e : S ≃ₜ OnePoint ℂ) :
    Surface.HasGenus S 0 :=
  ⟨sphereBordered, rfl,
    ⟨e.trans (surfaceZeroHomeomorph.symm.trans sphereBorderedHomeomorph.symm)⟩⟩

/-- The genus of such a space is zero. -/
theorem genus_eq_zero_of_homeomorph {S : Type*} [TopologicalSpace S] (e : S ≃ₜ OnePoint ℂ) :
    Surface.genus S = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (hasGenus_zero_of_homeomorph e))

/-- The sphere has genus zero. -/
theorem hasGenus_sphere : Surface.HasGenus (OnePoint ℂ) 0 :=
  hasGenus_zero_of_homeomorph (Homeomorph.refl _)

end Canon.Models.RiemannSphereOnePoint

end
