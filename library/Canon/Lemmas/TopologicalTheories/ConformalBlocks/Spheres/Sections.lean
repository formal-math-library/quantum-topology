/-
The dimensions of the covariantly constant sections on spheres.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Spheres.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Equiv

/-!
# The sections of spheres with one or two marked points

Where evaluation at a curve is bijective the sections have the dimension of its vacua: it is
finite, and on spheres with one or two marked points it is the one the modular functor asks for.

## Main results

* `FarTopology.ConformalBlocks.finiteDimensional_sectionSpace`: the sections are finite
  dimensional.
* `FarTopology.ConformalBlocks.finrank_sectionSpace_sphere_one`: MF4 for the sections.
* `FarTopology.ConformalBlocks.finrank_sectionSpace_sphere_two`: MF5 for the sections.
-/

noncomputable section

open BordismB CFT Function Module
open ModularFunctor (LabelSet)
open scoped Manifold

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- Sections are finite dimensional where evaluation at a curve is bijective. -/
theorem finiteDimensional_sectionSpace {X : MarkedSurface.Labeled (LevelLabel hN K)} {m : ℕ}
    (c : PointedCurve X.toMarkedSurface m) (hev : Bijective (vacuumValue hN (labelWeight X) c)) :
    FiniteDimensional ℂ (sectionSpace X) := by
  have := finiteDimensional_vacua (hN := hN) c (labelWeight X)
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ hev).symm

variable {P : Finset (ClosedOrientedManifold.sphere 2).carrier}
  {r : ∀ x : P, Module.RaySpace
    (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier))}
  (l : P → LevelLabel hN K) {m : ℕ} (c : PointedCurve (MarkedSurface.markedSphere P r) m)
  (hev : Bijective (vacuumValue hN
    (labelWeight (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) c))

include hev

/-- **MF4 for the sections**: on the sphere with one marked point they form a line when its
label is `0` and vanish otherwise. -/
theorem finrank_sectionSpace_sphere_one (x : P) (hx : ∀ z : P, z = x) :
    (l x = LabelSet.one → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 1) ∧
      (l x ≠ LabelSet.one → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 0) := by
  rw [(LinearEquiv.ofBijective _ hev).finrank_eq]
  exact finrank_vacua_markedSphere_one hN l x hx c

/-- **MF5 for the sections**: on the sphere with two marked points they form a line when the
labels are dual and vanish otherwise. -/
theorem finrank_sectionSpace_sphere_two (x y : P) (hxy : x ≠ y) (h : ∀ z : P, z = x ∨ z = y) :
    (l x = LabelSet.dual (l y) → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 1) ∧
      (l x ≠ LabelSet.dual (l y) → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 0) := by
  rw [(LinearEquiv.ofBijective _ hev).finrank_eq]
  exact finrank_vacua_markedSphere_two hN l x y hxy h c

end FarTopology.ConformalBlocks

end
