/-
Weakly reducible Heegaard splittings and incompressible surfaces: statements.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.WeakReducibility

/-!
# The theorem of Casson and Gordon: statements

* `Manifold3.exists_incompressible_of_weaklyReducible`: a weakly reducible splitting which is not
  reducible gives a closed incompressible surface.
* `Manifold3.haken_of_irreducible_weaklyReducible`: the manifold is then Haken.
* `Manifold3.stronglyIrreducible_of_nonHaken`: without such a surface every irreducible
  splitting is strongly irreducible.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Casson–Gordon.**  If a closed connected orientable smooth three-manifold has a Heegaard
splitting which is weakly reducible and not reducible, then it contains a smoothly embedded
closed connected orientable incompressible surface of genus at least `1`.

Catalogue: qt-thm-w-cassongordon-theorem-weak-reducibility-of-an-irr

First proved or stated (we believe): Casson–Gordon (1987), Reducing Heegaard splittings.
See more: tsuyoshi-scharlemann-thompson-untelescoping p.6 -/
theorem exists_incompressible_of_weaklyReducible (hM : Manifold.IsOrientableB (𝓡 3) M)
    {g : ℕ} {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : IsWeaklyReducibleSplitting H₁ H₂) (hr : ¬ IsReducibleSplitting H₁ H₂) :
    ∃ S : Set M, IsClosedIncompressibleSurface S :=
  sorry

/-- **Casson–Gordon, Haken form.**  If a closed connected orientable smooth three-manifold has a
Heegaard splitting which is irreducible and weakly reducible, then it is Haken: every embedded
sphere bounds a ball, and there is a closed connected orientable incompressible surface of genus
at least `1`.

Catalogue: qt-thm-w-cassongordon-an-irreducible-weakly-reducible-hee

First proved or stated (we believe): Casson–Gordon (1987), Reducing Heegaard splittings; Haken (1968), Some results on surfaces in 3-manifolds (spheres bound balls).
See more: tsuyoshi-scharlemann-thompson-untelescoping p.6 -/
theorem haken_of_irreducible_weaklyReducible (hM : Manifold.IsOrientableB (𝓡 3) M)
    {g : ℕ} {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hr : ¬ IsReducibleSplitting H₁ H₂) (hw : IsWeaklyReducibleSplitting H₁ H₂) :
    IsClosedHaken M :=
  sorry

/-- **Irreducible splittings of non-Haken manifolds.**  If a closed connected orientable smooth
three-manifold contains no closed connected orientable incompressible surface of genus at least
`1`, then each of its irreducible Heegaard splittings, of any genus, is strongly irreducible.

Catalogue: qt-thm-w-irreducible-heegaard-splittings-of-non-haken-3-m

First proved or stated (we believe): Casson–Gordon (1987), Reducing Heegaard splittings.
See more: moriah-boundary-primitive-manifolds p.1 -/
theorem stronglyIrreducible_of_nonHaken (hM : Manifold.IsOrientableB (𝓡 3) M)
    (hS : ¬ ∃ S : Set M, IsClosedIncompressibleSurface S)
    {g : ℕ} {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hr : ¬ IsReducibleSplitting H₁ H₂) :
    ¬ IsWeaklyReducibleSplitting H₁ H₂ :=
  sorry

end Manifold3
