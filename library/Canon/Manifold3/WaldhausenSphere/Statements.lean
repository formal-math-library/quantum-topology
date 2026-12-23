/-
Heegaard splittings of the three-sphere: statements.
-/
import Canon.Knot.Stereographic
import Canon.Manifold.CompactIsotopy
import Canon.Manifold3.WaldhausenSphere
import Canon.Skein.AmbientIsotopyB
import Canon.Surface.Basic

/-!
# Heegaard splittings of the three-sphere: statements

* `Manifold3.exists_isStandardHeegaardSplitting`: stabilising the hemispheres `g` times gives a
  Heegaard splitting of genus `g` of the three-sphere.
* `Manifold3.heegaardSplitting_sphere_isotopic_standard`: Waldhausen's theorem.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Standard Heegaard splittings of the three-sphere.**  In the unit sphere of `ℝ⁴`, the two
closed hemispheres meet in the equatorial sphere and form a Heegaard splitting of genus `0`.
Every Heegaard splitting can be stabilised, and every stabilisation of one of genus `h` is one of
genus `h + 1`.  So for each `g` the hemispheres can be stabilised `g` times in succession, and
every pair so obtained (`FurtherTheory.IsStabilisedHemispheres`) is a Heegaard splitting of genus
`g`, whose surface is a closed connected orientable surface of genus `g`, and is a standard one.  In
particular standard splittings exist in every genus, and every standard splitting, in the wider
sense of `Manifold3.IsStandardHeegaardSplitting`, is a splitting of that genus.

Catalogue: qt-thm-w-standard-genus-g-heegaard-splitting-of-the-3-sph

First proved or stated (we believe): Standard.
See more: standard textbooks -/
theorem exists_isStandardHeegaardSplitting :
    (IsSmoothHeegaardSplitting 0
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
        {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∧
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} ∩ {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} =
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}) ∧
    ((∀ (h : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsSmoothHeegaardSplitting h H₁ H₂ →
        (∃ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂) ∧
          ∀ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂ →
            IsSmoothHeegaardSplitting (h + 1) K₁ K₂ ∧
              Surface.IsOfType ↥(K₁ ∩ K₂) (h + 1) 0 0) ∧
      ∀ g : ℕ, (∃ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂) ∧
        ∀ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂ →
          IsSmoothHeegaardSplitting g H₁ H₂ ∧ Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 ∧
            IsStandardHeegaardSplitting g H₁ H₂) ∧
    ∀ g : ℕ, (∃ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂) ∧
      ∀ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂ →
        IsSmoothHeegaardSplitting g H₁ H₂ ∧ Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 :=
  sorry

/-- **Waldhausen's theorem.**  Let `Σ_g` be the image in the unit sphere of `ℝ⁴`, under inverse
stereographic projection, of the boundary of a closed smooth regular neighbourhood `N` of a
wedge of `g` round circles in a plane of `ℝ³`.  Such neighbourhoods exist, `Σ_g` is a Heegaard
surface of genus `g`, and up to ambient isotopy it does not depend on the choices.  For every
Heegaard splitting `(H₁, H₂)` of genus `g` of the sphere there is a smooth family of
diffeomorphisms from the identity to one which carries `H₁ ∩ H₂` onto `Σ_g` and the two pieces
onto the two sides of `Σ_g`.

Catalogue: qt-thm-w-waldhausen-s-theorem-heegaard-splittings-of-the

First proved or stated (we believe): Waldhausen (1968), Heegaard-Zerlegungen der 3-Sphäre.
See more: scharlemann-thin-position p.30 -/
theorem heegaardSplitting_sphere_isotopic_standard (g : ℕ) :
    (∃ Γ N, IsPlanarCircleWedge g Γ ∧ IsSmoothRegularNeighbourhood Γ N) ∧
    (∀ Γ N, IsPlanarCircleWedge g Γ → IsSmoothRegularNeighbourhood Γ N →
      IsHeegaardSurface g (Knot.stereoInv '' frontier N)) ∧
    (∀ Γ N Γ' N', IsPlanarCircleWedge g Γ → IsSmoothRegularNeighbourhood Γ N →
      IsPlanarCircleWedge g Γ' → IsSmoothRegularNeighbourhood Γ' N' →
      Skein.AmbientIsotopic (𝓡 3) (Knot.stereoInv '' frontier N)
        (Knot.stereoInv '' frontier N')) ∧
    ∀ Γ N (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsPlanarCircleWedge g Γ → IsSmoothRegularNeighbourhood Γ N →
      IsSmoothHeegaardSplitting g H₁ H₂ →
      ∃ ψ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
          ψ 1 '' (H₁ ∩ H₂) = Knot.stereoInv '' frontier N ∧
          ((ψ 1 '' H₁ = Knot.stereoInv '' N ∧ ψ 1 '' H₂ = closure (Knot.stereoInv '' N)ᶜ) ∨
            (ψ 1 '' H₁ = closure (Knot.stereoInv '' N)ᶜ ∧ ψ 1 '' H₂ = Knot.stereoInv '' N)) :=
  sorry

end Manifold3
