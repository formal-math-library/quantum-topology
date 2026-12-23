/-
The simplicial volume of a knot exterior from its JSJ pieces, proved.
-/
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.FromInputs
import Canon.Manifold3.GromovNorm.Statements
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# The simplicial volume of knot exteriors

With the hyperbolisation of Haken manifolds with boundary, the simplicial volume of a knot
exterior is the sum of the volumes of its hyperbolic pieces divided by `v₃`.

## Main results

* `Manifold3.simplicialVolume_knotExterior_eq_sum_volume_proved`: knot exteriors.
-/

open Set Metric TopManifold Hyperbolic
open scoped Manifold ContDiff

namespace Manifold3

/-- The simplicial volume of a knot exterior.

Route: the page cites the torus decomposition of Jaco, Shalen and Johannson and Gromov's norm.  The
tori: `Manifold3.GromovThurston.jsjFamilies_of_boundary_nonempty`, without geometrisation, as the
boundary is not empty.  An atoroidal piece is hyperbolic, after Thurston:
`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`.  The norm
adds over the tori, after Gromov and Soma:
`Manifold3.Additivity.smallBoundaryVolume_eq_tsum_of_isTorusDecomposition`, for the
norm with small boundary, which agrees with the other one (`Manifold3.GromovThurston.normsAgree`).
Gromov and Thurston's proportionality on the hyperbolic pieces:
`Manifold3.volume_eq_v3_mul_simplicialVolume_proved`.  Seifert pieces contribute nothing:
`Manifold3.simplicialVolume_eq_zero_of_seifertFibration_proved`.  The assembly:
`Manifold3.GromovThurston.knotExterior_of_inputs`. -/
theorem simplicialVolume_knotExterior_eq_sum_volume_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hE : K.IsCompactComplement E) :
    CompactSpace ↥E ∧ Nonempty (↥(TopManifold.boundary 3 ↥E) ≃ₜ Circle × Circle) ∧
    IsIrreducible ↥E ∧ Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) ∧
    (∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥E) (_ : IsManifold (𝓡∂ 3) ∞ ↥E),
      Manifold.IsOrientableB (𝓡∂ 3) ↥E) ∧
    (∀ (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ)
      (ν : ROrientation ℤ (2 + 1) ↥K.complement),
      ENNReal.ofReal (simplicialVolume μ) = openSimplicialVolume ν) ∧
    ∀ [ChartedSpace (EuclideanHalfSpace 3) ↥E] [IsManifold (𝓡∂ 3) ∞ ↥E],
      (∃ 𝒯 : Set (Set ↥E), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
      (∀ 𝒯 𝒯' : Set (Set ↥E), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
          ∃ g : ↥(⋃₀ 𝒯) → ↥E, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
            Set.range g = ⋃₀ 𝒯') ∧
      ∀ (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) (𝒯 : Set (Set ↥E)) (N : Set ↥E),
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 → IsCutAlong (⋃₀ 𝒯) N →
        (∀ x ∈ N, ∀ S S' : Hyperbolic.CompleteStructure
            ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ,
          S.volume ≠ ⊤ → S'.volume ≠ ⊤ → S.volume = S'.volume) ∧
        {P : Set ↥E | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
        simplicialVolume μ = 1 / Hyperbolic.v3 *
          ∑ᶠ P ∈ {P : Set ↥E | (∃ x ∈ N, P = connectedComponentIn N x) ∧
              ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, S.volume ≠ ⊤},
            (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ).toReal :=
  GromovThurston.knotExterior_of_hyperbolisation
    (fun P _ _ _ _ _ _ _ =>
      homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved P)
    E hE

end Manifold3
