/-
Existence and stable uniqueness of Heegaard splittings: statements.
-/
import Canon.Manifold3.Heegaard
import Canon.Manifold3.HeegaardSplitting
import Canon.Manifold3.Stabilisation
import Canon.Manifold.Orientation
import Canon.Skein.AmbientIsotopyB
import Canon.Surface.Basic
import Canon.TopManifold.BoundaryClass
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Canon.TopManifold.Submanifold

/-!
# Existence and stable uniqueness of Heegaard splittings: statements

* `Manifold3.exists_isHeegaardSplitting`: every closed connected orientable topological
  three-manifold has a Heegaard splitting.
* `Manifold3.exists_stabilisations_ambientIsotopic`: the Reidemeister–Singer theorem.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Existence of Heegaard splittings.**  A closed, connected, orientable topological
three-manifold `Y` is the union of two compact three-dimensional submanifolds, handlebodies of one
genus `g`, each with boundary equal to their intersection, which is a closed connected orientable
surface of genus `g`.  The boundary of each piece is both its boundary as a manifold and its
frontier in `Y`.  For every orientation of `Y` the surface has a fundamental class `s` which is
the boundary class of the first piece, while `-s` is that of the second: the two induced
orientations are opposite.  That `Y` lies in `Type` loses nothing: a compact manifold has at most
the cardinality of the continuum, so is homeomorphic to a space there.

Catalogue: qt-thm-w-existence-of-heegaard-splittings

First proved or stated (we believe): Heegaard (1898); Moise (1952), Affine structures in 3-manifolds V (triangulability).
See more: ozsvath-szabo-holomorphic-disks p.5 -/
theorem exists_isHeegaardSplitting (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hY : TopManifold.IsClosedManifold 3 Y) (hor : Nonempty (TopManifold.Orientation 3 Y)) :
    ∃ (g : ℕ) (U₀ U₁ : Set Y), IsHeegaardSplitting g U₀ U₁ ∧
      IsCompact U₀ ∧ IsCompact U₁ ∧
      TopManifold.IsSubmanifold 3 3 U₀ ∧ TopManifold.IsSubmanifold 3 3 U₁ ∧
      U₀ ∩ U₁ = frontier U₀ ∧ U₀ ∩ U₁ = frontier U₁ ∧
      TopManifold.boundary 3 U₀ = Subtype.val ⁻¹' (U₀ ∩ U₁) ∧
      TopManifold.boundary 3 U₁ = Subtype.val ⁻¹' (U₀ ∩ U₁) ∧
      Surface.IsOfType ↥(U₀ ∩ U₁) g 0 0 ∧
      ∀ o : TopManifold.Orientation 3 Y,
        ∃ s : AlgebraicTopology.relativeHomology ℤ (U₀ ∩ U₁) ∅ (Set.empty_subset _) 2,
          Submodule.span ℤ {s} = ⊤ ∧ TopManifold.IsBoundaryClass o U₀ (U₀ ∩ U₁) s ∧
            TopManifold.IsBoundaryClass o U₁ (U₀ ∩ U₁) (-s) :=
  sorry

/-- **The Reidemeister–Singer theorem.**  In a closed, connected, orientable smooth three-manifold
`M` every stabilisation of a Heegaard splitting is again a Heegaard splitting, of genus one more.
If `S` and `T` are Heegaard surfaces of genera `g` and `h`, then some `m`-fold stabilisation of
`S` and some `n`-fold stabilisation of `T` are ambient isotopic; along both sequences every
surface is again a Heegaard surface, its genus one more than that before.

Catalogue: qt-thm-w-reidemeistersinger-theorem-stable-equivalence-of

First proved or stated (we believe): Reidemeister (1933), Zur dreidimensionalen Topologie [statement]; Singer (1933), Three-dimensional manifolds and their Heegaard diagrams [statement]; Craggs (1976), A new proof of the Reidemeister–Singer theorem on stable equivalence of Heegaard splittings [complete proof].
See more: ozsvath-szabo-holomorphic-disks p.51 -/
theorem exists_stabilisations_ambientIsotopic
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) :
    (∀ (k : ℕ) (H₁ H₂ K₁ K₂ : Set M), IsSmoothHeegaardSplitting k H₁ H₂ →
      IsStabilisation H₁ H₂ K₁ K₂ → IsSmoothHeegaardSplitting (k + 1) K₁ K₂) ∧
    ∀ (g h : ℕ) (S T : Set M), IsHeegaardSurface g S → IsHeegaardSurface h T →
      ∃ (m n : ℕ) (a : Fin (m + 1) → Set M) (b : Fin (n + 1) → Set M),
        a 0 = S ∧ b 0 = T ∧
        (∀ i : Fin m, IsSurfaceStabilisation (a i.castSucc) (a i.succ)) ∧
        (∀ j : Fin n, IsSurfaceStabilisation (b j.castSucc) (b j.succ)) ∧
        (∀ i : Fin (m + 1), IsHeegaardSurface (g + (i : ℕ)) (a i)) ∧
        (∀ j : Fin (n + 1), IsHeegaardSurface (h + (j : ℕ)) (b j)) ∧
        Skein.AmbientIsotopic (𝓡 3) (a (Fin.last m)) (b (Fin.last n)) :=
  sorry

end Manifold3
