/-
Homology cobordism of closed oriented manifolds.
-/
import Canon.Manifold.OrientedCobordism
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Homology cobordism

Two closed oriented manifolds are homology cobordant when an oriented cobordism joins them whose
homology is carried by either of its ends.

## Main definition

* `Manifold.AreHomologyCobordant R o₀ o₁`: the manifolds with the orientations `o₀` and `o₁` are
  homology cobordant over the ring `R`.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

namespace Manifold

/-- The oriented manifolds `(Y₀, o₀)` and `(Y₁, o₁)` of dimension `n` are **homology cobordant**
over the ring `R`: some compact oriented smooth manifold `W` of dimension `n + 1` is an oriented
cobordism from the first to the second, and the inclusion of each end induces isomorphisms of
singular homology with coefficients in `R` in every degree.  For `R = ℤ` this is homology
cobordism; `R = ℤ/2` and `R = ℚ` give its two variants.

See more: hendricks-manolescu-involutive-heegaard-floer p.5
Convention: the vanishing of the homology of `W` relative to either end is stated as bijectivity of the maps of the inclusions, equivalent by the sequence of the pair; any dimension and any coefficient ring; cobordisms in the lowest universe. -/
def AreHomologyCobordant (R : Type) [CommRing R] {n : ℕ}
    {Y₀ : Type} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
    [IsManifold (𝓡 n) ∞ Y₀]
    {Y₁ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
    [IsManifold (𝓡 n) ∞ Y₁]
    (o₀ : Orientation (𝓡 n) Y₀) (o₁ : Orientation (𝓡 n) Y₁) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W)
    (oW : Orientation (𝓡∂ (n + 1)) W) (j : C(Y₀ ⊕ Y₁, W)),
    IsOrientedCobordism o₀ o₁ oW j ∧
      ∀ k : ℕ,
        IsIso (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩))) ∧
        IsIso (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (j.comp ⟨Sum.inr, continuous_inr⟩)))

end Manifold
