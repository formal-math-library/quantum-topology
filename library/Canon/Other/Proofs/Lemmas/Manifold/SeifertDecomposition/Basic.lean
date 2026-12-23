import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Seifert decompositions with an oriented base and Euler number zero

A closed oriented three-manifold is cut into the product of the circle with a standard surface
less finitely many points and the cores of finitely many tubes. In the tube about the `i`-th core
the meridian runs `p i` times round the point and `q i` times along the circle, and the numbers
`q i / p i` have sum zero. Mapping tori of periodic maps are of this kind.

## Main definitions

* `Canon.IsPositiveDiscChart`: a positive smooth open embedding of the plane in a surface;
* `Canon.SeifertDecomposition`: the decomposition.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth open embedding of the plane in an oriented surface which preserves orientations. -/
structure IsPositiveDiscChart (S : ClosedOrientedManifold 2) (c : ℂ → S.carrier) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding c
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ c
  /-- The map preserves orientations. -/
  isOrientationPreserving : IsOrientationPreserving (standardOrientation 2) S.orientation
    (c ∘ Complex.orthonormalBasisOneI.repr.symm)

/-- A decomposition of an oriented three-manifold into the product of a punctured surface with
the circle and the cores of tubes, of Euler number zero. The value of `trivialisation` over the
centres of the charts is not used. -/
structure SeifertDecomposition (M : ClosedOrientedManifold 3) where
  /-- The genus of the base. -/
  genus : ℕ
  /-- The number of cores. -/
  count : ℕ
  /-- The turns of a meridian round the centre of its chart. -/
  p : Fin count → ℕ
  /-- The turns of a meridian along the circle. -/
  q : Fin count → ℤ
  /-- The turns of a longitude along the circle. -/
  a : Fin count → ℤ
  /-- The turns of a longitude round the centre of its chart. -/
  b : Fin count → ℤ
  /-- The charts of the base about the removed points. -/
  chart : Fin count → ℂ → (StandardCollar.surface genus).carrier
  /-- The product of the punctured base with the circle. -/
  trivialisation : (StandardCollar.surface genus).carrier × Circle → M.carrier
  /-- The tubes about the cores. -/
  tube : Fin count → Circle × ℂ → M.carrier
  p_pos : ∀ i, 0 < p i
  det_eq_one : ∀ i, (p i : ℤ) * a i - q i * b i = 1
  eulerNumber_eq_zero : ∑ i, (q i : ℚ) / p i = 0
  isPositiveDiscChart : ∀ i, IsPositiveDiscChart (StandardCollar.surface genus) (chart i)
  disjoint_chart : Pairwise fun i j => Disjoint (range (chart i)) (range (chart j))
  injOn : InjOn trivialisation ((range fun i => chart i 0)ᶜ ×ˢ univ)
  /-- Over a positive chart of the punctured base the product is an oriented tube, the circle
  coming first. -/
  isOrientedTube_trivialisation : ∀ c, IsPositiveDiscChart (StandardCollar.surface genus) c →
    (∀ i, chart i 0 ∉ range c) →
      IsOrientedTube M.orientation (range fun z => trivialisation (c 0, z))
        (fun x => trivialisation (c x.2, x.1))
  isOrientedTube : ∀ i, IsOrientedTube M.orientation (range fun z => tube i (z, 0)) (tube i)
  /-- The tube in the coordinates of the product, off the core. -/
  tube_eq : ∀ (i : Fin count) (z w : Circle) (r : ℝ), 0 < r →
    tube i (z, r * w) = trivialisation
      (chart i (r * ((w ^ p i * z ^ b i : Circle) : ℂ)), w ^ q i * z ^ a i)
  core_notMem : ∀ i z, tube i (z, 0) ∉ trivialisation '' ((range fun j => chart j 0)ᶜ ×ˢ univ)
  disjoint_core : Pairwise fun i j =>
    Disjoint (range fun z => tube i (z, 0)) (range fun z => tube j (z, 0))
  cover : trivialisation '' ((range fun j => chart j 0)ᶜ ×ˢ univ) ∪
    ⋃ i, range (fun z => tube i (z, 0)) = univ

end Canon

end
