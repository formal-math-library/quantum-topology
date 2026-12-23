/-
The Thurston norm of a second homology class.
-/
import Canon.AlgebraicTopology.SurfaceClass
import Canon.Surface.ChiMinus
import Canon.TopManifold.Submanifold

/-!
# The Thurston norm on the second homology of a 3-manifold

A class `α` in `H₂(W; ℤ)` of a closed oriented 3-manifold `W` is the class of some closed
oriented surface embedded in `W`, and the Thurston norm of `α` is the least complexity of such a
surface.  The complexity `χ₋` of a surface is the sum, over its components of positive genus
`g`, of `2 g - 2`; spheres and tori count for nothing.

Here a surface is a subset `S` of `W`; that it is embedded is said with charts of `W` that
flatten it (`TopManifold.IsProperSubmanifold`), that it represents `α` with a triangulation of
`S` (`AlgebraicTopology.IsSurfaceClass`), and its complexity is `Surface.HasChiMinus`.

## Main definition

* `Manifold3.thurstonNorm α`: the Thurston norm of `α`, with values in `ℕ∞`.

The norm of a class in `H¹(N; ℤ) = Hom(π₁(N), ℤ)`, which minimises over the surfaces dual to the
class and allows boundary, is `Manifold3.thurstonNormOfHom`.
-/

universe u

open CategoryTheory

namespace Manifold3

variable {W : Type u} [TopologicalSpace W]

/-- The **Thurston norm** of a class `α` in the second singular homology group `H₂(W; ℤ)` of a
space `W`, in the sources a closed oriented 3-manifold: the least complexity `χ₋(S)` of a closed
surface `S` embedded in `W` that represents `α`.  The infimum runs over all subsets `S` of `W`
that are locally flat surfaces in a 3-manifold, closed as subsets
(`TopManifold.IsProperSubmanifold 3 2 S`), that carry the class `α`
(`AlgebraicTopology.IsSurfaceClass S α`), and over all numbers `c` that are the complexity of
`S` (`Surface.HasChiMinus S c`, which makes `S` a finite union of compact orientable surfaces).
The class `0` is represented by the empty surface and has norm `0`.

See more: ozsvath-szabo-genus-bounds p.2
Convention: the norm is `⊤` when no embedded surface carries `α` (in a closed orientable 3-manifold every class is carried by one); embedded means locally flat; no orientation is fixed, since a surface carries `α` exactly when it carries `-α`. -/
noncomputable def thurstonNorm
    (α : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) : ℕ∞ :=
  ⨅ (S : Set W) (c : ℕ) (_ : TopManifold.IsProperSubmanifold 3 2 S)
    (_ : AlgebraicTopology.IsSurfaceClass S α) (_ : Surface.HasChiMinus S c), (c : ℕ∞)

end Manifold3
