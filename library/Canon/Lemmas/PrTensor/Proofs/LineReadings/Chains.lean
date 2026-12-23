/-
The points of a collage of presentable categories over the chains of its indices.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Chains
import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPoint

/-!
# Points of a collage over chains

The points of a collage on `[N]` over a chain of elements of `[N]` are restricted along the maps of
chains, which gives a diagram of categories on the nerve of the opposite of the category of chains.

## Main definitions

* `PrTensor.restrictTo`: the restriction of points from a family of indices to another one.
* `PrTensor.pointDiagram B`: the diagram of the categories of points.
-/

universe u w

open CategoryTheory Simplicial SSet
open BraidedDualizability.TensModel (Collage CollagePoint)
open ComparisonTheorems.TCPresentation (CatDiagram chain chainMap chain_comp chainMap_comp chainShape)

namespace PrTensor

section

variable {k : Type w} [Field k] {P Q R S : Type} [Preorder P] [Preorder Q] [Preorder R]
  [Preorder S] (B : Collage k P)

/-- The restriction of the points of a collage over a family `x` of indices along a monotone map
`t`, to the points over the family `x ∘ t`. -/
def restrictTo {x : Q →o P} {y : R →o P} (t : R →o Q) (h : x.comp t = y) :
    CollagePoint (B.restrict x) ⥤ CollagePoint (B.restrict y) :=
  h ▸ CollagePoint.restrictFunctor (B.restrict x) t

/-- The restriction along a composite is the composite of the restrictions. -/
theorem restrictTo_comp {x : Q →o P} {y : R →o P} {z : S →o P} {t : R →o Q} (h : x.comp t = y)
    {v : S →o R} (h' : y.comp v = z) {u : S →o Q} (e : t.comp v = u) (h'' : x.comp u = z) :
    restrictTo B t h ⋙ restrictTo B v h' = restrictTo B u h'' := by
  subst h h' e
  rfl

end

/-- The diagram of the categories of points of a collage on `[N]` over the chains of elements of
`[N]`, with the restrictions along maps of chains. -/
def pointDiagram {k : Type w} [Field k] {N : ℕ} (B : Collage k (Fin (N + 1))) :
    CatDiagram.{u, w, w + 1} (chainShape N) where
  obj s := CollagePoint (B.restrict (chain s))
  map e := restrictTo B (chainMap e) (chain_comp e)
  comp {_ _ _ e f g} t :=
    eqToIso (restrictTo_comp B (chain_comp e) (chain_comp f) (chainMap_comp t) (chain_comp g))

end PrTensor
