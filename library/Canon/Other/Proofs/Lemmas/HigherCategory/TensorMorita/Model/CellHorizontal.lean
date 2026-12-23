import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellComposite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageTriangleHom

/-!
# The collages of horizontal composites of bimodule functors

A horizontal composite of bimodule functors gives a morphism between the collages of the two
relative tensor products with the morphisms of the three functors as faces, and a horizontal
transformation an icon with the icons of the three transformations as faces.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Canon

universe w u

namespace BimoduleFunctor.HorizontalComposite

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, w, u} k}
  {M M' : FiniteBimoduleCat.{w, w, u} k C.carrier D.carrier}
  {N N' : FiniteBimoduleCat.{w, w, u} k D.carrier E.carrier}
  {R R' : FiniteBimoduleCat.{w, w, u} k C.carrier E.carrier}
  {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}
  {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
  {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
  {H H₁ : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
  (h : BimoduleFunctor.HorizontalComposite B B' F G H)

/-- The morphism of collages of a horizontal composite of bimodule functors. -/
def collageMap : CollageHom B.collage B'.collage :=
  Collage.compositeMap h.codedSquare

/-- Its first face is the morphism of the first functor. -/
theorem collageMap_first :
    HEq (h.collageMap.pullback (SimplexCategory.δ 2)) ((M.collageMap M').obj F) :=
  Collage.compositeMap_pullback_first h.codedSquare

/-- Its second face is the morphism of the second functor. -/
theorem collageMap_second :
    HEq (h.collageMap.pullback (SimplexCategory.δ 0)) ((N.collageMap N').obj G) :=
  Collage.compositeMap_pullback_second h.codedSquare

/-- Its middle face is the morphism of the composite. -/
theorem collageMap_composed :
    HEq (h.collageMap.pullback (SimplexCategory.δ 1)) ((R.collageMap R').obj H) :=
  Collage.compositeMap_pullback_composed h.codedSquare

/-- The icon of a horizontal transformation, with its three faces. -/
theorem exists_icon {h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁} {η : F ⟶ F₁}
    {θ : G ⟶ G₁} {ζ : H ⟶ H₁} (ht : h.IsHorizontalTransformation h₁ η θ ζ) :
    ∃ u : h.collageMap ⟶ h₁.collageMap,
      HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 2)).map u) ((M.collageMap M').map η) ∧
        HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 0)).map u)
          ((N.collageMap N').map θ) ∧
        HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 1)).map u)
          ((R.collageMap R').map ζ) :=
  ⟨Collage.compositeIcon ht.coded, Collage.compositeIcon_pullback_first ht.coded,
    Collage.compositeIcon_pullback_second ht.coded,
    Collage.compositeIcon_pullback_composed ht.coded⟩

end BimoduleFunctor.HorizontalComposite

end Canon

end
