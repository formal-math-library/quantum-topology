import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClassifyingMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ImageSum

/-!
# Classes of paths of pairs

A class of paths at `⟨2⟩` between the image of a pair and a pair gives morphisms between their
parts, and these respect the comparisons of pairs with their folds.

## Main definitions

* `Canon.GammaSpace.pairPathPart`: the morphism of a part given by a class of paths of pairs.

## Main results

* `Canon.SimplicialSpace.HomotopyCategory.map_ofPaths`
* `Canon.GammaSpace.μ_map_imageSumIso_pairPathPart`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

namespace SimplicialSpace.HomotopyCategory

variable {X Y : SimplicialSpace} {hX : X.IsSegalSpace} {hY : Y.IsSegalSpace}
  [∀ a, SSet.KanComplex (X.obj a)] [∀ a, SSet.KanComplex (Y.obj a)]

/-- A map carries the morphism of a class of paths to that of its image. -/
theorem map_ofPaths (G : X ⟶ Y) {x y : PathGroupoid (X _⦋0⦌)} (c : x ⟶ y) :
    (map (hX := hX) (hY := hY) G).map ((ofPaths hX).map c) =
      (ofPaths hY).map ((PathGroupoid.map (G.app (op ⦋0⦌))).map c) := by
  obtain ⟨e, rfl⟩ := PathGroupoid.cls_surjective (x := x.pt) (y := y.pt) c
  exact map_pathHom hX hY G e

end SimplicialSpace.HomotopyCategory

namespace GammaSpace

open SimplicialSpace.HomotopyCategory

variable {A B C : GammaSpace.{0} 1} {hB : B.IsSymmetricMonoidalNFoldSegalSpace}
  {hC : C.IsSymmetricMonoidalNFoldSegalSpace}
  [∀ m a, SSet.KanComplex ((C.segalSpaces.obj m).obj a)]
  (f : A ⟶ C) (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
  {σ : ((C.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌}

/-- The morphism of a part given by a class of paths from the image of a pair to a pair. -/
noncomputable def pairPathPart
    (c : PathGroupoid.vertex ((((segalSpacesMap f).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app
      (op ⦋0⦌) v) ⟶ PathGroupoid.vertex σ) (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) :
    imagePart (hB := hC) f a v ⟶ imagePart (𝟙 C) a σ :=
  eqToHom (imagePart_eq f a v) ≫ (ofPaths (hC.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map
    ((PathGroupoid.map ((C.segalSpaces.map a).app (op ⦋0⦌))).map c)

/-- The morphisms of the parts respect the comparisons with the folds. -/
theorem imageSumIso_pairPathPart
    (c : PathGroupoid.vertex ((((segalSpacesMap f).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app
      (op ⦋0⦌) v) ⟶ PathGroupoid.vertex σ) :
    (pairPathPart (hC := hC) f v c (SegalGamma.proj 2 0) ⊗ₘ
        pairPathPart f v c (SegalGamma.proj 2 1)) ≫ (imageSumIso (𝟙 C) σ).hom =
      (imageSumIso f v).hom ≫ pairPathPart f v c (SegalGamma.sumMap 2) := by
  let g : imageLevel (hB := hC) f v ⟶ imageLevel (𝟙 C) σ :=
    (ofPaths (hC.isSegalSpace_segalSpaces (SegalGamma.mk 2))).map c
  have hg : ∀ a, pairPathPart (hC := hC) f v c a =
      eqToHom (imagePart_eq f a v) ≫ ((C.homotopyGammaCategory hC).pr a).map g ≫
        eqToHom (imagePart_eq (𝟙 C) a σ).symm := fun a ↦
    (congrArg (eqToHom (imagePart_eq f a v) ≫ ·) ((Category.comp_id _).trans
      (map_ofPaths (C.segalSpaces.map a) c))).symm
  have h := GammaCategory.sumIso_naturality (P := C.homotopyGammaCategory hC)
    SegalGamma.isSum_two g
  simp only [hg]
  exact tensorHom_eqToHom_naturality (imagePart_eq f _ v) (imagePart_eq f _ v) (imagePart_eq f _ v)
    (imagePart_eq (𝟙 C) _ σ) (imagePart_eq (𝟙 C) _ σ) (imagePart_eq (𝟙 C) _ σ) _ _ _ _ _ h

/-- The image of the comparison of a pair with its fold, followed by the morphism of a class of
paths, is the comparison of the target pair after the morphisms of the parts. -/
theorem μ_map_imageSumIso_pairPathPart (f : A ⟶ B) (g : B ⟶ C)
    (c : PathGroupoid.vertex ((((segalSpacesMap (f ≫ g)).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app
      (op ⦋0⦌) v) ⟶ PathGroupoid.vertex σ) :
    Functor.LaxMonoidal.μ (homotopyMap (hA := hB) (hB := hC) g) _ _ ≫
        (homotopyMap (hA := hB) (hB := hC) g).map (imageSumIso f v).hom ≫
          pairPathPart (f ≫ g) v c (SegalGamma.sumMap 2) =
      (pairPathPart (hC := hC) (f ≫ g) v c (SegalGamma.proj 2 0) ⊗ₘ
        pairPathPart (f ≫ g) v c (SegalGamma.proj 2 1)) ≫ (imageSumIso (𝟙 C) σ).hom :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (μ_map_imageSumIso f g v))).trans
    (imageSumIso_pairPathPart (f ≫ g) v c).symm

end GammaSpace

end Canon
