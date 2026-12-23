import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Lemmas.Links3.Proofs.TensorMorita.CollageBicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellCollage
import Canon.Published3.TensorCat.BimoduleCollage

/-!
# The collage of a finite bimodule category

The proof that the Morita 3-category of tensor categories exists gives each finite bimodule category
`M` over two finite tensor categories `S` and `T` a collage `M.collage` on two points. It is built
from small categories, the codes of `S`, `M` and `T`, which are equivalent to them. As a bicategory
it is equivalent to the official collage of `M`: decoding is a pseudofunctor that is bijective on
objects and an equivalence on every category of 1-morphisms.

## Main definitions

* `Published3.Links.CollageDecode.decode M`: the pseudofunctor.

## Main results

* `Published3.Links.CollageDecode.exists_biequivalence`: it is a biequivalence.
-/

universe w v u

noncomputable section

namespace Published3.Links.CollageDecode

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {S T : Canon.FiniteTensorCat.{w, v, u} k}
  (M : Canon.FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- A bimodule category of the proofs as an official one. -/
@[implicit_reducible]
def bimodule : TensorCat.BimoduleCategory S.carrier T.carrier M.carrier :=
  (bimoduleCategoryEquiv (k := k) M.bimodule).1

attribute [local instance] bimodule

/-- The two points as the objects of the official collage. -/
def obj : Fin 2 → Bool
  | 0 => false
  | 1 => true

/-- Decoding of the cells over two points. -/
def functor : ∀ (i j : Fin 2) (h : i ≤ j), M.collage.Cell i j h ⥤
    BimoduleCollage.Hom S.carrier T.carrier M.carrier (obj i) (obj j)
  | 0, 0, _ => S.decode
  | 0, 1, _ => M.decode.toFunctor
  | 1, 1, _ => T.decode
  | 1, 0, h => absurd h (by decide)

/-- Decoding takes the units to the units. -/
def mapId : ∀ i : Fin 2, (functor M i i le_rfl).obj (M.collage.unit i) ≅
      BimoduleCollage.id (obj i)
  | 0 => (Functor.Monoidal.εIso S.decode).symm
  | 1 => (Functor.Monoidal.εIso T.decode).symm

/-- Decoding takes composites to composites. -/
def mapComp : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) (X : M.collage.Cell i j h)
    (Y : M.collage.Cell j l h'),
    (functor M i l (h.trans h')).obj (M.collage.mul h h' X Y) ≅
      BimoduleCollage.comp ((functor M i j h).obj X) ((functor M j l h').obj Y)
  | 0, 0, 0, _, _ => fun (X Y : S.code.Obj) => (Functor.Monoidal.μIso S.decode X Y).symm
  | 0, 0, 1, _, _ => fun (X : S.code.Obj) (Y : M.code.Obj) =>
    (Functor.LeftLinear.μₗIso M.decode.toFunctor X Y).symm
  | 0, 1, 1, _, _ => fun (X : M.code.Obj) (Y : T.code.Obj) =>
    (Functor.RightLinear.μᵣIso M.decode.toFunctor X Y).symm
  | 1, 1, 1, _, _ => fun (X Y : T.code.Obj) => (Functor.Monoidal.μIso T.decode X Y).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The comparison of composites is natural in the first cell. -/
theorem mapComp_naturality_left : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X X' : M.collage.Cell i j h) (f : X ⟶ X') (Y : M.collage.Cell j l h'),
    (functor M i l (h.trans h')).map (M.collage.mulRight h h' f Y) ≫ (mapComp M h h' X' Y).hom =
      (mapComp M h h' X Y).hom ≫
        BimoduleCollage.whiskerRight _ _ ((functor M i j h).map f) ((functor M j l h').obj Y)
  | 0, 0, 0, _, _ => fun (X X' : S.code.Obj) (f : X ⟶ X') (Y : S.code.Obj) =>
    (δ_natural_left S.decode f Y).symm
  | 0, 0, 1, _, _ => fun (X X' : S.code.Obj) (f : X ⟶ X') (Y : M.code.Obj) =>
    δₗ_naturality_left M.decode.toFunctor f Y
  | 0, 1, 1, _, _ => fun (X X' : M.code.Obj) (f : X ⟶ X') (Y : T.code.Obj) =>
    δᵣ_naturality_left M.decode.toFunctor f Y
  | 1, 1, 1, _, _ => fun (X X' : T.code.Obj) (f : X ⟶ X') (Y : T.code.Obj) =>
    (δ_natural_left T.decode f Y).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The comparison of composites is natural in the second cell. -/
theorem mapComp_naturality_right : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : M.collage.Cell i j h) (Y Y' : M.collage.Cell j l h') (g : Y ⟶ Y'),
    (functor M i l (h.trans h')).map (M.collage.mulLeft h h' X g) ≫ (mapComp M h h' X Y').hom =
      (mapComp M h h' X Y).hom ≫
        BimoduleCollage.whiskerLeft ((functor M i j h).obj X) ((functor M j l h').map g)
  | 0, 0, 0, _, _ => fun (X Y Y' : S.code.Obj) (g : Y ⟶ Y') =>
    (δ_natural_right S.decode X g).symm
  | 0, 0, 1, _, _ => fun (X : S.code.Obj) (Y Y' : M.code.Obj) (g : Y ⟶ Y') =>
    δₗ_naturality_right M.decode.toFunctor X g
  | 0, 1, 1, _, _ => fun (X : M.code.Obj) (Y Y' : T.code.Obj) (g : Y ⟶ Y') =>
    δᵣ_naturality_right M.decode.toFunctor X g
  | 1, 1, 1, _, _ => fun (X Y Y' : T.code.Obj) (g : Y ⟶ Y') =>
    (δ_natural_right T.decode X g).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The comparison of composites is associative. -/
theorem mapComp_assoc : ∀ {i j l p : Fin 2} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : M.collage.Cell i j h) (Y : M.collage.Cell j l h') (Z : M.collage.Cell l p h''),
    (functor M i p _).map (M.collage.assoc h h' h'' X Y Z).hom ≫
        (mapComp M h (h'.trans h'') X (M.collage.mul h' h'' Y Z)).hom ≫
          BimoduleCollage.whiskerLeft ((functor M i j h).obj X) (mapComp M h' h'' Y Z).hom =
      (mapComp M (h.trans h') h'' (M.collage.mul h h' X Y) Z).hom ≫
        BimoduleCollage.whiskerRight _ _ (mapComp M h h' X Y).hom ((functor M l p h'').obj Z) ≫
          (BimoduleCollage.associator ((functor M i j h).obj X) ((functor M j l h').obj Y)
            ((functor M l p h'').obj Z)).hom
  | 0, 0, 0, 0, _, _, _ => fun (X Y Z : S.code.Obj) =>
    (Functor.OplaxMonoidal.associativity S.decode X Y Z).symm
  | 0, 0, 0, 1, _, _, _ => fun (X Y : S.code.Obj) (Z : M.code.Obj) =>
    (δₗ_associativity M.decode.toFunctor X Y Z).symm
  | 0, 0, 1, 1, _, _, _ => fun (X : S.code.Obj) (Y : M.code.Obj) (Z : T.code.Obj) => by
    have h := M.decode.μ_middle X Y Z
    change M.decode.toFunctor.map (Canon.BimoduleCategory.middle k X Y Z).hom ≫
        δₗ M.decode.toFunctor X (Y ⊙ᵣ Z) ≫ X ⊴ₗ δᵣ M.decode.toFunctor Y Z =
      δᵣ M.decode.toFunctor (X ⊙ₗ Y) Z ≫ δₗ M.decode.toFunctor X Y ⊵ᵣ Z ≫
        (Canon.BimoduleCategory.middle k X (M.decode.toFunctor.obj Y) Z).hom
    rw [← cancel_epi (μᵣ M.decode.toFunctor (X ⊙ₗ Y) Z),
      ← cancel_epi (μₗ M.decode.toFunctor X Y ⊵ᵣ Z), reassoc_of% h]
    simp [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.comp_actionHomLeft_assoc]
  | 0, 1, 1, 1, _, _, _ => fun (X : M.code.Obj) (Y Z : T.code.Obj) => by
    have h := δᵣ_associativity_inv M.decode.toFunctor X Y Z
    change M.decode.toFunctor.map (αᵣ X Y Z).inv ≫ δᵣ M.decode.toFunctor X (Y ⊗ Z) ≫
      MonoidalRightAction.actionHomRight (C := T.carrier) (M.decode.toFunctor.obj X)
        (δ T.decode Y Z) =
      δᵣ M.decode.toFunctor (X ⊙ᵣ Y) Z ≫ δᵣ M.decode.toFunctor X Y ⊵ᵣ Z ≫
        (αᵣ (M.decode.toFunctor.obj X) (T.decode.obj Y) (T.decode.obj Z)).inv
    rw [← reassoc_of% h]
    congr 2
    change ((αᵣ (M.decode.toFunctor.obj X) (T.decode.obj Y) (T.decode.obj Z)).inv ≫
      MonoidalRightAction.actionHomRight (C := T.carrier) _ (μ T.decode Y Z)) ≫ _ = _
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.μ_δ]
    simp
  | 1, 1, 1, 1, _, _, _ => fun (X Y Z : T.code.Obj) =>
    (Functor.OplaxMonoidal.associativity T.decode X Y Z).symm
  | 0, 1, 0, _, _, h, _ => absurd h (by decide)
  | 1, 0, _, _, h, _, _ => absurd h (by decide)
  | 1, 1, 0, _, _, h, _ => absurd h (by decide)
  | 0, 0, 1, 0, _, _, h => absurd h (by decide)
  | 0, 1, 1, 0, _, _, h => absurd h (by decide)
  | 1, 1, 1, 0, _, _, h => absurd h (by decide)

/-- The comparisons are compatible with the left unitors. -/
theorem mapComp_leftUnitor : ∀ {i j : Fin 2} (h : i ≤ j) (X : M.collage.Cell i j h),
    (functor M i j h).map (M.collage.lu h X).hom =
      (mapComp M le_rfl h (M.collage.unit i) X).hom ≫
        BimoduleCollage.whiskerRight _ _ (mapId M i).hom ((functor M i j h).obj X) ≫
          (BimoduleCollage.leftUnitor ((functor M i j h).obj X)).hom
  | 0, 0, _ => fun (X : S.code.Obj) =>
    (Functor.OplaxMonoidal.left_unitality_hom S.decode X).symm
  | 0, 1, _ => fun (X : M.code.Obj) => (δₗ_unitality_hom M.decode.toFunctor X).symm
  | 1, 1, _ => fun (X : T.code.Obj) =>
    (Functor.OplaxMonoidal.left_unitality_hom T.decode X).symm
  | 1, 0, h => absurd h (by decide)

/-- The comparisons are compatible with the right unitors. -/
theorem mapComp_rightUnitor : ∀ {i j : Fin 2} (h : i ≤ j) (X : M.collage.Cell i j h),
    (functor M i j h).map (M.collage.ru h X).hom =
      (mapComp M h le_rfl X (M.collage.unit j)).hom ≫
        BimoduleCollage.whiskerLeft ((functor M i j h).obj X) (mapId M j).hom ≫
          (BimoduleCollage.rightUnitor ((functor M i j h).obj X)).hom
  | 0, 0, _ => fun (X : S.code.Obj) =>
    (Functor.OplaxMonoidal.right_unitality_hom S.decode X).symm
  | 0, 1, _ => fun (X : M.code.Obj) => (δᵣ_unitality_hom M.decode.toFunctor X).symm
  | 1, 1, _ => fun (X : T.code.Obj) =>
    (Functor.OplaxMonoidal.right_unitality_hom T.decode X).symm
  | 1, 0, h => absurd h (by decide)

/-- Decoding as an oplax functor. -/
def decodeOplax : CollagePoint M.collage ⥤ᵒᵖᴸ BimoduleCollage S.carrier T.carrier M.carrier where
  obj i := obj i.point
  map {i j} X := (functor M i.point j.point X.leq).obj X.cell
  map₂ {i j X _} η := (functor M i.point j.point X.leq).map η
  map₂_id {i j} X := (functor M i.point j.point X.leq).map_id X.cell
  map₂_comp {i j X _ _} η θ := (functor M i.point j.point X.leq).map_comp η θ
  mapId i := (mapId M i.point).hom
  mapComp X Y := (mapComp M X.leq Y.leq X.cell Y.cell).hom
  mapComp_naturality_left {_ _ _ X X'} η Y :=
    mapComp_naturality_left M X.leq Y.leq X.cell X'.cell η Y.cell
  mapComp_naturality_right X Y Y' η :=
    mapComp_naturality_right M X.leq Y.leq X.cell Y.cell Y'.cell η
  map₂_associator X Y Z := mapComp_assoc M X.leq Y.leq Z.leq X.cell Y.cell Z.cell
  map₂_leftUnitor X := mapComp_leftUnitor M X.leq X.cell
  map₂_rightUnitor X := mapComp_rightUnitor M X.leq X.cell

/-- The collage of the codes is sent to the official collage by decoding. -/
def decode : CollagePoint M.collage ⥤ᵖ BimoduleCollage S.carrier T.carrier M.carrier :=
  .mkOfOplax (decodeOplax M)
    { mapIdIso := fun i => mapId M i.point
      mapCompIso := fun X Y => mapComp M X.leq Y.leq X.cell Y.cell }

/-- Decoding is an equivalence on the cells over two points. -/
theorem isEquivalence_functor : ∀ (i j : Fin 2) (h : i ≤ j), (functor M i j h).IsEquivalence
  | 0, 0, _ => inferInstanceAs S.decode.IsEquivalence
  | 0, 1, _ => inferInstanceAs M.codeEquivalence.functor.IsEquivalence
  | 1, 1, _ => inferInstanceAs T.decode.IsEquivalence
  | 1, 0, h => absurd h (by decide)

/-- There are 1-morphisms in the official collage only from smaller to larger points. -/
theorem le_of_hom : ∀ i j : Fin 2,
    BimoduleCollage.Hom S.carrier T.carrier M.carrier (obj i) (obj j) → i ≤ j
  | 0, 0, _ => le_rfl
  | 0, 1, _ => by decide
  | 1, 1, _ => le_rfl
  | 1, 0, X => X.elim

/-- **The collage of a finite bimodule category is the official one.** As a bicategory the collage
`M.collage`, which is built from small categories equivalent to `S`, `M` and `T`, is equivalent to
the official collage of `M`: there is a pseudofunctor between them that is bijective on objects and
an equivalence on every category of 1-morphisms. -/
theorem exists_biequivalence :
    ∃ F : CollagePoint M.collage ⥤ᵖ BimoduleCollage S.carrier T.carrier M.carrier,
      F.obj ⟨0⟩ = false ∧ F.obj ⟨1⟩ = true ∧ ∀ i j, (F.mapFunctor i j).IsEquivalence := by
  refine ⟨decode M, rfl, rfl, fun i j => ?_⟩
  have h := isEquivalence_functor M i.point j.point
  exact
    { faithful := ⟨fun {X Y} f g e => (h X.leq).faithful.map_injective e⟩
      full := ⟨fun {X Y} f => (h X.leq).full.map_surjective f⟩
      essSurj := ⟨fun Y => by
        obtain ⟨X, ⟨e⟩⟩ := (h (le_of_hom M _ _ Y)).essSurj.mem_essImage Y
        exact ⟨⟨_, X⟩, ⟨e⟩⟩⟩ }

end Published3.Links.CollageDecode
