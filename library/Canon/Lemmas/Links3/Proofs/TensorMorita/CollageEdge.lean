import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Lemmas.Links3.Proofs.TensorMorita.CollageBicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdge
import Canon.Published3.TensorCat.BimoduleCollage

/-!
# The collage of a coded bimodule category

The proof that the Morita 3-category of tensor categories exists gives each coded bimodule category
`M` over coded tensor categories `A` and `B` a collage on two points.  As a bicategory it is the
official collage of `M`: there is a pseudofunctor between them that is the identity on the
categories of 1-morphisms.

## Main results

* `Published3.Links.CollageEdge.exists_isomorphism`: the bicategories are isomorphic.
-/

universe w

noncomputable section

namespace Published3.Links.CollageEdge

open CategoryTheory Bicategory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] (A B : Canon.FiniteCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : B.Obj, PreservesFiniteColimits (tensorRight X)]
  (M : Canon.FiniteCode k) [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [Canon.BimoduleCategory k A.Obj B.Obj M.Obj]

/-- A bimodule category of the proofs as an official one. -/
@[implicit_reducible]
def bimodule : TensorCat.BimoduleCategory A.Obj B.Obj M.Obj :=
  (bimoduleCategoryEquiv (k := k) inferInstance).1

attribute [local instance] bimodule

/-- The two points as the objects of the official collage. -/
def obj : Fin 2 → Bool
  | 0 => false
  | 1 => true

/-- The cells over two points as 1-morphisms of the official collage. -/
def functor : ∀ (i j : Fin 2) (h : i ≤ j), (Canon.Collage.edge A B M).Cell i j h ⥤
    BimoduleCollage.Hom A.Obj B.Obj M.Obj (obj i) (obj j)
  | 0, 0, _ => 𝟭 A.Obj
  | 0, 1, _ => 𝟭 M.Obj
  | 1, 1, _ => 𝟭 B.Obj
  | 1, 0, h => absurd h (by decide)

/-- The units agree. -/
def mapId : ∀ i : Fin 2, (functor A B M i i le_rfl).obj ((Canon.Collage.edge A B M).unit i) ≅
      BimoduleCollage.id (obj i)
  | 0 => Iso.refl (𝟙_ A.Obj)
  | 1 => Iso.refl (𝟙_ B.Obj)

/-- The composites agree. -/
def mapComp : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) (X : (Canon.Collage.edge A B M).Cell i j h)
    (Y : (Canon.Collage.edge A B M).Cell j l h'),
    (functor A B M i l (h.trans h')).obj ((Canon.Collage.edge A B M).mul h h' X Y) ≅
      BimoduleCollage.comp ((functor A B M i j h).obj X) ((functor A B M j l h').obj Y)
  | 0, 0, 0, _, _ => fun (X Y : A.Obj) => Iso.refl (X ⊗ Y)
  | 0, 0, 1, _, _ => fun (X : A.Obj) (Y : M.Obj) => Iso.refl (X ⊙ₗ Y)
  | 0, 1, 1, _, _ => fun (X : M.Obj) (Y : B.Obj) => Iso.refl (X ⊙ᵣ Y)
  | 1, 1, 1, _, _ => fun (X Y : B.Obj) => Iso.refl (X ⊗ Y)
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The compositions agree on the morphisms of the first cell. -/
theorem mapComp_naturality_left : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X X' : (Canon.Collage.edge A B M).Cell i j h) (f : X ⟶ X')
    (Y : (Canon.Collage.edge A B M).Cell j l h'),
    (functor A B M i l (h.trans h')).map ((Canon.Collage.edge A B M).mulRight h h' f Y) ≫
        (mapComp A B M h h' X' Y).hom =
      (mapComp A B M h h' X Y).hom ≫ BimoduleCollage.whiskerRight _ _ ((functor A B M i j h).map f)
        ((functor A B M j l h').obj Y)
  | 0, 0, 0, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 0, 0, 1, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 0, 1, 1, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 1, 1, 1, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The compositions agree on the morphisms of the second cell. -/
theorem mapComp_naturality_right : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : (Canon.Collage.edge A B M).Cell i j h) (Y Y' : (Canon.Collage.edge A B M).Cell j l h')
    (g : Y ⟶ Y'),
    (functor A B M i l (h.trans h')).map ((Canon.Collage.edge A B M).mulLeft h h' X g) ≫
        (mapComp A B M h h' X Y').hom =
      (mapComp A B M h h' X Y).hom ≫ BimoduleCollage.whiskerLeft ((functor A B M i j h).obj X)
        ((functor A B M j l h').map g)
  | 0, 0, 0, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 0, 0, 1, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 0, 1, 1, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 1, 1, 1, _, _ => fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The associators agree. -/
theorem mapComp_assoc : ∀ {i j l p : Fin 2} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (Canon.Collage.edge A B M).Cell i j h) (Y : (Canon.Collage.edge A B M).Cell j l h')
    (Z : (Canon.Collage.edge A B M).Cell l p h''),
    (functor A B M i p _).map ((Canon.Collage.edge A B M).assoc h h' h'' X Y Z).hom ≫
        (mapComp A B M h (h'.trans h'') X ((Canon.Collage.edge A B M).mul h' h'' Y Z)).hom ≫
          BimoduleCollage.whiskerLeft ((functor A B M i j h).obj X)
            (mapComp A B M h' h'' Y Z).hom =
      (mapComp A B M (h.trans h') h'' ((Canon.Collage.edge A B M).mul h h' X Y) Z).hom ≫
        BimoduleCollage.whiskerRight _ _ (mapComp A B M h h' X Y).hom
            ((functor A B M l p h'').obj Z) ≫
          (BimoduleCollage.associator ((functor A B M i j h).obj X) ((functor A B M j l h').obj Y)
            ((functor A B M l p h'').obj Z)).hom
  | 0, 0, 0, 0, _, _, _ => fun (X Y Z : A.Obj) => by
    change (α_ X Y Z).hom ≫ 𝟙 _ ≫ X ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ Z ≫ (α_ X Y Z).hom
    simp
  | 0, 0, 0, 1, _, _, _ => fun (X Y : A.Obj) (Z : M.Obj) => by
    change (αₗ X Y Z).hom ≫ 𝟙 _ ≫ X ⊴ₗ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ⊵ₗ Z ≫ (αₗ X Y Z).hom
    simp
  | 0, 0, 1, 1, _, _, _ => fun (X : A.Obj) (Y : M.Obj) (Z : B.Obj) => by
    change (Canon.BimoduleCategory.middle k X Y Z).hom ≫ 𝟙 _ ≫ X ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ Z ≫ (Canon.BimoduleCategory.middle k X Y Z).hom
    simp
  | 0, 1, 1, 1, _, _, _ => fun (X : M.Obj) (Y Z : B.Obj) => by
    change (αᵣ X Y Z).inv ≫ 𝟙 _ ≫ X ⊴ᵣ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ⊵ᵣ Z ≫ (αᵣ X Y Z).inv
    simp
  | 1, 1, 1, 1, _, _, _ => fun (X Y Z : B.Obj) => by
    change (α_ X Y Z).hom ≫ 𝟙 _ ≫ X ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ Z ≫ (α_ X Y Z).hom
    simp
  | 0, 1, 0, _, _, h, _ => absurd h (by decide)
  | 1, 0, _, _, h, _, _ => absurd h (by decide)
  | 1, 1, 0, _, _, h, _ => absurd h (by decide)
  | 0, 0, 1, 0, _, _, h => absurd h (by decide)
  | 0, 1, 1, 0, _, _, h => absurd h (by decide)
  | 1, 1, 1, 0, _, _, h => absurd h (by decide)

/-- The left unitors agree. -/
theorem mapComp_leftUnitor : ∀ {i j : Fin 2} (h : i ≤ j)
    (X : (Canon.Collage.edge A B M).Cell i j h),
    (functor A B M i j h).map ((Canon.Collage.edge A B M).lu h X).hom =
      (mapComp A B M le_rfl h ((Canon.Collage.edge A B M).unit i) X).hom ≫
        BimoduleCollage.whiskerRight _ _ (mapId A B M i).hom ((functor A B M i j h).obj X) ≫
          (BimoduleCollage.leftUnitor ((functor A B M i j h).obj X)).hom
  | 0, 0, _ => fun (X : A.Obj) => by
    change (λ_ X).hom = 𝟙 _ ≫ 𝟙 _ ▷ X ≫ (λ_ X).hom
    simp
  | 0, 1, _ => fun (X : M.Obj) => by
    change (λₗ X).hom = 𝟙 _ ≫ 𝟙 (𝟙_ A.Obj) ⊵ₗ X ≫ (λₗ X).hom
    simp
  | 1, 1, _ => fun (X : B.Obj) => by
    change (λ_ X).hom = 𝟙 _ ≫ 𝟙 _ ▷ X ≫ (λ_ X).hom
    simp
  | 1, 0, h => absurd h (by decide)

/-- The right unitors agree. -/
theorem mapComp_rightUnitor : ∀ {i j : Fin 2} (h : i ≤ j)
    (X : (Canon.Collage.edge A B M).Cell i j h),
    (functor A B M i j h).map ((Canon.Collage.edge A B M).ru h X).hom =
      (mapComp A B M h le_rfl X ((Canon.Collage.edge A B M).unit j)).hom ≫
        BimoduleCollage.whiskerLeft ((functor A B M i j h).obj X) (mapId A B M j).hom ≫
          (BimoduleCollage.rightUnitor ((functor A B M i j h).obj X)).hom
  | 0, 0, _ => fun (X : A.Obj) => by
    change (ρ_ X).hom = 𝟙 _ ≫ X ◁ 𝟙 _ ≫ (ρ_ X).hom
    simp
  | 0, 1, _ => fun (X : M.Obj) => by
    change (ρᵣ X).hom = 𝟙 _ ≫ X ⊴ᵣ 𝟙 (𝟙_ B.Obj) ≫ (ρᵣ X).hom
    simp
  | 1, 1, _ => fun (X : B.Obj) => by
    change (ρ_ X).hom = 𝟙 _ ≫ X ◁ 𝟙 _ ≫ (ρ_ X).hom
    simp
  | 1, 0, h => absurd h (by decide)

/-- The collage of a coded bimodule category is sent to the official collage. -/
def toOfficial : CollagePoint (Canon.Collage.edge A B M) ⥤ᵖ BimoduleCollage A.Obj B.Obj M.Obj :=
  .mkOfOplax
    { obj := fun i => obj i.point
      map := fun {i j} X => (functor A B M i.point j.point X.leq).obj X.cell
      map₂ := fun {i j X _} η => (functor A B M i.point j.point X.leq).map η
      map₂_id := fun {i j} X => (functor A B M i.point j.point X.leq).map_id X.cell
      map₂_comp := fun {i j X _ _} η θ => (functor A B M i.point j.point X.leq).map_comp η θ
      mapId := fun i => (mapId A B M i.point).hom
      mapComp := fun X Y => (mapComp A B M X.leq Y.leq X.cell Y.cell).hom
      mapComp_naturality_left := fun {_ _ _ X X'} η Y =>
        mapComp_naturality_left A B M X.leq Y.leq X.cell X'.cell η Y.cell
      mapComp_naturality_right := fun X Y Y' η =>
        mapComp_naturality_right A B M X.leq Y.leq X.cell Y.cell Y'.cell η
      map₂_associator := fun X Y Z =>
        mapComp_assoc A B M X.leq Y.leq Z.leq X.cell Y.cell Z.cell
      map₂_leftUnitor := fun X => mapComp_leftUnitor A B M X.leq X.cell
      map₂_rightUnitor := fun X => mapComp_rightUnitor A B M X.leq X.cell }
    { mapIdIso := fun i => mapId A B M i.point
      mapCompIso := fun X Y => mapComp A B M X.leq Y.leq X.cell Y.cell }

/-- Every 1-morphism of the official collage comes from a cell. -/
theorem exists_functor_obj_eq : ∀ (i j : Fin 2)
    (Y : BimoduleCollage.Hom A.Obj B.Obj M.Obj (obj i) (obj j)),
    ∃ (h : i ≤ j) (X : (Canon.Collage.edge A B M).Cell i j h), (functor A B M i j h).obj X = Y
  | 0, 0, Y => ⟨le_rfl, Y, rfl⟩
  | 0, 1, Y => ⟨by decide, Y, rfl⟩
  | 1, 1, Y => ⟨le_rfl, Y, rfl⟩
  | 1, 0, Y => Y.elim

/-- Different cells are different 1-morphisms of the official collage, with the same morphisms
between them. -/
theorem injective_functor : ∀ (i j : Fin 2) (h : i ≤ j),
    Function.Injective (functor A B M i j h).obj ∧
      ∀ X Y, Function.Bijective fun f : X ⟶ Y => (functor A B M i j h).map f
  | 0, 0, _ => ⟨Function.injective_id, fun _ _ => Function.bijective_id⟩
  | 0, 1, _ => ⟨Function.injective_id, fun _ _ => Function.bijective_id⟩
  | 1, 1, _ => ⟨Function.injective_id, fun _ _ => Function.bijective_id⟩
  | 1, 0, h => absurd h (by decide)

/-- **The collage of a coded bimodule category is the official one.** There is a pseudofunctor from
it to the official collage that is bijective on objects, on 1-morphisms and on 2-morphisms. -/
theorem exists_isomorphism :
    ∃ F : CollagePoint (Canon.Collage.edge A B M) ⥤ᵖ BimoduleCollage A.Obj B.Obj M.Obj,
      F.obj ⟨0⟩ = false ∧ F.obj ⟨1⟩ = true ∧
        ∀ i j, Function.Bijective (fun X : i ⟶ j => F.map X) ∧
          ∀ X Y : i ⟶ j, Function.Bijective fun η : X ⟶ Y => F.map₂ η := by
  refine ⟨toOfficial A B M, rfl, rfl, fun i j => ⟨⟨fun X X' h => ?_, fun Y => ?_⟩, fun X Y =>
    (injective_functor A B M i.point j.point X.leq).2 X.cell Y.cell⟩⟩
  · obtain ⟨l, X⟩ := X
    obtain ⟨l', X'⟩ := X'
    exact congrArg _ ((injective_functor A B M i.point j.point l).1 h)
  · obtain ⟨l, X, h⟩ := exists_functor_obj_eq A B M i.point j.point Y
    exact ⟨⟨l, X⟩, h⟩

end Published3.Links.CollageEdge
