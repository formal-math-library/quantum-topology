/-
The comparisons of the chosen products with the balanced functors into them.
-/
import Canon.Lemmas.TensorCat.Suspension.Associator
import Canon.Lemmas.TensorCat.Suspension.Balanced

/-!
# The product functors on balanced functors

The isomorphisms `(F ⊠ G) (x ⊠ y) ≅ F x ⊠ G y` commute with the lineators of the chosen pairings,
so with the balancings and the left actions of the balanced functors they give; the product of
module transformations is linear in each factor.

## Main results

* `TensorCat.Suspension.Products.boxMap_lin_left`, `TensorCat.Suspension.Products.boxMap_lin_right`:
  `boxMap` commutes with the lineators.
* `TensorCat.Suspension.Products.balancedBoxMap`, `TensorCat.Suspension.Products.balancedBoxAssoc`
  and the theorems after them: the comparisons, as asked of the relative Deligne product.
* `TensorCat.Suspension.Products.tensorHom₂_add_smul_left`,
  `TensorCat.Suspension.Products.tensorHom₂_add_smul_right`: linearity.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction Bicategory

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

namespace Products

section Lineators

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  (P : Products.{w, v, u} k A) {X X' Y Y' : CategoryTheory.SemisimpleModuleCat.{v, u} k A}

/-- `boxMap` commutes with the lineators of the first variable. -/
theorem boxMap_lin_left (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) (c : A) :
    (P.tensorHom F G).functor.map ((P.pairing X Y).lin (.inl ()) (x, y) c).hom ≫
        δᵣ (P.tensorHom F G).functor (P.pure x y) c ≫ (P.boxMap F G x y).hom ⊵ᵣ c =
      (P.boxMap F G (x ⊙ᵣ c) y).hom ≫ P.pureHom (δᵣ F.functor x c) (𝟙 (G.functor.obj y)) ≫
        ((P.pairing X' Y').lin (.inl ()) (F.functor.obj x, G.functor.obj y) c).hom :=
  (Category.assoc _ _ _).symm.trans ((P.tensorHomIso F G).hom.comm (.inl ()) (x, y) c).symm

/-- `boxMap` commutes with the lineators of the second variable. -/
theorem boxMap_lin_right (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) (c : A) :
    (P.tensorHom F G).functor.map ((P.pairing X Y).lin (.inr ()) (x, y) c).hom ≫
        δᵣ (P.tensorHom F G).functor (P.pure x y) c ≫ (P.boxMap F G x y).hom ⊵ᵣ c =
      (P.boxMap F G x (y ⊙ᵣ c)).hom ≫ P.pureHom (𝟙 (F.functor.obj x)) (δᵣ G.functor y c) ≫
        ((P.pairing X' Y').lin (.inr ()) (F.functor.obj x, G.functor.obj y) c).hom :=
  (Category.assoc _ _ _).symm.trans ((P.tensorHomIso F G).hom.comm (.inr ()) (x, y) c).symm

/-- Two isomorphisms carried to two others carry the one difference to the other. -/
private theorem map_comp_inv_eq {C D : Type*} [Category C] [Category D] (T : C ⥤ D) {a b s : C}
    {a' b' s' p p' t : D} {l : a ⟶ s} {r : b ≅ s} {l' : p ⟶ s'} {r' : p' ≅ s'} {d : T.obj s ⟶ t}
    {e : t ⟶ s'} {f : T.obj a ⟶ a'} {g : a' ⟶ p} {f' : T.obj b ⟶ b'} {g' : b' ⟶ p'}
    (hl : T.map l ≫ d ≫ e = f ≫ g ≫ l') (hr : T.map r.hom ≫ d ≫ e = f' ≫ g' ≫ r'.hom) :
    T.map (l ≫ r.inv) ≫ f' ≫ g' = f ≫ g ≫ l' ≫ r'.inv := by
  rw [← cancel_mono r'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hr, ← hl, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `boxMap` commutes with moving an acting object from the first variable to the second. -/
theorem boxMap_lin (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) (c : A) :
    (P.tensorHom F G).functor.map (((P.pairing X Y).lin (.inl ()) (x, y) c).hom ≫
          ((P.pairing X Y).lin (.inr ()) (x, y) c).inv) ≫
        (P.boxMap F G x (y ⊙ᵣ c)).hom ≫ P.pureHom (𝟙 (F.functor.obj x)) (δᵣ G.functor y c) =
      (P.boxMap F G (x ⊙ᵣ c) y).hom ≫ P.pureHom (δᵣ F.functor x c) (𝟙 (G.functor.obj y)) ≫
        ((P.pairing X' Y').lin (.inl ()) (F.functor.obj x, G.functor.obj y) c).hom ≫
          ((P.pairing X' Y').lin (.inr ()) (F.functor.obj x, G.functor.obj y) c).inv :=
  map_comp_inv_eq (P.tensorHom F G).functor (P.boxMap_lin_left F G x y c)
    (P.boxMap_lin_right F G x y c)

/-- `f ⊠ g` is linear in `g`. -/
theorem pureHom_add_smul_right {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x')
    (g g' : y ⟶ y') (r : k) :
    P.pureHom f (g + r • g') = P.pureHom f g + r • P.pureHom f g' :=
  (P.pairing X Y).map_rel (i := (x, y)) (j := (x', y')) (f := (f, g)) (g := (f, g'))
    (h := (f, g + r • g')) (Or.inr ⟨rfl, rfl, rfl⟩)

/-- `f ⊠ g` is linear in `f`. -/
theorem pureHom_add_smul_left {x x' : X.carrier} {y y' : Y.carrier} (f f' : x ⟶ x')
    (g : y ⟶ y') (r : k) :
    P.pureHom (f + r • f') g = P.pureHom f g + r • P.pureHom f' g :=
  (P.pairing X Y).map_rel (i := (x, y)) (j := (x', y')) (f := (f, g)) (g := (f', g))
    (h := (f + r • f', g)) (Or.inl ⟨rfl, rfl, rfl⟩)

/-- The product of module transformations is linear in the second factor. -/
theorem tensorHom₂_add_smul_right {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η : F ⟶ F') (θ θ' : G ⟶ G')
    (r : k) : P.tensorHom₂ η (θ + r • θ') = P.tensorHom₂ η θ + r • P.tensorHom₂ η θ' :=
  P.ext₂ fun x y => by
    change _ = (P.tensorHom₂ η θ).1.app _ + r • (P.tensorHom₂ η θ').1.app _
    rw [← cancel_mono (P.boxMap F' G' x y).hom, Preadditive.add_comp, Linear.smul_comp,
      tensorHom₂_app, tensorHom₂_app, tensorHom₂_app,
      show (θ + r • θ').1.app y = θ.1.app y + r • θ'.1.app y from rfl,
      pureHom_add_smul_right, Preadditive.comp_add, Linear.comp_smul]

/-- The product of module transformations is linear in the first factor. -/
theorem tensorHom₂_add_smul_left {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η η' : F ⟶ F') (θ : G ⟶ G')
    (r : k) : P.tensorHom₂ (η + r • η') θ = P.tensorHom₂ η θ + r • P.tensorHom₂ η' θ :=
  P.ext₂ fun x y => by
    change _ = (P.tensorHom₂ η θ).1.app _ + r • (P.tensorHom₂ η' θ).1.app _
    rw [← cancel_mono (P.boxMap F' G' x y).hom, Preadditive.add_comp, Linear.smul_comp,
      tensorHom₂_app, tensorHom₂_app, tensorHom₂_app,
      show (η + r • η').1.app x = η.1.app x + r • η'.1.app x from rfl,
      pureHom_add_smul_left, Preadditive.comp_add, Linear.comp_smul]

end Lineators

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

variable (P : Products.{w, v, u} k Bᴹᵒᵖ)
  {X X' X'' Y Y' Y'' : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

/-- The tensor product of two module functors takes `x ⊠ y` to `F x ⊠ G y`. -/
def balancedBoxMap (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (P.assocData.tensorHom F G).functor.obj
        (letI := braidedRightAction B X.carrier
         ((P.balanced X Y).functor.obj x).obj y) ≅
      (letI := braidedRightAction B X'.carrier
       ((P.balanced X' Y').functor.obj (F.functor.obj x)).obj (G.functor.obj y)) :=
  P.boxMap F G x y

/-- `balancedBoxMap` is natural. -/
theorem balancedBoxMap_natural (F : X ⟶ X') (G : Y ⟶ Y') {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier}
    (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂) :
    letI := braidedRightAction B X.carrier
    letI := braidedRightAction B X'.carrier
    (P.assocData.tensorHom F G).functor.map
        (((P.balanced X Y).functor.map f).app y₁ ≫ ((P.balanced X Y).functor.obj x₂).map g) ≫
        (P.balancedBoxMap F G x₂ y₂).hom =
      (P.balancedBoxMap F G x₁ y₁).hom ≫
        ((P.balanced X' Y').functor.map (F.functor.map f)).app (G.functor.obj y₁) ≫
          ((P.balanced X' Y').functor.obj (F.functor.obj x₂)).map (G.functor.map g) := by
  change (P.tensorHom F G).functor.map (P.pureHom f (𝟙 y₁) ≫ P.pureHom (𝟙 x₂) g) ≫
      (P.boxMap F G x₂ y₂).hom =
    (P.boxMap F G x₁ y₁).hom ≫ P.pureHom (F.functor.map f) (𝟙 _) ≫
      P.pureHom (𝟙 _) (G.functor.map g)
  simp only [pureHom_comp, Category.comp_id, Category.id_comp]
  exact P.boxMap_natural F G f g

/-- `balancedBoxMap` commutes with the balancings. -/
theorem balancedBoxMap_balancing (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (b : B)
    (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    letI := braidedRightAction B X'.carrier
    (P.assocData.tensorHom F G).functor.map ((P.balanced X Y).balancing x b y).hom ≫
        (P.balancedBoxMap F G x (b ⊙ₗ y)).hom ≫
        ((P.balanced X' Y').functor.obj (F.functor.obj x)).map (δᵣ G.functor y (mop b)) =
      (P.balancedBoxMap F G (b ⊙ₗ x) y).hom ≫
        ((P.balanced X' Y').functor.map (δᵣ F.functor x (mop b))).app (G.functor.obj y) ≫
          ((P.balanced X' Y').balancing (F.functor.obj x) b (G.functor.obj y)).hom :=
  P.boxMap_lin F G x y (mop b)

/-- `balancedBoxMap` commutes with the actions of `B`. -/
theorem balancedBoxMap_lineator (F : X ⟶ X') (G : Y ⟶ Y') (a : B) (x : X.carrier)
    (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    letI := braidedRightAction B X'.carrier
    letI := P.balancedLeftLinear X Y y
    letI := P.balancedLeftLinear X' Y' (G.functor.obj y)
    (P.assocData.tensorHom F G).functor.map
          (δₗ ((P.balanced X Y).functor.flip.obj y) a x) ≫
        δᵣ (P.assocData.tensorHom F G).functor (((P.balanced X Y).functor.obj x).obj y) (mop a) ≫
        a ⊴ₗ (P.balancedBoxMap F G x y).hom =
      (P.balancedBoxMap F G (a ⊙ₗ x) y).hom ≫
        ((P.balanced X' Y').functor.map (δᵣ F.functor x (mop a))).app (G.functor.obj y) ≫
          δₗ ((P.balanced X' Y').functor.flip.obj (G.functor.obj y)) a (F.functor.obj x) :=
  P.boxMap_lin_left F G x y (mop a)

/-- `balancedBoxMap` commutes with the module transformations. -/
theorem balancedBoxMap_map₂ {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η : F ⟶ F') (θ : G ⟶ G')
    (x : X.carrier) (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    letI := braidedRightAction B X'.carrier
    (P.assocData.tensor.map₂ (f := F ×ₘ G) (g := F' ×ₘ G') (η ×ₘ θ)).1.app
          (((P.balanced X Y).functor.obj x).obj y) ≫ (P.balancedBoxMap F' G' x y).hom =
      (P.balancedBoxMap F G x y).hom ≫
        ((P.balanced X' Y').functor.map (η.1.app x)).app (G.functor.obj y) ≫
          ((P.balanced X' Y').functor.obj (F'.functor.obj x)).map (θ.1.app y) := by
  change (P.tensorHom₂ η θ).1.app (P.pure x y) ≫ (P.boxMap F' G' x y).hom =
    (P.boxMap F G x y).hom ≫ P.pureHom (η.1.app x) (𝟙 _) ≫ P.pureHom (𝟙 _) (θ.1.app y)
  rw [pureHom_comp, Category.comp_id, Category.id_comp]
  exact P.tensorHom₂_app η θ x y

/-- `balancedBoxMap` commutes with composition. -/
theorem balancedBoxMap_comp (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'')
    (x : X.carrier) (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    (P.assocData.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom.1.app
          (((P.balanced X Y).functor.obj x).obj y) ≫
        (P.assocData.tensorHom F' G').functor.map (P.balancedBoxMap F G x y).hom ≫
          (P.balancedBoxMap F' G' (F.functor.obj x) (G.functor.obj y)).hom =
      (P.balancedBoxMap (F ≫ F') (G ≫ G') x y).hom :=
  P.tensorComp_app F F' G G' x y

/-- `balancedBoxMap` commutes with the identities. -/
theorem balancedBoxMap_id (x : X.carrier) (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    (P.assocData.tensor.mapId (X, Y)).hom.1.app (((P.balanced X Y).functor.obj x).obj y) =
      (P.balancedBoxMap (𝟙 X) (𝟙 Y) x y).hom :=
  P.tensorId_app x y

variable {Z : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

/-- The associator takes `(x ⊠ y) ⊠ z` to `x ⊠ (y ⊠ z)`. -/
def balancedBoxAssoc (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    letI := braidedRightAction B X.carrier
    letI := braidedRightAction B Y.carrier
    letI := braidedRightAction B (P.assocData.tensorObj X Y).carrier
    (P.assocData.assocApp X Y Z).functor.obj
        (((P.balanced (P.assocData.tensorObj X Y) Z).functor.obj
          (((P.balanced X Y).functor.obj x).obj y)).obj z) ≅
      ((P.balanced X (P.assocData.tensorObj Y Z)).functor.obj x).obj
        (((P.balanced Y Z).functor.obj y).obj z) :=
  P.boxAssoc x y z

/-- `balancedBoxAssoc` is natural. -/
theorem balancedBoxAssoc_natural {x x' : X.carrier} {y y' : Y.carrier} {z z' : Z.carrier}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    letI := braidedRightAction B X.carrier
    letI := braidedRightAction B Y.carrier
    letI := braidedRightAction B (P.assocData.tensorObj X Y).carrier
    (P.assocData.assocApp X Y Z).functor.map
        (((P.balanced (P.assocData.tensorObj X Y) Z).functor.map
            (((P.balanced X Y).functor.map f).app y ≫
              ((P.balanced X Y).functor.obj x').map g)).app z ≫
          ((P.balanced (P.assocData.tensorObj X Y) Z).functor.obj
            (((P.balanced X Y).functor.obj x').obj y')).map h) ≫
        (P.balancedBoxAssoc x' y' z').hom =
      (P.balancedBoxAssoc x y z).hom ≫
        ((P.balanced X (P.assocData.tensorObj Y Z)).functor.map f).app
            (((P.balanced Y Z).functor.obj y).obj z) ≫
          ((P.balanced X (P.assocData.tensorObj Y Z)).functor.obj x').map
            (((P.balanced Y Z).functor.map g).app z ≫ ((P.balanced Y Z).functor.obj y').map h) := by
  change (P.assocHom X Y Z).functor.map (P.pureHom (P.pureHom f (𝟙 y) ≫ P.pureHom (𝟙 x') g) (𝟙 z) ≫
        P.pureHom (𝟙 (P.pure x' y')) h) ≫ (P.boxAssoc x' y' z').hom =
    (P.boxAssoc x y z).hom ≫ P.pureHom f (𝟙 (P.pure y z)) ≫
      P.pureHom (𝟙 x') (P.pureHom g (𝟙 z) ≫ P.pureHom (𝟙 y') h)
  simp only [pureHom_comp, Category.comp_id, Category.id_comp]
  exact P.boxAssoc_natural f g h

end Products

end TensorCat.Suspension

end
