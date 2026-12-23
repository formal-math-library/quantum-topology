/-
The unit and the unitors of the chosen products, as asked of the relative Deligne product.
-/
import Canon.Lemmas.TensorCat.Suspension.Balanced
import Canon.Lemmas.TensorCat.Suspension.Unitors

/-!
# The unit as asked of the relative Deligne product

For a braided `B` the regular module category over `Bᴹᵒᵖ` is `B` with its left tensor product,
through the functor `unitFunctor`; on balanced functors the unitors take `b ⊠ x` and `x ⊠ b` to
`b ⊙ x`, naturally.

## Main definitions

* `TensorCat.Suspension.unitFunctor`, `TensorCat.Suspension.unitFunctorLeftLinear`: the
  identification of `B` with the regular module category.
* `TensorCat.Suspension.Products.balancedBoxLeft`,
  `TensorCat.Suspension.Products.balancedBoxRight`: the values of the unitors.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction Bicategory

open scoped MonoidalLeftAction MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

variable [IsFiniteAbelian k Bᴹᵒᵖ] [IsSemisimple Bᴹᵒᵖ]

omit [BraidedCategory B] in
variable (k B) in
/-- The regular module category over `Bᴹᵒᵖ` as a left module category over `B`. -/
@[reducible]
def regularLeftAction : MonoidalLeftAction B (regular k Bᴹᵒᵖ).carrier :=
  mopLeftAction (regular k Bᴹᵒᵖ)

variable (k B) in
/-- The category `B` as the regular module category over `Bᴹᵒᵖ`. -/
abbrev unitFunctor : B ⥤ (regular k Bᴹᵒᵖ).carrier := mopFunctor B

omit [BraidedCategory B] in
variable (k B) in
/-- The identification of `B` with the regular module category commutes with the actions of `B`. -/
@[reducible]
def unitFunctorLeftLinear :
    letI := regularLeftAction k B
    (unitFunctor k B).LeftLinear B :=
  letI := regularLeftAction k B
  leftLinearOfLineator (unitFunctor k B) (fun _ _ => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun b b' x => by
      change 𝟙 _ ≫ (α_ b b' x).hom.mop = (α_ b b' x).hom.mop ≫ 𝟙 _ ≫ (b ◁ 𝟙 (b' ⊗ x)).mop
      simp)
    (fun x => Category.id_comp _)

omit [BraidedCategory B] in
/-- The identification of `B` with the regular module category is an equivalence. -/
theorem unitFunctor_isEquivalence : (unitFunctor k B).IsEquivalence :=
  (mopEquiv B).isEquivalence_functor

omit [BraidedCategory B] in
/-- The identification of `B` with the regular module category is linear. -/
theorem unitFunctor_map_smul_add {b b' : B} (c : k) (f g : b ⟶ b') :
    (unitFunctor k B).map (f + c • g) = (unitFunctor k B).map f + c • (unitFunctor k B).map g :=
  rfl

namespace Products

variable (P : Products.{w, v, u} k Bᴹᵒᵖ) (X : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)

/-- The left unitor takes `b ⊠ x` to `b ⊙ x`. -/
def balancedBoxLeft (b : B) (x : X.carrier) :
    letI := regularLeftAction k B
    letI := braidedRightAction B (regular k Bᴹᵒᵖ).carrier
    (P.leftHom X).functor.obj
        (((P.balanced (regular k Bᴹᵒᵖ) X).functor.obj ((unitFunctor k B).obj b)).obj x) ≅
      b ⊙ₗ x :=
  P.boxLeft (mop b) x

/-- The value of the left unitor is natural. -/
theorem balancedBoxLeft_natural {b b' : B} {x x' : X.carrier} (f : b ⟶ b') (g : x ⟶ x') :
    letI := regularLeftAction k B
    letI := braidedRightAction B (regular k Bᴹᵒᵖ).carrier
    (P.leftHom X).functor.map
        (((P.balanced (regular k Bᴹᵒᵖ) X).functor.map ((unitFunctor k B).map f)).app x ≫
          ((P.balanced (regular k Bᴹᵒᵖ) X).functor.obj ((unitFunctor k B).obj b')).map g) ≫
        (P.balancedBoxLeft X b' x').hom =
      (P.balancedBoxLeft X b x).hom ≫ (f ⊙ₗₘ g) := by
  change (P.leftHom X).functor.map (P.pureHom (X := regular k Bᴹᵒᵖ) f.mop (𝟙 x) ≫
        P.pureHom (X := regular k Bᴹᵒᵖ) (𝟙 (mop b')) g) ≫ (P.boxLeft (mop b') x').hom =
    (P.boxLeft (mop b) x).hom ≫ (g ⊙ᵣₘ f.mop)
  rw [pureHom_comp, Category.comp_id, Category.id_comp, MonoidalRightAction.actionHom_def]
  exact P.boxLeft_natural f.mop g

/-- The right unitor takes `x ⊠ b` to `b ⊙ x`. -/
def balancedBoxRight (x : X.carrier) (b : B) :
    letI := regularLeftAction k B
    letI := braidedRightAction B X.carrier
    (P.rightHom X).functor.obj
        (((P.balanced X (regular k Bᴹᵒᵖ)).functor.obj x).obj ((unitFunctor k B).obj b)) ≅
      b ⊙ₗ x :=
  P.boxRight x (mop b)

/-- The value of the right unitor is natural. -/
theorem balancedBoxRight_natural {x x' : X.carrier} {b b' : B} (g : x ⟶ x') (f : b ⟶ b') :
    letI := regularLeftAction k B
    letI := braidedRightAction B X.carrier
    (P.rightHom X).functor.map
        (((P.balanced X (regular k Bᴹᵒᵖ)).functor.map g).app ((unitFunctor k B).obj b) ≫
          ((P.balanced X (regular k Bᴹᵒᵖ)).functor.obj x').map ((unitFunctor k B).map f)) ≫
        (P.balancedBoxRight X x' b').hom =
      (P.balancedBoxRight X x b).hom ≫ (f ⊙ₗₘ g) := by
  change (P.rightHom X).functor.map (P.pureHom (Y := regular k Bᴹᵒᵖ) g (𝟙 (mop b)) ≫
        P.pureHom (Y := regular k Bᴹᵒᵖ) (𝟙 x') f.mop) ≫ (P.boxRight x' (mop b')).hom =
    (P.boxRight x (mop b)).hom ≫ (g ⊙ᵣₘ f.mop)
  rw [pureHom_comp, Category.comp_id, Category.id_comp, MonoidalRightAction.actionHom_def]
  exact P.boxRight_natural g f.mop

end Products

end TensorCat.Suspension

end
