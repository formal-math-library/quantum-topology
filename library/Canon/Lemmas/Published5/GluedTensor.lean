/-
The tensor product of families of objects of the components of extension data.
-/
import Canon.Lemmas.Published5.CompositeUnit
import Canon.Lemmas.Published5.FamilyLinear
import Canon.Lemmas.Published5.FamilyUnit
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Published5.ExtensionData

/-!
# The glued category of extension data

For extension data `D`, families `X` of objects `X g` of the components form a monoidal category,
with `(X ⊗ Y) m = ⨁ X g ⊠ Y h` over all `g` and `h` with `g h = m`.

* `Published5.ExtensionData.Glued D`: this category.
* `Published5.ExtensionData.familyTensor D`, `familyUnit D`: the products of the components and
  their unit, from which its coherence follows.
-/

noncomputable section

namespace Published5.ExtensionData

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  (D : ExtensionData C G)

instance hasFiniteBiproducts_component (g : G) : HasFiniteBiproducts (D.component g).carrier :=
  IsLocallyFinite.hasFiniteBiproducts k _

/-- The product `x ⊠ y` of objects of degrees `g` and `h`, as a functor of two variables. -/
abbrev mul {g h m : G} (p : g * h = m) :
    (D.component g).carrier ⥤ (D.component h).carrier ⥤ (D.component m).carrier :=
  (D.product p).functor.functor

instance additive_mul {g h m : G} (p : g * h = m) (x : (D.component g).carrier) :
    ((D.mul p).obj x).Additive :=
  ((D.product p).functor.isRightExactBilinear.1 x).1

instance additive_flip_mul {g h m : G} (p : g * h = m) (y : (D.component h).carrier) :
    ((D.mul p).flip.obj y).Additive :=
  ((D.product p).functor.isRightExactBilinear.2 y).1

/-- The image in degree one of the unit object of `C`. -/
def unitObj : (D.component 1).carrier :=
  D.unit.toFunctor.obj (𝟙_ C.carrier)

/-- The isomorphism `e ⊠ e ≅ e` for the image `e` of the unit object. -/
def unitMul : ((D.mul (one_mul 1)).obj D.unitObj).obj D.unitObj ≅ D.unitObj :=
  (D.leftUnit (𝟙_ C.carrier) D.unitObj).symm ≪≫ λₗ D.unitObj

/-- The products of the components, as functors of two variables. -/
def familyTensor : FamilyTensor fun g => (D.component g).carrier where
  mul := D.mul
  additive_right := D.additive_mul
  additive_left := D.additive_flip_mul
  assoc p q p' q' := (D.assoc p q p' q').iso
  assoc_left p q p' q' x x' φ y z := by
    simpa using (D.assoc p q p' q').iso_naturality φ (𝟙 y) (𝟙 z)
  assoc_middle p q p' q' x y y' φ z := by
    simpa using (D.assoc p q p' q').iso_naturality (𝟙 x) φ (𝟙 z)
  assoc_right p q p' q' x y z z' φ := by
    simpa using (D.assoc p q p' q').iso_naturality (𝟙 x) (𝟙 y) φ
  pentagon := D.pentagon

/-- The unit of the products. -/
def familyUnit : D.familyTensor.Unit where
  obj := D.unitObj
  iso := D.unitMul
  left g :=
    have : ((D.mul (one_mul g)).obj D.unitObj).IsEquivalence :=
      isEquivalence_unit_mul D.unit_isEquivalence (D.product (one_mul g))
    .ofFullyFaithful ((D.mul (one_mul g)).obj D.unitObj)
  right g :=
    have : ((D.mul (mul_one g)).flip.obj D.unitObj).IsEquivalence :=
      isEquivalence_mul_unit D.unit_isEquivalence (D.product (mul_one g))
    .ofFullyFaithful ((D.mul (mul_one g)).flip.obj D.unitObj)

/-- The glued category: an object is a family `X` of objects `X g` of the components, which stands
for their direct sum. -/
def Glued : Type (w + 1) :=
  ∀ g, (D.component g).carrier

instance category_glued : Category.{w} D.Glued :=
  inferInstanceAs (Category (∀ g, (D.component g).carrier))

instance preadditive_glued : Preadditive D.Glued :=
  PiAbelian.preadditive (C := fun g => (D.component g).carrier)

instance linear_glued : Linear k D.Glued :=
  piLinear k fun g => (D.component g).carrier

namespace Glued

variable {D} [Finite G]

/-- The tensor product: `(X ⊗ Y) m` is the direct sum of the products `X g ⊠ Y h` over all `g` and
`h` with `g h = m`. -/
def tensorObj (X Y : D.Glued) : D.Glued := fun m =>
  ⨁ fun p : { p : G × G // p.1 * p.2 = m } => ((D.mul p.2).obj (X p.1.1)).obj (Y p.1.2)

/-- The inclusion of a summand of the tensor product. -/
def inj (X Y : D.Glued) {g h m : G} (p : g * h = m) :
    ((D.mul p).obj (X g)).obj (Y h) ⟶ tensorObj X Y m :=
  biproduct.ι (fun p : { p : G × G // p.1 * p.2 = m } =>
    ((D.mul p.2).obj (X p.1.1)).obj (Y p.1.2)) ⟨(g, h), p⟩

/-- The tensor product with a morphism on the right: on every summand it is that of the data. -/
def whiskerLeft (X : D.Glued) {Y Y' : D.Glued} (φ : Y ⟶ Y') : tensorObj X Y ⟶ tensorObj X Y' :=
  fun _ => biproduct.desc fun p => ((D.mul p.2).obj (X p.1.1)).map (φ p.1.2) ≫ inj X Y' p.2

/-- The tensor product with a morphism on the left: on every summand it is that of the data. -/
def whiskerRight {X X' : D.Glued} (φ : X ⟶ X') (Y : D.Glued) : tensorObj X Y ⟶ tensorObj X' Y :=
  fun _ => biproduct.desc fun p => ((D.mul p.2).map (φ p.1.1)).app (Y p.1.2) ≫ inj X' Y p.2

/-- The associativity constraint: on the summand `(X f ⊠ Y g) ⊠ Z h` it is that of the data. -/
def associator (X Y Z : D.Glued) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) where
  hom := fun m => biproduct.desc fun q =>
    mapBiproductDesc (F := (D.mul q.2).flip.obj (Z q.1.2)) fun p =>
      have r : p.1.1 * (p.1.2 * q.1.2) = m := by rw [← mul_assoc, p.2, q.2]
      ((D.assoc p.2 q.2 rfl r).iso (X p.1.1) (Y p.1.2) (Z q.1.2)).hom ≫
        ((D.mul r).obj (X p.1.1)).map (inj Y Z rfl) ≫ inj X (tensorObj Y Z) r
  inv := fun m => biproduct.desc fun q =>
    mapBiproductDesc (F := (D.mul q.2).obj (X q.1.1)) fun p =>
      have r : q.1.1 * p.1.1 * p.1.2 = m := by rw [mul_assoc, p.2, q.2]
      ((D.assoc rfl r p.2 q.2).iso (X q.1.1) (Y p.1.1) (Z p.1.2)).inv ≫
        ((D.mul r).map (inj X Y rfl)).app (Z p.1.2) ≫ inj (tensorObj X Y) Z r
  hom_inv_id := (D.familyTensor.assocIso X Y Z).hom_inv_id
  inv_hom_id := (D.familyTensor.assocIso X Y Z).inv_hom_id

variable (D)

/-- The unit object: the image of the unit object of `C`, in degree one. -/
def tensorUnit : D.Glued :=
  (single (fun g => (D.component g).carrier) 1).obj D.unitObj

/-- The unit object is isomorphic to its square. -/
def unitSquare : tensorObj (tensorUnit D) (tensorUnit D) ≅ tensorUnit D :=
  have : IsIso (inj (tensorUnit D) (tensorUnit D) (one_mul 1)) :=
    FamilyTensor.isIso_inj_single_left (T := D.familyTensor) D.unitObj (tensorUnit D) 1
  let i : tensorUnit D 1 ≅ D.unitObj := singleSelf (M := fun g => (D.component g).carrier) D.unitObj
  isoSingle ((asIso (inj (tensorUnit D) (tensorUnit D) (one_mul 1))).symm ≪≫
      ((D.mul (one_mul 1)).mapIso i).app _ ≪≫ ((D.mul (one_mul 1)).obj D.unitObj).mapIso i)
    (fun g hg => (isZero_single (M := fun g => (D.component g).carrier) hg _).of_iso
      (Pi.isoApp (D.familyTensor.singleMul D.unitObj D.unitObj) g)) ≪≫
      (single (fun g => (D.component g).carrier) 1).mapIso D.unitMul

/-- The functor `X ↦ 𝟙 ⊗ X`. -/
def unitTensorLeft : D.Glued ⥤ D.Glued where
  obj := tensorObj (tensorUnit D)
  map := whiskerLeft (tensorUnit D)
  map_id := FamilyTensor.whiskerLeft_id (T := D.familyTensor) (tensorUnit D)
  map_comp := FamilyTensor.whiskerLeft_comp (T := D.familyTensor) (tensorUnit D)

/-- The functor `X ↦ X ⊗ 𝟙`. -/
def unitTensorRight : D.Glued ⥤ D.Glued where
  obj X := tensorObj X (tensorUnit D)
  map φ := whiskerRight φ (tensorUnit D)
  map_id X := FamilyTensor.whiskerRight_id (T := D.familyTensor) X (tensorUnit D)
  map_comp φ ψ := FamilyTensor.whiskerRight_comp (T := D.familyTensor) φ ψ (tensorUnit D)

instance full_unitTensorLeft : (unitTensorLeft D).Full :=
  D.familyUnit.fullyFaithfulLeft.full

instance faithful_unitTensorLeft : (unitTensorLeft D).Faithful :=
  D.familyUnit.fullyFaithfulLeft.faithful

instance full_unitTensorRight : (unitTensorRight D).Full :=
  D.familyUnit.fullyFaithfulRight.full

instance faithful_unitTensorRight : (unitTensorRight D).Faithful :=
  D.familyUnit.fullyFaithfulRight.faithful

variable {D}

/-- The left unit constraint `l`, determined by `𝟙 ⊗ l_X = (𝟙 ⊗ (𝟙 ⊗ X) ≅ (𝟙 ⊗ 𝟙) ⊗ X ≅ 𝟙 ⊗ X)`. -/
def leftUnitor (X : D.Glued) : tensorObj (tensorUnit D) X ≅ X :=
  (unitTensorLeft D).preimageIso ((associator (tensorUnit D) (tensorUnit D) X).symm ≪≫
    { hom := whiskerRight (unitSquare D).hom X
      inv := whiskerRight (unitSquare D).inv X
      hom_inv_id := ((D.familyTensor.tensor.mapIso (unitSquare D)).app X).hom_inv_id
      inv_hom_id := ((D.familyTensor.tensor.mapIso (unitSquare D)).app X).inv_hom_id })

/-- The right unit constraint `r`, determined by
`r_X ⊗ 𝟙 = ((X ⊗ 𝟙) ⊗ 𝟙 ≅ X ⊗ (𝟙 ⊗ 𝟙) ≅ X ⊗ 𝟙)`. -/
def rightUnitor (X : D.Glued) : tensorObj X (tensorUnit D) ≅ X :=
  (unitTensorRight D).preimageIso (associator X (tensorUnit D) (tensorUnit D) ≪≫
    { hom := whiskerLeft X (unitSquare D).hom
      inv := whiskerLeft X (unitSquare D).inv
      hom_inv_id := ((D.familyTensor.tensor.obj X).mapIso (unitSquare D)).hom_inv_id
      inv_hom_id := ((D.familyTensor.tensor.obj X).mapIso (unitSquare D)).inv_hom_id })

end Glued

variable [Finite G]

/-- The monoidal structure of the glued category. -/
instance monoidalCategory_glued : MonoidalCategory D.Glued where
  tensorObj := Glued.tensorObj
  whiskerLeft X _ _ φ := Glued.whiskerLeft X φ
  whiskerRight φ Y := Glued.whiskerRight φ Y
  tensorUnit := Glued.tensorUnit D
  associator := Glued.associator
  leftUnitor := Glued.leftUnitor
  rightUnitor := Glued.rightUnitor
  tensorHom_def _ _ := rfl
  id_tensorHom_id := D.familyUnit.total.monoidalCategory.id_tensorHom_id
  tensorHom_comp_tensorHom := D.familyUnit.total.monoidalCategory.tensorHom_comp_tensorHom
  whiskerLeft_id := D.familyUnit.total.monoidalCategory.whiskerLeft_id
  id_whiskerRight := D.familyUnit.total.monoidalCategory.id_whiskerRight
  associator_naturality := D.familyUnit.total.monoidalCategory.associator_naturality
  leftUnitor_naturality := D.familyUnit.total.leftUnitor_naturality
  rightUnitor_naturality := D.familyUnit.total.rightUnitor_naturality
  pentagon := D.familyUnit.total.pentagon
  triangle := D.familyUnit.total.triangle

instance monoidalPreadditive_glued : MonoidalPreadditive D.Glued where
  whiskerLeft_zero {X Y Z} := FamilyTensor.whiskerLeft_zero (T := D.familyTensor) X Y Z
  zero_whiskerRight {X Y Z} := FamilyTensor.zero_whiskerRight (T := D.familyTensor) Y Z X
  whiskerLeft_add {X _ _} f f' := FamilyTensor.whiskerLeft_add (T := D.familyTensor) X f f'
  add_whiskerRight {X _ _} f f' := FamilyTensor.add_whiskerRight (T := D.familyTensor) f f' X

instance monoidalLinear_glued : MonoidalLinear k D.Glued where
  whiskerLeft_smul X _ _ a f := FamilyTensor.whiskerLeft_smul (T := D.familyTensor)
    (fun p x => ((D.product p).functor.isRightExactBilinear.1 x).2.1) X a f
  smul_whiskerRight a _ _ f X := FamilyTensor.smul_whiskerRight (T := D.familyTensor)
    (fun p y => ((D.product p).functor.isRightExactBilinear.2 y).2.1) a f X

end Published5.ExtensionData

end
