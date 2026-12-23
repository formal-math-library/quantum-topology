/-
The tensor product of two components of a central extension as a product of module categories.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GeneratorProduct
import Canon.Lemmas.Published5.CentralComponent
import Canon.Lemmas.Published5.RestrictFirst
import Canon.Lemmas.Published5.TensorNaturality
import Canon.Lemmas.TensorCat.GradedExtension.TensorUniversal

/-!
# The products of the components of a central extension

* `Published5.CentralStructure.componentProduct`: the tensor product of an extension with a central
  structure, as a product of module categories over the braided category.
* `Published5.CentralStructure.componentAssoc`: the associativity isomorphisms of these products.
-/

noncomputable section

namespace Published5.CentralStructure

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  [BraidedCategory C.carrier] {E : GradedExtension C G} (s : CentralStructure E.incl)
  {g h m : G} (p : g * h = m)

instance isEquivalence_toComponentFunctor (E : GradedExtension C G) (g : G) :
    (toComponentFunctor E g).IsEquivalence :=
  inferInstanceAs (𝟭 (E.component g).carrier).IsEquivalence

/-- The tensor product of two components, restricted in the first variable. -/
def restrictedBalanced : TensorCat.BalancedFunctor k C.carrier (moduleComponent E g).revBimod.carrier
    (E.component h).carrier (E.component m).carrier :=
  letI := s.toComponentRightLinear g
  (E.tensorBalanced p).restrictFirst (toComponentFunctor E g) isRightExactLinear_id

/-- The tensor product of two components, with the balancing
`(ι c ⊗ x) ⊗ y ≅ (x ⊗ ι c) ⊗ y ≅ x ⊗ (ι c ⊗ y)`. -/
def centralBalanced : TensorCat.BalancedFunctor k C.carrier (moduleComponent E g).revBimod.carrier
    (moduleComponent E h).revBimod.carrier (moduleComponent E m).revBimod.carrier where
  functor :=
    { obj := fun (x : (E.grading.component g).FullSubcategory) =>
        ObjectProperty.lift _ ((E.grading.component h).ι ⋙ tensorLeft x.obj)
          fun y => p ▸ E.grading.tensor_mem x.property y.property
      map := fun {x x' : (E.grading.component g).FullSubcategory} f =>
        { app := fun (y : (E.grading.component h).FullSubcategory) =>
            ObjectProperty.homMk (f.hom ▷ y.obj)
          naturality := ((E.tensorFunctor p).map f).naturality }
      map_id := (E.tensorFunctor p).map_id
      map_comp := (E.tensorFunctor p).map_comp }
  isRightExactBilinear := (s.restrictedBalanced p).isRightExactBilinear
  balancing (x : (E.grading.component g).FullSubcategory) c
      (y : (E.grading.component h).FullSubcategory) :=
    ObjectProperty.isoMk _
      (whiskerRightIso (s.halfBraiding c x.obj) y.obj ≪≫ α_ x.obj (E.incl.obj c) y.obj)
  balancing_naturality := (s.restrictedBalanced p).balancing_naturality
  pentagon := (s.restrictedBalanced p).pentagon
  triangle := (s.restrictedBalanced p).triangle

theorem isRelativeDeligneProduct_centralBalanced :
    IsRelativeDeligneProduct k (s.centralBalanced p) := by
  let := s.toComponentRightLinear g
  have h : IsRelativeDeligneProduct k (s.restrictedBalanced p) :=
    isRelativeDeligneProduct_restrictFirst (toComponentFunctor E g) _
      (E.isRelativeDeligneProduct_tensorBalanced p)
  exact h

/-- The tensor product of two components commutes with the left action of `C`, by the associator. -/
@[instance_reducible]
def centralLeftLinear (y : (moduleComponent E h).revBimod.carrier) :
    ((s.centralBalanced p).functor.flip.obj y).LeftLinear C.carrier where
  μₗ c (x : (E.grading.component g).FullSubcategory) :=
    ObjectProperty.homMk (α_ (E.incl.obj c) x.obj y.obj).inv
  δₗ c (x : (E.grading.component g).FullSubcategory) :=
    ObjectProperty.homMk (α_ (E.incl.obj c) x.obj y.obj).hom
  μₗ_naturality_left := ((E.tensorComposite p).leftLinear y).μₗ_naturality_left
  μₗ_naturality_right := ((E.tensorComposite p).leftLinear y).μₗ_naturality_right
  μₗ_associativity := ((E.tensorComposite p).leftLinear y).μₗ_associativity
  μₗ_unitality := ((E.tensorComposite p).leftLinear y).μₗ_unitality
  δₗ_naturality_left := ((E.tensorComposite p).leftLinear y).δₗ_naturality_left
  δₗ_naturality_right := ((E.tensorComposite p).leftLinear y).δₗ_naturality_right
  δₗ_associativity := ((E.tensorComposite p).leftLinear y).δₗ_associativity
  δₗ_unitality_inv := ((E.tensorComposite p).leftLinear y).δₗ_unitality_inv
  μₗ_comp_δₗ := ((E.tensorComposite p).leftLinear y).μₗ_comp_δₗ
  δₗ_comp_μₗ := ((E.tensorComposite p).leftLinear y).δₗ_comp_μₗ

attribute [local instance] centralLeftLinear

/-- The left lineator commutes with the balancing. -/
theorem centralBalanced_lineator (a : C.carrier) (x : (moduleComponent E g).revBimod.carrier)
    (b : C.carrier) (y : (moduleComponent E h).revBimod.carrier) :
    ((s.centralBalanced p).balancing (a ⊙ₗ x) b y).hom ≫
        δₗ ((s.centralBalanced p).functor.flip.obj (b ⊙ₗ y)) a x =
      ((s.centralBalanced p).functor.map (BimoduleCategory.middleAssocIso a x b).hom).app y ≫
        δₗ ((s.centralBalanced p).functor.flip.obj y) a (x ⊙ᵣ b) ≫
          a ⊴ₗ ((s.centralBalanced p).balancing x b y).hom := by
  let x' : (E.grading.component g).FullSubcategory := x
  let y' : (E.grading.component h).FullSubcategory := y
  exact ObjectProperty.hom_ext _ (s.halfBraiding_balancing a b x'.obj y'.obj)

/-- The tensor product of two components with its balancing and the left action of `C`. -/
def centralPreComposite :
    @SemisimpleModuleCat.PreComposite k _ C (reverseBraiding C.carrier) (moduleComponent E g)
      (moduleComponent E h) (moduleComponent E m) :=
  @SemisimpleModuleCat.PreComposite.mk k _ C (reverseBraiding C.carrier) (moduleComponent E g)
    (moduleComponent E h) (moduleComponent E m) (s.centralBalanced p) (s.centralLeftLinear p)
    (E.tensorComposite p).isBimoduleBalanced.1 (s.centralBalanced_lineator p)

/-- The tensor product of an extension, as a product of module categories over `C`. -/
def moduleProduct : @SemisimpleModuleCat.Product k _ C (reverseBraiding C.carrier)
    (moduleComponent E g) (moduleComponent E h) (moduleComponent E m) :=
  @FurtherTheory.PicardClosure.productOfPreComposite k _ C (reverseBraiding C.carrier)
    (moduleComponent E g) (moduleComponent E h) (moduleComponent E m) (s.centralPreComposite p)
    (s.isRelativeDeligneProduct_centralBalanced p)

/-- The tensor product of two components commutes with the right action of `C`, by the
half-braiding. -/
@[instance_reducible]
def centralRightLinear (x : (moduleComponent E g).revBimod.carrier) :
    ((s.centralBalanced p).functor.obj x).RightLinear C.carrier where
  μᵣ (y : (E.grading.component h).FullSubcategory) c :=
    ObjectProperty.homMk ((α_ (E.incl.obj c) x.obj y.obj).inv ≫
      (s.halfBraiding c x.obj).hom ▷ y.obj ≫ (α_ x.obj (E.incl.obj c) y.obj).hom)
  δᵣ (y : (E.grading.component h).FullSubcategory) c :=
    ObjectProperty.homMk (((α_ x.obj (E.incl.obj c) y.obj).inv ≫
      (s.halfBraiding c x.obj).inv ▷ y.obj) ≫ (α_ (E.incl.obj c) x.obj y.obj).hom)
  μᵣ_naturality_left := ((s.moduleProduct p).1.rightLinear x).μᵣ_naturality_left
  μᵣ_naturality_right := ((s.moduleProduct p).1.rightLinear x).μᵣ_naturality_right
  μᵣ_associativity := ((s.moduleProduct p).1.rightLinear x).μᵣ_associativity
  μᵣ_unitality := ((s.moduleProduct p).1.rightLinear x).μᵣ_unitality
  δᵣ_naturality_left := ((s.moduleProduct p).1.rightLinear x).δᵣ_naturality_left
  δᵣ_naturality_right := ((s.moduleProduct p).1.rightLinear x).δᵣ_naturality_right
  δᵣ_associativity := ((s.moduleProduct p).1.rightLinear x).δᵣ_associativity
  δᵣ_unitality_inv := ((s.moduleProduct p).1.rightLinear x).δᵣ_unitality_inv
  μᵣ_comp_δᵣ := ((s.moduleProduct p).1.rightLinear x).μᵣ_comp_δᵣ
  δᵣ_comp_μᵣ := ((s.moduleProduct p).1.rightLinear x).δᵣ_comp_μᵣ

/-- The tensor product of an extension, as a product of the bimodule categories of its components. -/
def componentProduct : FinBimodCat.Composite (moduleComponent E g).revBimod
    (moduleComponent E h).revBimod (moduleComponent E m).revBimod where
  functor := s.centralBalanced p
  isRelativeDeligneProduct := s.isRelativeDeligneProduct_centralBalanced p
  leftLinear := s.centralLeftLinear p
  rightLinear := s.centralRightLinear p
  isBimoduleBalanced := (s.moduleProduct p).1.isBimoduleBalanced

variable {f a b : G} (p₁ : f * g = a) (p₂ : a * h = m) (p₃ : g * h = b) (p₄ : f * b = m)

/-- The associator of an extension, as associativity isomorphism of the products of its
components. -/
def componentAssoc : BimodClass.AssocIso (s.componentProduct p₁) (s.componentProduct p₂)
    (s.componentProduct p₃) (s.componentProduct p₄) where
  iso (x : (E.grading.component f).FullSubcategory) (y : (E.grading.component g).FullSubcategory)
      (z : (E.grading.component h).FullSubcategory) :=
    ObjectProperty.isoMk _ (α_ x.obj y.obj z.obj)
  iso_naturality {_ _ : (E.grading.component f).FullSubcategory}
      {_ _ : (E.grading.component g).FullSubcategory}
      {_ _ : (E.grading.component h).FullSubcategory} u v w :=
    ObjectProperty.hom_ext _ (associator_naturality_whisker u.hom v.hom w.hom)
  iso_balancing_left (x : (E.grading.component f).FullSubcategory) c
      (y : (E.grading.component g).FullSubcategory) (z : (E.grading.component h).FullSubcategory) :=
    ObjectProperty.hom_ext _ (s.halfBraiding_assoc_first c x.obj y.obj z.obj)
  iso_balancing_right (x : (E.grading.component f).FullSubcategory)
      (y : (E.grading.component g).FullSubcategory) c
      (z : (E.grading.component h).FullSubcategory) :=
    ObjectProperty.hom_ext _ (s.halfBraiding_assoc_middle c x.obj y.obj z.obj)
  iso_left c (x : (E.grading.component f).FullSubcategory)
      (y : (E.grading.component g).FullSubcategory) (z : (E.grading.component h).FullSubcategory) :=
    ObjectProperty.hom_ext _ (pentagon (E.incl.obj c) x.obj y.obj z.obj)
  iso_right (x : (E.grading.component f).FullSubcategory)
      (y : (E.grading.component g).FullSubcategory) (z : (E.grading.component h).FullSubcategory)
      c :=
    ObjectProperty.hom_ext _ (s.halfBraiding_assoc_last c x.obj y.obj z.obj)

end Published5.CentralStructure

end
