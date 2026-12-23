/-
The diagrams of coloured ribbon graphs modulo isotopy as a braided monoidal category.
-/
import Canon.RibbonDiagram.Basic
import Canon.Lemmas.ModifiedTrace.TwistedDuality

/-!
# The category of coloured ribbon graphs

The rows of signed colours and the diagrams of `C`-coloured ribbon graphs modulo isotopy form a
category `RibbonDiagramB.Row C`: the category of `C`-coloured ribbon graphs of Reshetikhin and
Turaev, presented by generators and relations.  The moves of `RibbonDiagramB.IsotopicB` make it a
braided monoidal category in which the full twists form a twist, and the rows `(V, +)` and
`(V, -)` are dual to each other.  Every identity between morphisms of a braided monoidal category
with a twist and duals therefore gives an isotopy of diagrams (`RibbonDiagramB.Row.isotopic`).

## Main definitions

* `RibbonDiagramB.Row C`: the rows of signed colours, with the category structure whose morphisms
  are the diagrams modulo isotopy.
* `RibbonDiagramB.Row.mk`: the class of a diagram.
* `RibbonDiagramB.Row.twist`: the full twists, an automorphism of the identity functor, and
  `RibbonDiagramB.Row.isTwist`: it satisfies the balancing axiom.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The rows of signed colours, as the objects of the category of `C`-coloured ribbon graphs. -/
def Row : Type u := FreeMonoidalCategory (C × Bool)

variable {C}

/-- Isotopy of the diagrams between two rows, as a setoid. -/
def isotopicSetoid (X Y : FreeMonoidalCategory (C × Bool)) : Setoid (RibbonDiagramB C X Y) :=
  ⟨IsotopicB, IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- The diagrams between two rows modulo isotopy. -/
def Class (X Y : FreeMonoidalCategory (C × Bool)) : Type (max u v) :=
  Quotient (isotopicSetoid (C := C) X Y)

namespace Class

variable {X Y Z X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}

/-- The class of a diagram. -/
def mk (f : RibbonDiagramB C X Y) : Class (C := C) X Y := Quotient.mk (isotopicSetoid X Y) f

theorem sound {f g : RibbonDiagramB C X Y} (h : IsotopicB f g) : mk f = mk g :=
  Quotient.sound (s := isotopicSetoid X Y) h

theorem exact {f g : RibbonDiagramB C X Y} (h : mk f = mk g) : IsotopicB f g :=
  Quotient.exact (s := isotopicSetoid X Y) h

theorem mk_surjective : Function.Surjective (mk : RibbonDiagramB C X Y → Class X Y) :=
  Quotient.mk_surjective

/-- Composition of classes of diagrams. -/
def comp : Class (C := C) X Y → Class (C := C) Y Z → Class (C := C) X Z :=
  Quotient.map₂ (sa := isotopicSetoid X Y) (sb := isotopicSetoid Y Z) (sc := isotopicSetoid X Z)
    RibbonDiagramB.comp fun _ _ h _ _ h' => IsotopicB.comp h h'

/-- Juxtaposition of classes of diagrams. -/
def tensor : Class (C := C) X₁ Y₁ → Class (C := C) X₂ Y₂ →
    Class (C := C) (X₁.tensor X₂) (Y₁.tensor Y₂) :=
  Quotient.map₂ (sa := isotopicSetoid X₁ Y₁) (sb := isotopicSetoid X₂ Y₂)
    (sc := isotopicSetoid (X₁.tensor X₂) (Y₁.tensor Y₂))
    RibbonDiagramB.tensor fun _ _ h _ _ h' => IsotopicB.tensor h h'

theorem comp_mk (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C Y Z) :
    comp (mk f) (mk g) = mk (f.comp g) := rfl

theorem tensor_mk (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    tensor (mk f) (mk g) = mk (f.tensor g) := rfl

end Class

namespace Row

/-- The category of `C`-coloured ribbon graphs: the morphisms between two rows are the diagrams
modulo isotopy. -/
instance category : Category.{max u v} (Row C) where
  Hom X Y := Class (C := C) X Y
  id X := Class.mk (RibbonDiagramB.id X)
  comp := Class.comp
  id_comp := by
    rintro X Y f
    obtain ⟨f, rfl⟩ := Class.mk_surjective f
    exact Class.sound (IsotopicB.id_comp f)
  comp_id := by
    rintro X Y f
    obtain ⟨f, rfl⟩ := Class.mk_surjective f
    exact Class.sound (IsotopicB.comp_id f)
  assoc := by
    rintro W X Y Z f g h
    obtain ⟨f, rfl⟩ := Class.mk_surjective f
    obtain ⟨g, rfl⟩ := Class.mk_surjective g
    obtain ⟨h, rfl⟩ := Class.mk_surjective h
    exact Class.sound (IsotopicB.assoc f g h)

/-- The class of a diagram, a morphism of the category of ribbon graphs. -/
def mk {X Y : Row C} (f : RibbonDiagramB C X Y) : X ⟶ Y := Class.mk f

theorem mk_surjective {X Y : Row C} :
    Function.Surjective (mk : RibbonDiagramB C X Y → (X ⟶ Y)) :=
  Class.mk_surjective

theorem sound {X Y : Row C} {f g : RibbonDiagramB C X Y} (h : IsotopicB f g) : mk f = mk g :=
  Class.sound h

/-- An equality of classes is an isotopy of diagrams. -/
theorem isotopic {X Y : Row C} {f g : RibbonDiagramB C X Y} (h : mk f = mk g) : IsotopicB f g :=
  Class.exact h

theorem mk_comp {X Y Z : Row C} (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C Y Z) :
    mk (f.comp g) = mk f ≫ mk g := rfl

theorem mk_id (X : Row C) : mk (RibbonDiagramB.id X) = 𝟙 X := rfl

/-- The class of a rebracketing of rows. -/
def ofStruct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    @Quiver.Hom (Row C) _ X Y :=
  Class.mk (RibbonDiagramB.struct s)

theorem ofStruct_id (X : FreeMonoidalCategory (C × Bool)) :
    ofStruct (C := C) (𝟙 X) = @CategoryStruct.id (Row C) _ X :=
  Class.sound (IsotopicB.struct_id X)

theorem ofStruct_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) (s' : Y ⟶ Z) :
    ofStruct (C := C) (s ≫ s') = ofStruct s ≫ ofStruct s' :=
  Class.sound (IsotopicB.struct_comp s s')

/-- A rebracketing of rows, as an isomorphism of the category of ribbon graphs. -/
def structIso {X Y : FreeMonoidalCategory (C × Bool)} (s : X ≅ Y) :
    @Iso (Row C) _ X Y where
  hom := ofStruct s.hom
  inv := ofStruct s.inv
  hom_inv_id := by rw [← ofStruct_comp, s.hom_inv_id, ofStruct_id]
  inv_hom_id := by rw [← ofStruct_comp, s.inv_hom_id, ofStruct_id]

instance monoidalCategoryStruct : MonoidalCategoryStruct (Row C) where
  tensorObj X Y := FreeMonoidalCategory.tensor X Y
  tensorHom f g := Class.tensor f g
  whiskerLeft X _ _ f := Class.tensor (Class.mk (RibbonDiagramB.id X)) f
  whiskerRight f Y := Class.tensor f (Class.mk (RibbonDiagramB.id Y))
  tensorUnit := FreeMonoidalCategory.unit
  associator X Y Z := structIso (@MonoidalCategoryStruct.associator
    (FreeMonoidalCategory (C × Bool)) _ _ X Y Z)
  leftUnitor X := structIso (@MonoidalCategoryStruct.leftUnitor
    (FreeMonoidalCategory (C × Bool)) _ _ X)
  rightUnitor X := structIso (@MonoidalCategoryStruct.rightUnitor
    (FreeMonoidalCategory (C × Bool)) _ _ X)

theorem mk_tensor {X₁ Y₁ X₂ Y₂ : Row C} (f : RibbonDiagramB C X₁ Y₁)
    (g : RibbonDiagramB C X₂ Y₂) : mk (f.tensor g) = mk f ⊗ₘ mk g := rfl

theorem ofStruct_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (s : X₁ ⟶ Y₁)
    (s' : X₂ ⟶ Y₂) :
    ofStruct (C := C) (s ⊗ₘ s') =
      @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (ofStruct s) (ofStruct s') :=
  Class.sound (IsotopicB.struct_tensor s s')

theorem ofStruct_whiskerRight {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (Z : FreeMonoidalCategory (C × Bool)) :
    ofStruct (C := C) (s ▷ Z) =
      @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (ofStruct s)
        (@CategoryStruct.id (Row C) _ Z) := by
  rw [← tensorHom_id, ofStruct_tensor, ofStruct_id]

theorem ofStruct_whiskerLeft (Z : FreeMonoidalCategory (C × Bool))
    {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    ofStruct (C := C) (Z ◁ s) =
      @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (@CategoryStruct.id (Row C) _ Z)
        (ofStruct s) := by
  rw [← id_tensorHom, ofStruct_tensor, ofStruct_id]

theorem ofStruct_pentagon (W X Y Z : FreeMonoidalCategory (C × Bool)) :
    @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (ofStruct (α_ W X Y).hom)
          (@CategoryStruct.id (Row C) _ Z) ≫
        ofStruct (α_ W (X ⊗ Y) Z).hom ≫
          @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (@CategoryStruct.id (Row C) _ W)
            (ofStruct (α_ X Y Z).hom) =
      ofStruct (C := C) (α_ (W ⊗ X) Y Z).hom ≫ ofStruct (α_ W X (Y ⊗ Z)).hom := by
  have h := congrArg (ofStruct (C := C)) (MonoidalCategory.pentagon W X Y Z)
  rw [ofStruct_comp, ofStruct_comp, ofStruct_comp, ofStruct_whiskerRight,
    ofStruct_whiskerLeft] at h
  exact h

theorem ofStruct_triangle (X Y : FreeMonoidalCategory (C × Bool)) :
    ofStruct (C := C) (α_ X (𝟙_ _) Y).hom ≫
        @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (@CategoryStruct.id (Row C) _ X)
          (ofStruct (λ_ Y).hom) =
      @MonoidalCategoryStruct.tensorHom (Row C) _ _ _ _ _ _ (ofStruct (ρ_ X).hom)
        (@CategoryStruct.id (Row C) _ Y) := by
  have h := congrArg (ofStruct (C := C)) (MonoidalCategory.triangle X Y)
  rw [ofStruct_comp, ofStruct_whiskerRight, ofStruct_whiskerLeft] at h
  exact h

/-- The category of `C`-coloured ribbon graphs is monoidal: the tensor product is the
juxtaposition of rows and of diagrams. -/
instance monoidalCategory : MonoidalCategory (Row C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => Class.sound (IsotopicB.tensor_id X Y))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := by
      rintro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂
      obtain ⟨f₁, rfl⟩ := Class.mk_surjective f₁
      obtain ⟨f₂, rfl⟩ := Class.mk_surjective f₂
      obtain ⟨g₁, rfl⟩ := Class.mk_surjective g₁
      obtain ⟨g₂, rfl⟩ := Class.mk_surjective g₂
      exact Class.sound (IsotopicB.tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := by
      rintro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      obtain ⟨f₁, rfl⟩ := Class.mk_surjective f₁
      obtain ⟨f₂, rfl⟩ := Class.mk_surjective f₂
      obtain ⟨f₃, rfl⟩ := Class.mk_surjective f₃
      exact Class.sound (IsotopicB.alpha_naturality f₁ f₂ f₃))
    (leftUnitor_naturality := by
      rintro X Y f
      obtain ⟨f, rfl⟩ := Class.mk_surjective f
      exact Class.sound (IsotopicB.lambda_naturality f))
    (rightUnitor_naturality := by
      rintro X Y f
      obtain ⟨f, rfl⟩ := Class.mk_surjective f
      exact Class.sound (IsotopicB.rho_naturality f))
    (pentagon := fun W X Y Z => ofStruct_pentagon W X Y Z)
    (triangle := fun X Y => ofStruct_triangle X Y)

/-- The category of `C`-coloured ribbon graphs is braided: the braiding is the positive
crossing. -/
instance braidedCategory : BraidedCategory (Row C) where
  braiding X Y :=
    { hom := mk (RibbonDiagramB.crossing X Y)
      inv := mk (RibbonDiagramB.crossingInv X Y)
      hom_inv_id := Class.sound (IsotopicB.crossing_crossingInv X Y)
      inv_hom_id := Class.sound (IsotopicB.crossingInv_crossing X Y) }
  braiding_naturality_right X Y Z f := by
    obtain ⟨f, rfl⟩ := Class.mk_surjective f
    exact Class.sound (IsotopicB.crossing_naturality (RibbonDiagramB.id X) f)
  braiding_naturality_left f Z := by
    obtain ⟨f, rfl⟩ := Class.mk_surjective f
    exact Class.sound (IsotopicB.crossing_naturality f (RibbonDiagramB.id Z))
  hexagon_forward X Y Z := Class.sound (IsotopicB.hexagon_forward X Y Z)
  hexagon_reverse X Y Z := Class.sound (IsotopicB.hexagon_reverse X Y Z)

/-- The full twists of the rows, an automorphism of the identity functor of the category of
ribbon graphs. -/
def twist : 𝟭 (Row C) ≅ 𝟭 (Row C) :=
  NatIso.ofComponents
    (fun X =>
      { hom := mk (RibbonDiagramB.twist X)
        inv := mk (RibbonDiagramB.twistInv X)
        hom_inv_id := Class.sound (IsotopicB.twist_twistInv X)
        inv_hom_id := Class.sound (IsotopicB.twistInv_twist X) })
    (by
      rintro X Y f
      obtain ⟨f, rfl⟩ := Class.mk_surjective f
      exact Class.sound (IsotopicB.twist_naturality f))

/-- The full twists satisfy the balancing axiom. -/
theorem isTwist : TensorCat.IsTwist (twist (C := C)) := fun X Y =>
  Class.sound (IsotopicB.twist_tensor X Y)

/-- The row `(V, +)`. -/
abbrev pos (V : C) : Row C := FreeMonoidalCategory.of (V, true)

/-- The row `(V, -)`. -/
abbrev neg (V : C) : Row C := FreeMonoidalCategory.of (V, false)

/-- The rows `(V, +)` and `(V, -)` are dual to each other in the category of ribbon graphs, by
the cup and the cap. -/
instance exactPairing (V : C) : ExactPairing (pos V) (neg V) where
  coevaluation' := mk (RibbonDiagramB.cup V)
  evaluation' := mk (RibbonDiagramB.cap V)
  coevaluation_evaluation' :=
    (Class.sound (IsotopicB.cap_cup V)).trans (ofStruct_comp _ _)
  evaluation_coevaluation' :=
    (Class.sound (IsotopicB.cup_cap V)).trans (ofStruct_comp _ _)

/-- The full twist slides round the cup. -/
theorem coevaluation_comp_twist (V : C) :
    η_ (pos V) (neg V) ≫ twist.hom.app (pos V) ▷ neg V =
      η_ (pos V) (neg V) ≫ pos V ◁ twist.hom.app (neg V) :=
  Class.sound (IsotopicB.twist_cup V)

/-- The cup is fixed by the double crossing followed by the full twists of its two ends. -/
theorem coevaluation_comp_monodromy_comp_twist (V : C) :
    η_ (pos V) (neg V) ≫ Pivotal.monodromy (pos V) (neg V) ≫
        (twist.hom.app (pos V) ⊗ₘ twist.hom.app (neg V)) =
      η_ (pos V) (neg V) := by
  have h := (twist (C := C)).hom.naturality (η_ (pos V) (neg V))
  simp only [Functor.id_obj, Functor.id_map] at h
  rw [ModifiedTrace.twist_app_tensorUnit isTwist, Category.id_comp, isTwist (pos V) (neg V)] at h
  simpa [Pivotal.monodromy] using h

end Row

end RibbonDiagramB
