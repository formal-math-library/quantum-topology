/-
The ribbon category of linked objects of a ribbon category.
-/
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Linked objects of a ribbon category

Let some pairs of objects of a ribbon category be linked, by links of some kind, and let a relation
between morphisms along links be compatible with composition, tensor products, duals, braidings and
twists.  Then the linked pairs are the objects of a ribbon category, whose morphisms are the related
pairs of morphisms.  The two objects of a pair are the values of two ribbon functors.

## Main definitions

* `RefinedNotions.Linking θ`: links between objects and the relation between morphisms.
* `RefinedNotions.Linking.Pair L`: the category of linked pairs.
* `RefinedNotions.Linking.fst L`, `RefinedNotions.Linking.snd L`: the two functors.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Links between objects of a ribbon category and a relation between the morphisms along links. -/
structure Linking (θ : 𝟭 C ≅ 𝟭 C) where
  /-- The links between two objects. -/
  Link : C → C → Type w
  /-- The relation between morphisms. -/
  Rel : ∀ {V V' W W' : C}, Link V V' → Link W W' → (V ⟶ W) → (V' ⟶ W') → Prop
  id : ∀ {V V' : C} (d : Link V V'), Rel d d (𝟙 V) (𝟙 V')
  comp : ∀ {V V' W W' X X' : C} {d : Link V V'} {e : Link W W'} {k : Link X X'} {f : V ⟶ W}
    {f' : V' ⟶ W'} {g : W ⟶ X} {g' : W' ⟶ X'}, Rel d e f f' → Rel e k g g' →
      Rel d k (f ≫ g) (f' ≫ g')
  /-- The link of the unit. -/
  unit : Link (𝟙_ C) (𝟙_ C)
  /-- The tensor product of links. -/
  tensor : ∀ {V V' W W' : C}, Link V V' → Link W W' → Link (V ⊗ W) (V' ⊗ W')
  tensorHom : ∀ {V V' W W' X X' Y Y' : C} {d : Link V V'} {e : Link W W'} {k : Link X X'}
    {l : Link Y Y'} {f : V ⟶ W} {f' : V' ⟶ W'} {g : X ⟶ Y} {g' : X' ⟶ Y'}, Rel d e f f' →
      Rel k l g g' → Rel (tensor d k) (tensor e l) (f ⊗ₘ g) (f' ⊗ₘ g')
  associator : ∀ {V V' W W' X X' : C} (d : Link V V') (e : Link W W') (k : Link X X'),
    Rel (tensor (tensor d e) k) (tensor d (tensor e k)) (α_ V W X).hom (α_ V' W' X').hom ∧
      Rel (tensor d (tensor e k)) (tensor (tensor d e) k) (α_ V W X).inv (α_ V' W' X').inv
  leftUnitor : ∀ {V V' : C} (d : Link V V'), Rel (tensor unit d) d (λ_ V).hom (λ_ V').hom ∧
    Rel d (tensor unit d) (λ_ V).inv (λ_ V').inv
  rightUnitor : ∀ {V V' : C} (d : Link V V'), Rel (tensor d unit) d (ρ_ V).hom (ρ_ V').hom ∧
    Rel d (tensor d unit) (ρ_ V).inv (ρ_ V').inv
  braiding : ∀ {V V' W W' : C} (d : Link V V') (e : Link W W'),
    Rel (tensor d e) (tensor e d) (β_ V W).hom (β_ V' W').hom ∧
      Rel (tensor e d) (tensor d e) (β_ V W).inv (β_ V' W').inv
  /-- The link of the dual objects. -/
  dual : ∀ {V V' : C}, Link V V' → Link Vᘁ V'ᘁ
  evaluation : ∀ {V V' : C} (d : Link V V'), Rel (tensor (dual d) d) unit (ε_ V Vᘁ) (ε_ V' V'ᘁ)
  coevaluation : ∀ {V V' : C} (d : Link V V'), Rel unit (tensor d (dual d)) (η_ V Vᘁ) (η_ V' V'ᘁ)
  twist : ∀ {V V' : C} (d : Link V V'), Rel d d (θ.hom.app V) (θ.hom.app V') ∧
    Rel d d (θ.inv.app V) (θ.inv.app V')

namespace Linking

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- A linked pair of objects. -/
structure Pair (L : Linking.{w} θ) where
  /-- The first object. -/
  left : C
  /-- The second object. -/
  right : C
  /-- The link. -/
  link : L.Link left right

variable {L : Linking.{w} θ}

/-- A related pair of morphisms. -/
@[ext]
structure Pair.Hom (X Y : L.Pair) where
  /-- The morphism of the first objects. -/
  left : X.left ⟶ Y.left
  /-- The morphism of the second objects. -/
  right : X.right ⟶ Y.right
  rel : L.Rel X.link Y.link left right

instance : Category L.Pair where
  Hom X Y := Pair.Hom X Y
  id X := ⟨𝟙 _, 𝟙 _, L.id X.link⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right, L.comp f.rel g.rel⟩
  id_comp _ := Pair.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Pair.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Pair.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

theorem Pair.hom_ext {X Y : L.Pair} {f g : X ⟶ Y} (h : f.left = g.left) (h' : f.right = g.right) :
    f = g :=
  Pair.Hom.ext h h'

/-- An isomorphism of linked pairs. -/
def Pair.isoMk {X Y : L.Pair} (e : X.left ≅ Y.left) (e' : X.right ≅ Y.right)
    (h : L.Rel X.link Y.link e.hom e'.hom ∧ L.Rel Y.link X.link e.inv e'.inv) : X ≅ Y where
  hom := ⟨e.hom, e'.hom, h.1⟩
  inv := ⟨e.inv, e'.inv, h.2⟩
  hom_inv_id := Pair.hom_ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Pair.hom_ext e.inv_hom_id e'.inv_hom_id

/-- The tensor product of linked pairs. -/
def Pair.tensorObj (X Y : L.Pair) : L.Pair :=
  ⟨X.left ⊗ Y.left, X.right ⊗ Y.right, L.tensor X.link Y.link⟩

instance : MonoidalCategory L.Pair where
  tensorObj := Pair.tensorObj
  tensorUnit := ⟨𝟙_ C, 𝟙_ C, L.unit⟩
  tensorHom f g := ⟨f.left ⊗ₘ g.left, f.right ⊗ₘ g.right, L.tensorHom f.rel g.rel⟩
  whiskerLeft X _ _ f := ⟨X.left ◁ f.left, X.right ◁ f.right, by
    rw [← id_tensorHom, ← id_tensorHom]
    exact L.tensorHom (L.id X.link) f.rel⟩
  whiskerRight f X := ⟨f.left ▷ X.left, f.right ▷ X.right, by
    rw [← tensorHom_id, ← tensorHom_id]
    exact L.tensorHom f.rel (L.id X.link)⟩
  associator X Y Z := Pair.isoMk (α_ _ _ _) (α_ _ _ _) (L.associator X.link Y.link Z.link)
  leftUnitor X := Pair.isoMk (λ_ _) (λ_ _) (L.leftUnitor X.link)
  rightUnitor X := Pair.isoMk (ρ_ _) (ρ_ _) (L.rightUnitor X.link)
  tensorHom_def f g := Pair.hom_ext (MonoidalCategory.tensorHom_def _ _)
    (MonoidalCategory.tensorHom_def _ _)
  id_tensorHom_id X Y := Pair.hom_ext (MonoidalCategory.id_tensorHom_id _ _)
    (MonoidalCategory.id_tensorHom_id _ _)
  tensorHom_comp_tensorHom f g h k := Pair.hom_ext
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := Pair.hom_ext (MonoidalCategory.whiskerLeft_id _ _)
    (MonoidalCategory.whiskerLeft_id _ _)
  id_whiskerRight X Y := Pair.hom_ext (MonoidalCategory.id_whiskerRight _ _)
    (MonoidalCategory.id_whiskerRight _ _)
  associator_naturality f g h := Pair.hom_ext (MonoidalCategory.associator_naturality _ _ _)
    (MonoidalCategory.associator_naturality _ _ _)
  leftUnitor_naturality f := Pair.hom_ext (MonoidalCategory.leftUnitor_naturality _)
    (MonoidalCategory.leftUnitor_naturality _)
  rightUnitor_naturality f := Pair.hom_ext (MonoidalCategory.rightUnitor_naturality _)
    (MonoidalCategory.rightUnitor_naturality _)
  pentagon W X Y Z := Pair.hom_ext (MonoidalCategory.pentagon _ _ _ _)
    (MonoidalCategory.pentagon _ _ _ _)
  triangle X Y := Pair.hom_ext (MonoidalCategory.triangle _ _) (MonoidalCategory.triangle _ _)

instance : BraidedCategory L.Pair where
  braiding X Y := Pair.isoMk (β_ _ _) (β_ _ _) (L.braiding X.link Y.link)
  braiding_naturality_right _ _ _ _ := Pair.hom_ext
    (BraidedCategory.braiding_naturality_right _ _) (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ := Pair.hom_ext
    (BraidedCategory.braiding_naturality_left _ _) (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := Pair.hom_ext (BraidedCategory.hexagon_forward _ _ _)
    (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := Pair.hom_ext (BraidedCategory.hexagon_reverse _ _ _)
    (BraidedCategory.hexagon_reverse _ _ _)

instance : RightRigidCategory L.Pair where
  rightDual X :=
    { rightDual := ⟨X.leftᘁ, X.rightᘁ, L.dual X.link⟩
      exact :=
        { coevaluation' := ⟨η_ _ _, η_ _ _, L.coevaluation X.link⟩
          evaluation' := ⟨ε_ _ _, ε_ _ _, L.evaluation X.link⟩
          coevaluation_evaluation' := Pair.hom_ext (ExactPairing.coevaluation_evaluation _ _)
            (ExactPairing.coevaluation_evaluation _ _)
          evaluation_coevaluation' := Pair.hom_ext (ExactPairing.evaluation_coevaluation _ _)
            (ExactPairing.evaluation_coevaluation _ _) } }

variable (L)

/-- The twist of the linked pairs. -/
def pairTwist : 𝟭 L.Pair ≅ 𝟭 L.Pair :=
  NatIso.ofComponents (fun X => Pair.isoMk (θ.app X.left) (θ.app X.right) (L.twist X.link))
    fun f => Pair.hom_ext (θ.hom.naturality f.left) (θ.hom.naturality f.right)

/-- The first object of a linked pair. -/
def fst : L.Pair ⥤ C where
  obj X := X.left
  map f := f.left

/-- The second object of a linked pair. -/
def snd : L.Pair ⥤ C where
  obj X := X.right
  map f := f.right

instance : (fst L).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ X.left Y.left Z.left).hom =
          (α_ X.left Y.left Z.left).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.left).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ X.left).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.left).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.left).hom
        simp }

instance : (snd L).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ X.right Y.right Z.right).hom =
          (α_ X.right Y.right Z.right).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.right).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ X.right).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.right).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.right).hom
        simp }

instance : (fst L).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

instance : (snd L).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The twist of the linked pairs is a ribbon structure. -/
theorem isRibbon_pairTwist (hθ : TensorCat.IsRibbon θ) : TensorCat.IsRibbon L.pairTwist :=
  ⟨fun _ _ => Pair.hom_ext (hθ.1 _ _) (hθ.1 _ _), fun X => Pair.hom_ext (hθ.2 X.left)
    (hθ.2 X.right)⟩

end Linking

end RefinedNotions
