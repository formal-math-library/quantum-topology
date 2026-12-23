/-
The category of functors between two monoidal categories that commute with the actions of the
Drinfeld centre of the first.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Functors over the Drinfeld centre

Let `C` and `D` be linear monoidal categories and `P : Z(D) ⥤ Z(C)` a monoidal functor between
their Drinfeld centres. The centre of `D` acts on `D` through the forgetful functor and on `C`
through `P`. The category `TensorCat.ModFunctor k P` has as objects the linear functors
`G : D ⥤ C` with natural isomorphisms `P Z ⊗ G x ≅ G (Z ⊗ x)`, compatible with tensor products
and the unit, and as morphisms the natural transformations that commute with these.

* `TensorCat.ModFunctor.value P`: the composite `Z(D) ⥤ C` of `P` with the forgetful functor;
* `TensorCat.ModFunctor.swap P Z c`: the half-braiding `P Z ⊗ c ≅ c ⊗ P Z` of a value;
* `TensorCat.ModFunctor`: the category, with its linear structure.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DrinfeldCenter Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace ModFunctor

/-- The object of `C` underlying the value of a functor between centres. -/
def value (P : DrinfeldCenter D ⥤ DrinfeldCenter C) : DrinfeldCenter D ⥤ C :=
  P ⋙ forget C

/-- The values of a monoidal functor form a monoidal functor. -/
instance (P : DrinfeldCenter D ⥤ DrinfeldCenter C) [P.Monoidal] : (value P).Monoidal :=
  inferInstanceAs (P ⋙ forget C).Monoidal

variable (P : DrinfeldCenter D ⥤ DrinfeldCenter C)

/-- The half-braiding of the value of a functor between centres. -/
def swap (Z : DrinfeldCenter D) (c : C) : (value P).obj Z ⊗ c ≅ c ⊗ (value P).obj Z :=
  halfBraiding (P.obj Z) c

/-- The exchange with a central value is natural in the central object. -/
@[reassoc]
theorem swap_naturality_left {Z Z' : DrinfeldCenter D} (f : Z ⟶ Z') (c : C) :
    (value P).map f ▷ c ≫ (swap P Z' c).hom = (swap P Z c).hom ≫ c ◁ (value P).map f :=
  halfBraiding_comm (P.map f) c

/-- The exchange with a central value is natural in the object exchanged. -/
@[reassoc]
theorem swap_naturality_right (Z : DrinfeldCenter D) {c c' : C} (f : c ⟶ c') :
    (value P).obj Z ◁ f ≫ (swap P Z c').hom = (swap P Z c).hom ≫ f ▷ (value P).obj Z :=
  halfBraiding_naturality (P.obj Z) f

/-- The exchange with a tensor product is made of the two exchanges. -/
theorem swap_tensor_right (Z : DrinfeldCenter D) (c c' : C) :
    (swap P Z (c ⊗ c')).hom = (α_ _ _ _).inv ≫ (swap P Z c).hom ▷ c' ≫ (α_ _ _ _).hom ≫
      c ◁ (swap P Z c').hom ≫ (α_ _ _ _).inv :=
  halfBraiding_tensor (P.obj Z) c c'

/-- The half-braiding of a value at the unit object is given by the unitors. -/
theorem swap_unit_right (Z : DrinfeldCenter D) :
    (swap P Z (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv := by
  have h := congrArg (forget C).map (braiding_tensorUnit_right (P.obj Z))
  rw [Functor.map_comp, forget_map_rightUnitor_hom, forget_map_leftUnitor_inv,
    forget_map_braiding_hom] at h
  exact h

/-- The tensor comparison of the values is that of `P`. -/
theorem μ_value [P.Monoidal] (Z Z' : DrinfeldCenter D) :
    μ (value P) Z Z' = (forget C).map (μ P Z Z') := by
  change 𝟙 _ ≫ (forget C).map (μ P Z Z') = _
  exact Category.id_comp _

/-- The unit comparison of the values is that of `P`. -/
theorem ε_value [P.Monoidal] : ε (value P) = (forget C).map (ε P) := by
  change 𝟙 _ ≫ (forget C).map (ε P) = _
  exact Category.id_comp _

/-- The half-braiding of the value at a tensor product, carried to the tensor product of the
values. -/
theorem swap_tensor_left [P.Monoidal] (Z Z' : DrinfeldCenter D) (c : C) :
    μ (value P) Z Z' ▷ c ≫ (swap P (Z ⊗ Z') c).hom =
      (α_ _ _ _).hom ≫ (value P).obj Z ◁ (swap P Z' c).hom ≫ (α_ _ _ _).inv ≫
        (swap P Z c).hom ▷ (value P).obj Z' ≫ (α_ _ _ _).hom ≫ c ◁ μ (value P) Z Z' := by
  have h := halfBraiding_comm (μ P Z Z') c
  rw [halfBraiding_tensorObj] at h
  rw [μ_value]
  refine h.trans ?_
  simp only [swap]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- The half-braiding of the value at the unit, carried to the unit of `C`. -/
theorem swap_unit_left [P.Monoidal] (c : C) :
    ε (value P) ▷ c ≫ (swap P (𝟙_ _) c).hom =
      (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ ε (value P) := by
  have h := halfBraiding_comm (ε P) c
  rw [halfBraiding_unit] at h
  rw [ε_value]
  simp only [Iso.trans_hom, Iso.symm_hom] at h
  exact h.trans (Category.assoc _ _ _)

/-- The braiding of the centre of `D` goes to the half-braidings of the values. -/
theorem μ_map_braiding [P.Braided] (Z Z' : DrinfeldCenter D) :
    μ (value P) Z Z' ≫ (value P).map (β_ Z Z').hom =
      (swap P Z ((value P).obj Z')).hom ≫ μ (value P) Z' Z := by
  have h := congrArg (forget C).map (Functor.LaxBraided.braided (F := P) Z Z')
  rw [Functor.map_comp, Functor.map_comp, forget_map_braiding_hom] at h
  rw [μ_value, μ_value]
  exact h

/-- The associator of `D` at the underlying objects of two central objects. -/
def forgetAssoc (Z Z' : DrinfeldCenter D) (x : D) :
    (forget D).obj (Z ⊗ Z') ⊗ x ≅ (forget D).obj Z ⊗ (forget D).obj Z' ⊗ x :=
  α_ ((forget D).obj Z) ((forget D).obj Z') x

/-- The left unitor of `D` at the underlying object of the unit of the centre. -/
def forgetUnitor (x : D) : (forget D).obj (𝟙_ (DrinfeldCenter D)) ⊗ x ≅ x :=
  λ_ x

end ModFunctor

open ModFunctor

variable [Preadditive C] [Preadditive D]

/-- A linear functor `D ⥤ C` that commutes with the actions of the centre of `D`, which acts on
`D` by the forgetful functor and on `C` through `P`. -/
structure ModFunctor (k : Type w) [Semiring k] [Linear k C] [Linear k D]
    (P : DrinfeldCenter D ⥤ DrinfeldCenter C) [P.Monoidal] where
  /-- The underlying functor. -/
  toFunctor : D ⥤ C
  additive : toFunctor.Additive
  linear : toFunctor.Linear k
  /-- The isomorphisms `P Z ⊗ G x ≅ G (Z ⊗ x)`. -/
  iso : ∀ (Z : DrinfeldCenter D) (x : D),
    (value P).obj Z ⊗ toFunctor.obj x ≅ toFunctor.obj ((forget D).obj Z ⊗ x)
  iso_naturality_left : ∀ {Z Z' : DrinfeldCenter D} (f : Z ⟶ Z') (x : D),
    (value P).map f ▷ toFunctor.obj x ≫ (iso Z' x).hom =
      (iso Z x).hom ≫ toFunctor.map ((forget D).map f ▷ x)
  iso_naturality_right : ∀ (Z : DrinfeldCenter D) {x x' : D} (f : x ⟶ x'),
    (value P).obj Z ◁ toFunctor.map f ≫ (iso Z x').hom =
      (iso Z x).hom ≫ toFunctor.map ((forget D).obj Z ◁ f)
  iso_assoc : ∀ (Z Z' : DrinfeldCenter D) (x : D),
    μ (value P) Z Z' ▷ toFunctor.obj x ≫ (iso (Z ⊗ Z') x).hom ≫
        toFunctor.map (forgetAssoc Z Z' x).hom =
      (α_ _ _ _).hom ≫ (value P).obj Z ◁ (iso Z' x).hom ≫
        (iso Z ((forget D).obj Z' ⊗ x)).hom
  iso_unit : ∀ x : D,
    ε (value P) ▷ toFunctor.obj x ≫ (iso (𝟙_ (DrinfeldCenter D)) x).hom ≫
        toFunctor.map (forgetUnitor x).hom = (λ_ (toFunctor.obj x)).hom

namespace ModFunctor

variable {k : Type w} [Semiring k] [Linear k C] [Linear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]
  [MonoidalPreadditive C] [MonoidalLinear k C]

instance (G : ModFunctor k P) : G.toFunctor.Additive := G.additive

instance (G : ModFunctor k P) : G.toFunctor.Linear k := G.linear

/-- The natural transformations that commute with the isomorphisms `P Z ⊗ G x ≅ G (Z ⊗ x)`. -/
def homSubmodule (G G' : ModFunctor k P) : Submodule k (G.toFunctor ⟶ G'.toFunctor) where
  carrier := {ν | ∀ (Z : DrinfeldCenter D) (x : D),
    (value P).obj Z ◁ ν.app x ≫ (G'.iso Z x).hom =
      (G.iso Z x).hom ≫ ν.app ((forget D).obj Z ⊗ x)}
  add_mem' := by
    intro ν ξ hν hξ Z x
    rw [NatTrans.app_add, NatTrans.app_add, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, hν Z x, hξ Z x]
  zero_mem' := by
    intro Z x
    simp
  smul_mem' := by
    intro r ν hν Z x
    rw [NatTrans.app_smul, NatTrans.app_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, hν Z x]

/-- The category of functors over the centre. -/
instance category : Category (ModFunctor k P) where
  Hom G G' := ↥(homSubmodule G G')
  id G := ⟨𝟙 G.toFunctor, fun Z x => by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun Z x => by
    simp only [NatTrans.comp_app, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [g.2 Z x]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (f.2 Z x)).trans (Category.assoc _ _ _))⟩

/-- The natural transformation under a morphism of functors over the centre. -/
def natTrans {G G' : ModFunctor k P} (f : G ⟶ G') : G.toFunctor ⟶ G'.toFunctor := f.1

/-- The component of a morphism of functors over the centre. -/
abbrev app {G G' : ModFunctor k P} (f : G ⟶ G') (x : D) :
    G.toFunctor.obj x ⟶ G'.toFunctor.obj x :=
  (natTrans f).app x

/-- A morphism is determined by its components. -/
@[ext]
theorem hom_ext {G G' : ModFunctor k P} {f g : G ⟶ G'}
    (h : ∀ x : D, app f x = app g x) : f = g :=
  Subtype.ext (NatTrans.ext (funext h))

/-- The components of the identity are identities. -/
@[simp]
theorem app_id (G : ModFunctor k P) (x : D) : app (𝟙 G) x = 𝟙 (G.toFunctor.obj x) := rfl

/-- The components of a composite are the composites of the components. -/
@[simp, reassoc]
theorem app_comp {G G' G'' : ModFunctor k P} (f : G ⟶ G') (g : G' ⟶ G'') (x : D) :
    app (f ≫ g) x = app f x ≫ app g x := rfl

/-- A morphism commutes with the isomorphisms `P Z ⊗ G x ≅ G (Z ⊗ x)`. -/
@[reassoc]
theorem app_comm {G G' : ModFunctor k P} (f : G ⟶ G') (Z : DrinfeldCenter D) (x : D) :
    (value P).obj Z ◁ app f x ≫ (G'.iso Z x).hom =
      (G.iso Z x).hom ≫ app f ((forget D).obj Z ⊗ x) :=
  f.2 Z x

/-- The components are natural. -/
@[reassoc]
theorem app_naturality {G G' : ModFunctor k P} (f : G ⟶ G') {x y : D} (g : x ⟶ y) :
    G.toFunctor.map g ≫ app f y = app f x ≫ G'.toFunctor.map g :=
  (natTrans f).naturality g

/-- A morphism of functors over the centre from its components. -/
def homMk {G G' : ModFunctor k P} (f : ∀ x : D, G.toFunctor.obj x ⟶ G'.toFunctor.obj x)
    (naturality : ∀ {x y : D} (g : x ⟶ y), G.toFunctor.map g ≫ f y = f x ≫ G'.toFunctor.map g)
    (comm : ∀ (Z : DrinfeldCenter D) (x : D),
      (value P).obj Z ◁ f x ≫ (G'.iso Z x).hom =
        (G.iso Z x).hom ≫ f ((forget D).obj Z ⊗ x)) : G ⟶ G' :=
  ⟨{ app := f, naturality := fun _ _ g => naturality g }, comm⟩

/-- The morphism built from components has these components. -/
@[simp]
theorem app_homMk {G G' : ModFunctor k P} (f : ∀ x : D, G.toFunctor.obj x ⟶ G'.toFunctor.obj x)
    (naturality) (comm) (x : D) : app (homMk (k := k) f naturality comm) x = f x := rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inverse of a componentwise isomorphism commutes with the structure isomorphisms. -/
theorem isoMk_inv_comm {G G' : ModFunctor k P}
    (e : ∀ x : D, G.toFunctor.obj x ≅ G'.toFunctor.obj x)
    (comm : ∀ (Z : DrinfeldCenter D) (x : D),
      (value P).obj Z ◁ (e x).hom ≫ (G'.iso Z x).hom =
        (G.iso Z x).hom ≫ (e ((forget D).obj Z ⊗ x)).hom)
    (Z : DrinfeldCenter D) (x : D) :
    (value P).obj Z ◁ (e x).inv ≫ (G.iso Z x).hom =
      (G'.iso Z x).hom ≫ (e ((forget D).obj Z ⊗ x)).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← comm Z x, whiskerLeft_inv_hom_assoc]

/-- An isomorphism of functors over the centre from isomorphisms on the components. -/
def isoMk {G G' : ModFunctor k P} (e : ∀ x : D, G.toFunctor.obj x ≅ G'.toFunctor.obj x)
    (naturality : ∀ {x y : D} (g : x ⟶ y),
      G.toFunctor.map g ≫ (e y).hom = (e x).hom ≫ G'.toFunctor.map g)
    (comm : ∀ (Z : DrinfeldCenter D) (x : D),
      (value P).obj Z ◁ (e x).hom ≫ (G'.iso Z x).hom =
        (G.iso Z x).hom ≫ (e ((forget D).obj Z ⊗ x)).hom) : G ≅ G' where
  hom := homMk (fun x => (e x).hom) naturality comm
  inv := homMk (fun x => (e x).inv)
    (fun {x y} g => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality g])
    (isoMk_inv_comm e comm)
  hom_inv_id := hom_ext fun x => (e x).hom_inv_id
  inv_hom_id := hom_ext fun x => (e x).inv_hom_id

section Linear

variable {k : Type w} [Ring k] [Linear k C] [Linear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]
  [MonoidalLinear k C]

/-- Functors over the centre form a preadditive category. -/
instance preadditive : Preadditive (ModFunctor k P) where
  homGroup G G' := inferInstanceAs (AddCommGroup ↥(homSubmodule G G'))
  add_comp _ _ _ f f' g := hom_ext fun x => Preadditive.add_comp _ _ _ (app f x) (app f' x) (app g x)
  comp_add _ _ _ f g g' := hom_ext fun x => Preadditive.comp_add _ _ _ (app f x) (app g x) (app g' x)

/-- Functors over the centre form a linear category. -/
instance linearCategory : Linear k (ModFunctor k P) where
  homModule G G' := inferInstanceAs (Module k ↥(homSubmodule G G'))
  smul_comp _ _ _ r f g := hom_ext fun x => Linear.smul_comp _ _ _ r (app f x) (app g x)
  comp_smul _ _ _ f r g := hom_ext fun x => Linear.comp_smul _ _ _ (app f x) r (app g x)

/-- The components of a sum are the sums of the components. -/
@[simp]
theorem app_add {G G' : ModFunctor k P} (f g : G ⟶ G') (x : D) :
    app (f + g) x = app f x + app g x := rfl

/-- The components of zero are zero. -/
@[simp]
theorem app_zero (G G' : ModFunctor k P) (x : D) : app (0 : G ⟶ G') x = 0 := rfl

/-- The components of a scalar multiple are the multiples of the components. -/
@[simp]
theorem app_smul {G G' : ModFunctor k P} (r : k) (f : G ⟶ G') (x : D) :
    app (r • f) x = r • app f x := rfl

/-- The components of a finite sum are the sums of the components. -/
@[simp]
theorem app_sum {G G' : ModFunctor k P} {J : Type*} (s : Finset J) (f : J → (G ⟶ G')) (x : D) :
    app (∑ j ∈ s, f j) x = ∑ j ∈ s, app (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, app_add, ih]

end Linear

end ModFunctor

end TensorCat
