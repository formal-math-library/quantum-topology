/-
The skeletal pointed category of a monoid: a scalar model of linear monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Algebra.Defs

/-!
# The skeletal pointed category of a monoid

For a commutative ring `k` and a type `A` of labels, `TensorCat.PointedSkel k A` has one object
for each element of `A`; the morphisms between two objects are the scalars of `k` when the
labels agree and only `0` otherwise, and composition is multiplication. When `A` is a monoid
the category is monoidal: the tensor product multiplies labels and scalars, and the associator
and the unitors have scalar `1`. It is the category of the simple objects of the pointed
category of `A`-graded vector spaces with trivial associator, and it is small enough for every
equation between morphisms to be an equation between scalars (`TensorCat.PointedSkel.hom_ext`).

Unlike `TensorCat.Pointed` (the braided category of a bicharacter on an abelian group), the
monoid of labels need not be commutative and no braiding is chosen, so that the category can
carry gradings, group actions and crossed braidings.

* `TensorCat.PointedSkel.mapFunctor k φ`: relabelling along a map `φ`, monoidal when `φ` is a
  monoid homomorphism.
* `TensorCat.PointedSkel.natIsoOfScalars`: natural isomorphisms given by invertible scalars.
* `TensorCat.PointedSkel.exists_as_eq_of_isBilimit`: over a non-trivial ring of scalars the
  label of a finite direct sum is the label of one of its summands.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w u

/-- The objects of the skeletal pointed category on `A`: one object for each element of `A`. -/
structure PointedSkel (k : Type w) (A : Type u) where
  as : A

namespace PointedSkel

variable {k : Type w} [CommRing k] {A : Type u}

/-- The scalars allowed as morphisms from `X` to `Y`: all of `k` when the two labels agree,
only zero otherwise. -/
def homSubmodule (X Y : PointedSkel k A) : Submodule k k where
  carrier := {f | X.as ≠ Y.as → f = 0}
  add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c _ hx h => by rw [hx h, smul_zero]

instance : CategoryStruct.{w} (PointedSkel k A) where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, fun h => absurd rfl h⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hxy : X.as = Y.as
    · rw [g.2 (fun e => h (hxy.trans e)), mul_zero]
    · rw [f.2 hxy, zero_mul]⟩

theorem hom_ext {X Y : PointedSkel k A} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

@[simp] theorem id_val (X : PointedSkel k A) : (𝟙 X : X ⟶ X).1 = 1 := rfl

@[simp] theorem comp_val {X Y Z : PointedSkel k A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 * g.1 := rfl

instance : Category.{w} (PointedSkel k A) where
  id_comp f := hom_ext (by simp)
  comp_id f := hom_ext (by simp)
  assoc f g h := hom_ext (by simp [mul_assoc])

/-- A morphism between objects with different labels is zero. -/
theorem val_eq_zero {X Y : PointedSkel k A} (f : X ⟶ Y) (h : X.as ≠ Y.as) : f.1 = 0 := f.2 h

/-- The morphism given by a scalar, between two objects with the same label. -/
def ofScalar {X Y : PointedSkel k A} (h : X.as = Y.as) (a : k) : X ⟶ Y :=
  ⟨a, fun ne => absurd h ne⟩

@[simp] theorem ofScalar_val {X Y : PointedSkel k A} (h : X.as = Y.as) (a : k) :
    (ofScalar h a).1 = a := rfl

/-- The isomorphism given by an invertible scalar, between two objects with the same label. -/
def scalarIso {X Y : PointedSkel k A} (h : X.as = Y.as) (a : kˣ) : X ≅ Y where
  hom := ofScalar h a
  inv := ofScalar h.symm (a⁻¹ : kˣ)
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp] theorem scalarIso_hom_val {X Y : PointedSkel k A} (h : X.as = Y.as) (a : kˣ) :
    (scalarIso h a).hom.1 = a := rfl

@[simp] theorem scalarIso_inv_val {X Y : PointedSkel k A} (h : X.as = Y.as) (a : kˣ) :
    (scalarIso h a).inv.1 = (a⁻¹ : kˣ) := rfl

@[simp] theorem eqToHom_val {X Y : PointedSkel k A} (h : X = Y) : (eqToHom h : X ⟶ Y).1 = 1 := by
  subst h; rfl

instance : Preadditive (PointedSkel k A) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ f f' g := hom_ext (by
    change (f.1 + f'.1) * g.1 = f.1 * g.1 + f'.1 * g.1; rw [add_mul])
  comp_add _ _ _ f g g' := hom_ext (by
    change f.1 * (g.1 + g'.1) = f.1 * g.1 + f.1 * g'.1; rw [mul_add])

@[simp] theorem add_val {X Y : PointedSkel k A} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem zero_val {X Y : PointedSkel k A} : (0 : X ⟶ Y).1 = 0 := rfl

@[simp] theorem neg_val {X Y : PointedSkel k A} (f : X ⟶ Y) : (-f).1 = -f.1 := rfl

instance : Linear k (PointedSkel k A) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule X Y))
  smul_comp _ _ _ r f g := hom_ext (by
    change (r • f.1) * g.1 = r • (f.1 * g.1); rw [smul_mul_assoc])
  comp_smul _ _ _ f r g := hom_ext (by
    change f.1 * (r • g.1) = r • (f.1 * g.1); rw [mul_smul_comm])

@[simp] theorem smul_val {X Y : PointedSkel k A} (r : k) (f : X ⟶ Y) : (r • f).1 = r * f.1 := rfl

section Monoidal

variable [Monoid A]

instance : MonoidalCategoryStruct (PointedSkel k A) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X {Y₁ Y₂} f := ⟨f.1, fun h => f.2 (fun e => h (by
    change X.as * Y₁.as = X.as * Y₂.as; rw [e]))⟩
  whiskerRight {X₁ X₂} f Y := ⟨f.1, fun h => f.2 (fun e => h (by
    change X₁.as * Y.as = X₂.as * Y.as; rw [e]))⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases hx : X₁.as = Y₁.as
    · rw [g.2 (fun e => h (by change X₁.as * X₂.as = Y₁.as * Y₂.as; rw [hx, e])), mul_zero]
    · rw [f.2 hx, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := scalarIso (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := scalarIso (one_mul X.as) 1
  rightUnitor X := scalarIso (mul_one X.as) 1

@[simp] theorem tensorObj_as (X Y : PointedSkel k A) : (X ⊗ Y).as = X.as * Y.as := rfl

@[simp] theorem tensorUnit_as : (𝟙_ (PointedSkel k A)).as = 1 := rfl

@[simp] theorem whiskerLeft_val (X : PointedSkel k A) {Y₁ Y₂ : PointedSkel k A} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).1 = f.1 := rfl

@[simp] theorem whiskerRight_val {X₁ X₂ : PointedSkel k A} (f : X₁ ⟶ X₂) (Y : PointedSkel k A) :
    (f ▷ Y).1 = f.1 := rfl

@[simp] theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : PointedSkel k A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).1 = f.1 * g.1 := rfl

@[simp] theorem associator_hom_val (X Y Z : PointedSkel k A) : (α_ X Y Z).hom.1 = 1 := rfl

@[simp] theorem associator_inv_val (X Y Z : PointedSkel k A) : (α_ X Y Z).inv.1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

@[simp] theorem leftUnitor_hom_val (X : PointedSkel k A) : (λ_ X).hom.1 = 1 := rfl

@[simp] theorem leftUnitor_inv_val (X : PointedSkel k A) : (λ_ X).inv.1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

@[simp] theorem rightUnitor_hom_val (X : PointedSkel k A) : (ρ_ X).hom.1 = 1 := rfl

@[simp] theorem rightUnitor_inv_val (X : PointedSkel k A) : (ρ_ X).inv.1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

instance : MonoidalCategory (PointedSkel k A) where
  tensorHom_def f g := hom_ext (by simp)
  id_tensorHom_id X Y := hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp [mul_mul_mul_comm])
  whiskerLeft_id X Y := hom_ext (by simp)
  id_whiskerRight X Y := hom_ext (by simp)
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon W X Y Z := hom_ext (by simp)
  triangle X Y := hom_ext (by simp)

instance : MonoidalPreadditive (PointedSkel k A) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

instance : MonoidalLinear k (PointedSkel k A) where
  whiskerLeft_smul X _ _ r f := hom_ext (by simp)
  smul_whiskerRight r _ _ f X := hom_ext (by simp)

end Monoidal

section Functor

variable {B : Type u}

/-- The functor relabelling the objects along a map of labels; it keeps the scalar of every
morphism. -/
def mapFunctor (k : Type w) [CommRing k] (φ : A → B) : PointedSkel k A ⥤ PointedSkel k B where
  obj X := ⟨φ X.as⟩
  map {X Y} f := ⟨f.1, fun h => f.2 (fun e => h (congrArg φ e))⟩

@[simp] theorem mapFunctor_obj_as (φ : A → B) (X : PointedSkel k A) :
    ((mapFunctor k φ).obj X).as = φ X.as := rfl

@[simp] theorem mapFunctor_map_val (φ : A → B) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    ((mapFunctor k φ).map f).1 = f.1 := rfl

instance (φ : A → B) : (mapFunctor k φ).Additive where

instance (φ : A → B) : (mapFunctor k φ).Linear k where

/-- A natural isomorphism between two functors out of the skeletal pointed category that agree
on objects up to equality of labels, with prescribed invertible scalars as components. -/
def natIsoOfScalars {D : Type*} [Category D] {F F' : D ⥤ PointedSkel k A}
    (h : ∀ X, (F.obj X).as = (F'.obj X).as) (u : D → kˣ)
    (nat : ∀ {X Y : D} (f : X ⟶ Y), (F.map f).1 * u Y = u X * (F'.map f).1) : F ≅ F' :=
  NatIso.ofComponents (fun X => scalarIso (h X) (u X)) (fun f => hom_ext (nat f))

@[simp] theorem natIsoOfScalars_hom_app_val {D : Type*} [Category D] {F F' : D ⥤ PointedSkel k A}
    (h : ∀ X, (F.obj X).as = (F'.obj X).as) (u : D → kˣ)
    (nat : ∀ {X Y : D} (f : X ⟶ Y), (F.map f).1 * u Y = u X * (F'.map f).1) (X : D) :
    ((natIsoOfScalars h u nat).hom.app X).1 = u X := rfl

@[simp] theorem natIsoOfScalars_inv_app_val {D : Type*} [Category D] {F F' : D ⥤ PointedSkel k A}
    (h : ∀ X, (F.obj X).as = (F'.obj X).as) (u : D → kˣ)
    (nat : ∀ {X Y : D} (f : X ⟶ Y), (F.map f).1 * u Y = u X * (F'.map f).1) (X : D) :
    ((natIsoOfScalars h u nat).inv.app X).1 = ((u X)⁻¹ : kˣ) := rfl

/-- A linear functor between skeletal pointed categories keeps the scalar of every morphism
between two equal objects. -/
theorem map_val_of_eq (F : PointedSkel k A ⥤ PointedSkel k B) [F.Additive] [F.Linear k]
    {X Y : PointedSkel k A} (h : X = Y) (f : X ⟶ Y) : (F.map f).1 = f.1 := by
  subst h
  have hf : f = f.1 • 𝟙 X := hom_ext (by simp)
  calc (F.map f).1 = (F.map (f.1 • 𝟙 X)).1 := by rw [← hf]
    _ = f.1 := by rw [F.map_smul, F.map_id]; simp

variable [Monoid A] [Monoid B]

theorem mapFunctor_unit_as (φ : A →* B) :
    (𝟙_ (PointedSkel k B)).as = ((mapFunctor k φ).obj (𝟙_ (PointedSkel k A))).as :=
  (map_one φ).symm

theorem mapFunctor_tensor_as (φ : A →* B) (X Y : PointedSkel k A) :
    ((mapFunctor k φ).obj X ⊗ (mapFunctor k φ).obj Y).as = ((mapFunctor k φ).obj (X ⊗ Y)).as :=
  (map_mul φ X.as Y.as).symm

/-- Relabelling along a monoid homomorphism is a monoidal functor, with structure isomorphisms
of scalar `1`. -/
instance mapFunctorMonoidal (φ : A →* B) : (mapFunctor k φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := scalarIso (mapFunctor_unit_as φ) 1
      μIso := fun X Y => scalarIso (mapFunctor_tensor_as φ X Y) 1
      μIso_hom_natural_left := fun f X' => hom_ext (by simp)
      μIso_hom_natural_right := fun X' f => hom_ext (by simp)
      associativity := fun X Y Z => hom_ext (by simp)
      left_unitality := fun X => hom_ext (by simp)
      right_unitality := fun X => hom_ext (by simp) }

@[simp] theorem mapFunctor_ε_val (φ : A →* B) :
    (Functor.LaxMonoidal.ε (mapFunctor k φ)).1 = 1 := rfl

@[simp] theorem mapFunctor_μ_val (φ : A →* B) (X Y : PointedSkel k A) :
    (Functor.LaxMonoidal.μ (mapFunctor k φ) X Y).1 = 1 := rfl

@[simp] theorem mapFunctor_η_val (φ : A →* B) :
    (Functor.OplaxMonoidal.η (mapFunctor k φ)).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

@[simp] theorem mapFunctor_δ_val (φ : A →* B) (X Y : PointedSkel k A) :
    (Functor.OplaxMonoidal.δ (mapFunctor k φ) X Y).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

end Functor

section Zero

variable [Nontrivial k]

/-- Over a non-trivial ring of scalars no identity morphism is zero. -/
theorem id_ne_zero (X : PointedSkel k A) : (𝟙 X : X ⟶ X) ≠ 0 := fun h =>
  one_ne_zero (α := k) (congrArg Subtype.val h)

/-- Over a non-trivial ring of scalars no object is a zero object. -/
theorem not_isZero (X : PointedSkel k A) : ¬ Limits.IsZero X := fun h =>
  id_ne_zero X (h.eq_of_src _ _)

/-- Over a non-trivial ring of scalars, isomorphic objects have the same label. -/
theorem as_eq_of_iso {X Y : PointedSkel k A} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h0 : e.hom = 0 := hom_ext (val_eq_zero _ h)
  exact id_ne_zero X (by rw [← e.hom_inv_id, h0, Limits.zero_comp])

/-- Over a non-trivial ring of scalars, the scalar of an isomorphism is not zero. -/
theorem iso_hom_val_ne_zero {X Y : PointedSkel k A} (e : X ≅ Y) : e.hom.1 ≠ 0 := fun h =>
  id_ne_zero X (by
    rw [← e.hom_inv_id]
    exact hom_ext (by rw [comp_val, h, zero_mul]; rfl))

/-- Over a non-trivial ring of scalars, the label of a finite direct sum is the label of one
of the summands. -/
theorem exists_as_eq_of_isBilimit {n : ℕ} {Y : Fin n → PointedSkel k A} (b : Limits.Bicone Y)
    (hb : b.IsBilimit) : ∃ i, (Y i).as = b.pt.as := by
  by_contra h
  have hπ : ∀ j, b.π j = 0 := fun j =>
    hom_ext (val_eq_zero _ (fun e => h ⟨j, e.symm⟩))
  have htot := Limits.IsBilimit.total hb
  simp only [hπ, Limits.zero_comp, Finset.sum_const_zero] at htot
  exact id_ne_zero _ htot.symm

end Zero

end PointedSkel

end TensorCat
