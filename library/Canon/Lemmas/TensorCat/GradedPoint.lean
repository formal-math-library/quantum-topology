/-
A small linear monoidal category: one-dimensional objects indexed by a monoid and graded by
a second monoid.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Tactic.Ring

/-!
# Graded points

Let `deg : O →* M` be a homomorphism of monoids and `k` a commutative ring.  The category
`TensorCat.GradedPt k deg` has the elements of `O` as objects; the morphisms from `x` to `y`
are the scalars `c : k`, with `c = 0` required unless `deg x = deg y`.  Composition is
multiplication of scalars, the tensor product of objects is the product of `O`, and all
constraints are the scalar `1`.

For `deg = MonoidHom.id M` this is the skeletal category of one-dimensional `M`-graded
modules (the simple objects of the category of graded vector spaces); for other `deg`
different objects may be isomorphic.  It serves as a model in which formal deformations and
their equivalences can be computed by power series.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w u v

/-- The objects of the category of graded points: the elements of `O`. -/
def GradedPt (_k : Type w) {O : Type u} {M : Type v} [Monoid O] [Monoid M] (_deg : O →* M) :
    Type u := O

namespace GradedPt

variable {k : Type w} [CommRing k] {O : Type u} {M : Type v} [Monoid O] [Monoid M]
  {deg : O →* M}

/-- The scalars allowed as morphisms from `x` to `y`: all of `k` when the degrees agree, and
only `0` otherwise. -/
def homSubmodule (k : Type w) [CommRing k] (deg : O →* M) (x y : O) : Submodule k k where
  carrier := {c | deg x ≠ deg y → c = 0}
  add_mem' := fun {a b} ha hb h => by
    have h1 : a = 0 := ha h
    have h2 : b = 0 := hb h
    rw [h1, h2, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c a ha h => by
    have h1 : a = 0 := ha h
    rw [h1, smul_zero]

instance category : Category.{w} (GradedPt k deg) where
  Hom x y := homSubmodule k deg x y
  id x := ⟨1, fun h => absurd rfl h⟩
  comp {x y z} f g := ⟨f.1 * g.1, fun h => by
    by_cases h1 : deg x = deg y
    · have h2 : g.1 = 0 := g.2 (by rw [← h1]; exact h)
      rw [h2, mul_zero]
    · have h2 : f.1 = 0 := f.2 h1
      rw [h2, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

/-- The degree of an object. -/
def degree (x : GradedPt k deg) : M := deg x

omit [CommRing k] in
/-- When `O` has a single element, so has the category of graded points. -/
theorem obj_eq [Subsingleton O] (x y : GradedPt k deg) : x = y :=
  Subsingleton.elim (α := O) x y

/-- The scalar of a morphism. -/
def val {x y : GradedPt k deg} (f : x ⟶ y) : k := f.1

theorem hom_ext {x y : GradedPt k deg} {f g : x ⟶ y} (h : val f = val g) : f = g :=
  Subtype.ext h

theorem val_id (x : GradedPt k deg) : val (𝟙 x) = 1 := rfl

theorem val_comp {x y z : GradedPt k deg} (f : x ⟶ y) (g : y ⟶ z) :
    val (f ≫ g) = val f * val g := rfl

theorem val_eq_zero {x y : GradedPt k deg} (f : x ⟶ y) (h : degree x ≠ degree y) :
    val f = 0 :=
  f.2 h

/-- The morphism with a given scalar between objects of the same degree. -/
def scalarHom {x y : GradedPt k deg} (h : degree x = degree y) (c : k) : x ⟶ y :=
  ⟨c, fun h' => absurd h h'⟩

theorem val_scalarHom {x y : GradedPt k deg} (h : degree x = degree y) (c : k) :
    val (scalarHom h c) = c := rfl

theorem scalarHom_val {x y : GradedPt k deg} (h : degree x = degree y) (f : x ⟶ y) :
    scalarHom h (val f) = f := rfl

instance preadditive : Preadditive (GradedPt k deg) where
  homGroup x y := inferInstanceAs (AddCommGroup (homSubmodule k deg x y))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

theorem val_add {x y : GradedPt k deg} (f g : x ⟶ y) : val (f + g) = val f + val g := rfl

theorem val_zero (x y : GradedPt k deg) : val (0 : x ⟶ y) = 0 := rfl

theorem val_neg {x y : GradedPt k deg} (f : x ⟶ y) : val (-f) = -val f := rfl

theorem val_sum {x y : GradedPt k deg} {ι : Type*} (s : Finset ι) (f : ι → (x ⟶ y)) :
    val (∑ i ∈ s, f i) = ∑ i ∈ s, val (f i) :=
  map_sum (homSubmodule k deg x y).subtype f s

instance linear : Linear k (GradedPt k deg) where
  homModule x y := inferInstanceAs (Module k (homSubmodule k deg x y))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

theorem val_smul {x y : GradedPt k deg} (r : k) (f : x ⟶ y) : val (r • f) = r * val f := rfl

/-- The product of two objects. -/
def mulObj (x y : GradedPt k deg) : GradedPt k deg := (show O from x) * (show O from y)

/-- The unit object. -/
def oneObj : GradedPt k deg := (1 : O)

omit [CommRing k] in
theorem degree_mulObj (x y : GradedPt k deg) : degree (mulObj x y) = degree x * degree y :=
  map_mul deg _ _

omit [CommRing k] in
theorem degree_oneObj : degree (oneObj : GradedPt k deg) = 1 := map_one deg

omit [CommRing k] in
theorem mulObj_assoc (x y z : GradedPt k deg) :
    mulObj (mulObj x y) z = mulObj x (mulObj y z) :=
  mul_assoc (show O from x) (show O from y) (show O from z)

omit [CommRing k] in
theorem oneObj_mulObj (x : GradedPt k deg) : mulObj oneObj x = x := one_mul (show O from x)

omit [CommRing k] in
theorem mulObj_oneObj (x : GradedPt k deg) : mulObj x oneObj = x := mul_one (show O from x)

/-- The isomorphism with a given invertible scalar between objects of the same degree. -/
def scalarIso {x y : GradedPt k deg} (h : degree x = degree y) (u : kˣ) : x ≅ y where
  hom := scalarHom h u
  inv := scalarHom h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

instance monoidalCategory : MonoidalCategory (GradedPt k deg) where
  tensorObj := mulObj
  tensorUnit := oneObj
  whiskerLeft x {y z} f := ⟨f.1, fun h => f.2 fun h' => h (by
    have h'' : degree y = degree z := h'
    change degree (mulObj x y) = degree (mulObj x z)
    rw [degree_mulObj, degree_mulObj, h''])⟩
  whiskerRight {x y} f z := ⟨f.1, fun h => f.2 fun h' => h (by
    have h'' : degree x = degree y := h'
    change degree (mulObj x z) = degree (mulObj y z)
    rw [degree_mulObj, degree_mulObj, h''])⟩
  tensorHom {x₁ y₁ x₂ y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases h1 : degree x₁ = degree y₁
    · by_cases h2 : degree x₂ = degree y₂
      · refine absurd ?_ h
        change degree (mulObj x₁ x₂) = degree (mulObj y₁ y₂)
        rw [degree_mulObj, degree_mulObj, h1, h2]
      · have h3 : g.1 = 0 := g.2 h2
        rw [h3, mul_zero]
    · have h3 : f.1 = 0 := f.2 h1
      rw [h3, zero_mul]⟩
  associator x y z := scalarIso (congrArg degree (mulObj_assoc x y z)) 1
  leftUnitor x := scalarIso (congrArg degree (oneObj_mulObj x)) 1
  rightUnitor x := scalarIso (congrArg degree (mulObj_oneObj x)) 1
  tensorHom_def f g := Subtype.ext rfl
  id_tensorHom_id x y := Subtype.ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (mul_mul_mul_comm f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id x y := rfl
  id_whiskerRight x y := rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext (by
    change f₁.1 * f₂.1 * f₃.1 * 1 = 1 * (f₁.1 * (f₂.1 * f₃.1))
    ring)
  leftUnitor_naturality f := Subtype.ext (by
    change f.1 * 1 = 1 * f.1
    ring)
  rightUnitor_naturality f := Subtype.ext (by
    change f.1 * 1 = 1 * f.1
    ring)
  pentagon w x y z := Subtype.ext (by
    change (1 : k) * (1 * 1) = 1 * 1
    ring)
  triangle x y := Subtype.ext (by
    change (1 : k) * 1 = 1
    ring)

theorem tensorObj_eq (x y : GradedPt k deg) : x ⊗ y = mulObj x y := rfl

theorem tensorUnit_eq : 𝟙_ (GradedPt k deg) = oneObj := rfl

theorem degree_tensorObj (x y : GradedPt k deg) : degree (x ⊗ y) = degree x * degree y :=
  degree_mulObj x y

theorem degree_tensorUnit : degree (𝟙_ (GradedPt k deg)) = 1 := degree_oneObj

theorem val_whiskerLeft (x : GradedPt k deg) {y z : GradedPt k deg} (f : y ⟶ z) :
    val (x ◁ f) = val f := rfl

theorem val_whiskerRight {x y : GradedPt k deg} (f : x ⟶ y) (z : GradedPt k deg) :
    val (f ▷ z) = val f := rfl

theorem val_tensorHom {x₁ y₁ x₂ y₂ : GradedPt k deg} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    val (f ⊗ₘ g) = val f * val g := rfl

theorem val_associator_hom (x y z : GradedPt k deg) : val (α_ x y z).hom = 1 := rfl

theorem val_associator_inv (x y z : GradedPt k deg) : val (α_ x y z).inv = 1 := by
  change ((1 : kˣ)⁻¹ : kˣ).1 = 1
  simp

theorem val_leftUnitor_hom (x : GradedPt k deg) : val (λ_ x).hom = 1 := rfl

theorem val_rightUnitor_hom (x : GradedPt k deg) : val (ρ_ x).hom = 1 := rfl

instance monoidalPreadditiveB : MonoidalPreadditive (GradedPt k deg) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance monoidalLinear : MonoidalLinear k (GradedPt k deg) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

end GradedPt

end TensorCat
