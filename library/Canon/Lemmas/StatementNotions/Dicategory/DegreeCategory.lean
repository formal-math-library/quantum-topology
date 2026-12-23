/-
The elements of a monoid as a symmetric monoidal category.
-/
import Canon.Lemmas.StatementNotions.Dicategory.SymmetricMonoidal
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# The elements of a monoid as a symmetric monoidal category

A homomorphism `d` from a monoid to a commutative one gives a symmetric monoidal category. Its
objects are the elements of the monoid, with one isomorphism between any two of the same degree, and
its tensor product is the multiplication. A functor to this category that respects degrees is
symmetric monoidal.

## Main definitions

* `StatementNotions.DegreeCategory d`: the category.
-/

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions

variable {N Q : Type} [MulOne N] [CommMonoid Q]

/-- The elements of a monoid, with one isomorphism between any two of the same degree. -/
@[ext]
structure DegreeCategory (d : N →* Q) where
  /-- The element. -/
  val : N

namespace DegreeCategory

variable (d : N →* Q)

instance : Category (DegreeCategory d) where
  Hom x y := PLift (d x.val = d y.val)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance : Quiver.IsThin (DegreeCategory d) := fun x y =>
  inferInstanceAs (Subsingleton (PLift (d x.val = d y.val)))

variable {d} in
/-- Elements of the same degree are isomorphic. -/
abbrev iso {x y : DegreeCategory d} (h : d x.val = d y.val) : x ≅ y := ⟨⟨h⟩, ⟨h.symm⟩, rfl, rfl⟩

/-- Morphisms with equal ends are equal. -/
theorem isEqUpTo {x y x' y' : DegreeCategory d} {f : x ⟶ y} {g : x' ⟶ y'} (h : x = x')
    (h' : y' = y) : IsEqUpTo f g :=
  ⟨h, h', Subsingleton.elim _ _⟩

instance : MonoidalCategory (DegreeCategory d) where
  tensorObj x y := ⟨x.val * y.val⟩
  tensorHom f g := ⟨by simp only [map_mul, f.down, g.down]⟩
  whiskerLeft x _ _ g := ⟨by simp only [map_mul, g.down]⟩
  whiskerRight f y := ⟨by simp only [map_mul, f.down]⟩
  tensorUnit := ⟨1⟩
  associator _ _ _ := iso (by simp only [map_mul, mul_assoc])
  leftUnitor _ := iso (by simp only [map_mul, map_one, one_mul])
  rightUnitor _ := iso (by simp only [map_mul, map_one, mul_one])

instance : SymmetricCategory (DegreeCategory d) where
  braiding x y := iso ((map_mul d x.val y.val).trans ((mul_comm _ _).trans (map_mul d _ _).symm))

/-- The elements of a monoid as an object of symmetric monoidal categories. -/
abbrev obj : smc.{0, 0}.Obj :=
  { carrier := DegreeCategory d, str := ⟨inferInstance, inferInstance⟩ }

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {d} {X : smc.{0, 0}.Obj}

/-- A map to the elements of a monoid that respects degrees, as a symmetric monoidal functor. -/
abbrev homMk (f : X.carrier → N) (h : ∀ {x y : X.carrier}, (x ⟶ y) → d (f x) = d (f y))
    (h₁ : d (f (𝟙_ X.carrier)) = 1)
    (h₂ : ∀ x y : X.carrier, d (f (x ⊗ y)) = d (f x) * d (f y)) : X ⟶ obj d where
  toFunctor := { obj := fun x => ⟨f x⟩, map := fun m => ⟨h m⟩ }
  str :=
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := iso ((map_one d).trans h₁.symm)
          μIso := fun x y => iso ((map_mul d _ _).trans (h₂ x y).symm)
          μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
          μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
          associativity := fun _ _ _ => Subsingleton.elim _ _
          left_unitality := fun _ => Subsingleton.elim _ _
          right_unitality := fun _ => Subsingleton.elim _ _ }
      braided := fun _ _ => Subsingleton.elim _ _ }

/-- Functors to the elements of a monoid are equal when their values are. -/
theorem hom_ext {f g : X ⟶ obj d} (h : ∀ x, (Hom.obj f x).val = (Hom.obj g x).val) : f = g := by
  obtain ⟨F, a⟩ := f
  obtain ⟨G, b⟩ := g
  obtain rfl : F = G := CategoryTheory.Functor.ext (fun x => DegreeCategory.ext (h x)) fun _ _ _ =>
    Subsingleton.elim _ _
  exact congrArg (Hom.mk F) (braided_eq (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _)

/-- Isomorphisms of values in the elements of a monoid form a 2-isomorphism. -/
theorem isTwoIso {f g : X ⟶ obj d} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} : IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ fun _ => Subsingleton.elim _ _,
    letI := f.str.toLaxMonoidal
    letI := g.str.toLaxMonoidal
    NatTrans.IsMonoidal.mk (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _, fun _ => rfl⟩

variable {N₁ Q₁ N₂ Q₂ : Type} [MulOne N₁] [CommMonoid Q₁] [MulOne N₂] [CommMonoid Q₂]
  {d₁ : N₁ →* Q₁} {d₂ : N₂ →* Q₂}

/-- A map to the elements of a monoid whose degrees are products of images of the degrees of two
functors, as a symmetric monoidal functor. -/
abbrev ofPair (p : X ⟶ obj d₁) (q : X ⟶ obj d₂) (G₁ : Q₁ →* Q) (G₂ : Q₂ →* Q) (f : X.carrier → N)
    (h : ∀ x, d (f x) = G₁ (d₁ (Hom.obj p x).val) * G₂ (d₂ (Hom.obj q x).val)) : X ⟶ obj d :=
  homMk f (fun {x y} m => by rw [h, h, (Hom.map p m).down, (Hom.map q m).down])
    (by
      rw [h, (Smc.unitComparison p).inv.down, (Smc.unitComparison q).inv.down]
      exact (congrArg₂ (fun x y => G₁ x * G₂ y) (map_one d₁) (map_one d₂)).trans (by simp))
    fun x y => by
      rw [h, h, h, (Smc.tensorator p x y).inv.down, (Smc.tensorator q x y).inv.down]
      refine (congrArg₂ (fun x y => G₁ x * G₂ y) (map_mul d₁ _ _) (map_mul d₂ _ _)).trans ?_
      rw [map_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _

/-- A map of monoids whose degrees are the images of degrees, as a symmetric monoidal functor. -/
abbrev ofFun (f : N₁ → N) (G : Q₁ →* Q) (h : ∀ x, d (f x) = G (d₁ x)) : obj d₁ ⟶ obj d :=
  ofPair (𝟙 (obj d₁)) (𝟙 (obj d₁)) G 1 (fun x => f x.val) fun x => (h x.val).trans (mul_one _).symm

end DegreeCategory

end StatementNotions
