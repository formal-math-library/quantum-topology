import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Grothendieck

/-!
# The quotient prestack as the action groupoids of points

The points over an algebra `R` of the quotient prestack of a functor `F` by a functor of groups `G`
form the action groupoid of `G(R)` on `F(R)`, and all the points together form the Grothendieck
construction of these groupoids.

## Main definitions

* `SatakeTheory.DerivedFoundations.actionGroupoids A`: the functor of action groupoids.

## Main results

* `SatakeTheory.DerivedFoundations.exists_equivalence_fiber`: the points over one algebra.
* `SatakeTheory.DerivedFoundations.exists_equivalence_grothendieck`: all points.

## See more

* D. Ben-Zvi, Y. Sakellaridis, A. Venkatesh, *Relative Langlands duality*, 7.2.4
-/

universe u v

open CategoryTheory DerivedGeometry

namespace SatakeTheory.DerivedFoundations

section ActionCategory

variable {M N : Type v} [Monoid M] [Monoid N] {X Y : Type u} [MulAction M X] [MulAction N Y]

/-- Identifications of points are labelled by the unit. -/
theorem eqToHom_val {x y : ActionCategory M X} (h : x = y) : ((eqToHom h).val : M) = 1 := by
  subst h
  rfl

/-- The functor of action categories of a semi-equivariant map. -/
def actionFunctor (φ : M →* N) (f : X → Y) (h : ∀ m x, f (m • x) = φ m • f x) :
    ActionCategory M X ⥤ ActionCategory N Y where
  obj x := (f x.back : ActionCategory N Y)
  map {x _} g := ⟨φ g.1, (h g.1 x.back).symm.trans (congrArg f g.2)⟩
  map_id _ := Subtype.ext (map_one φ)
  map_comp g h := Subtype.ext (map_mul φ (h.1 : M) (g.1 : M))

/-- Functors of action categories are equal when they have equal objects and labels. -/
theorem actionFunctor_ext {C : Type*} [Category* C] {F F' : C ⥤ ActionCategory N Y}
    (h₁ : ∀ c, F.obj c = F'.obj c)
    (h₂ : ∀ {c c' : C} (g : c ⟶ c'), ((F.map g).val : N) = (F'.map g).val) : F = F' :=
  CategoryTheory.Functor.ext h₁ fun c c' g => Subtype.ext (by
    rw [ActionCategory.comp_val, ActionCategory.comp_val, eqToHom_val, eqToHom_val, one_mul,
      mul_one]
    exact h₂ g)

end ActionCategory

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)

/-- The action of the points of the group over an algebra on those of the functor. -/
abbrev pointsAction (R : CommAlgCat.{u} k) : MulAction (G.obj R) (A.space.obj R) where
  smul g x := A.act R g x
  one_smul x := congrFun (map_one (A.act R)) x
  mul_smul g h x := congrFun (map_mul (A.act R) g h) x

attribute [local instance] pointsAction

/-- The functor of action groupoids of the points over an algebra. -/
def actionGroupoids : CommAlgCat.{u} k ⥤ Cat.{u, u} where
  obj R := Cat.of (ActionCategory (G.obj R) (A.space.obj R))
  map f := (actionFunctor (G.map f).hom (A.space.map f) (A.natural f)).toCatHom
  map_id R := Cat.Hom.ext (actionFunctor_ext
    (fun x => congrArg (Sigma.mk ()) (A.space.map_id_apply R x.back))
    (fun g => G.map_id_apply R (show G.obj R from g.1)))
  map_comp f g := Cat.Hom.ext (actionFunctor_ext
    (fun x => congrArg (Sigma.mk ()) (A.space.map_comp_apply f g x.back))
    (fun h => G.map_comp_apply f g (show G.obj _ from h.1)))

/-- The group element of a morphism of the Grothendieck construction of the action groupoids. -/
def label {x y : Grothendieck (actionGroupoids A)} (f : x ⟶ y) : G.obj y.base :=
  f.fiber.val

variable {A} in
/-- Morphisms of the Grothendieck construction are equal when their maps of algebras and their group
elements are. -/
theorem grothendieck_hom_ext {x y : Grothendieck (actionGroupoids A)} {f g : x ⟶ y}
    (h₁ : f.base = g.base) (h₂ : label A f = label A g) : f = g := by
  obtain ⟨f, u⟩ := f
  obtain ⟨g, v⟩ := g
  obtain rfl : f = g := h₁
  exact congrArg (Grothendieck.Hom.mk f) (Subtype.ext h₂)

/-- The group element of an identity. -/
theorem label_id (x : Grothendieck (actionGroupoids A)) : label A (𝟙 x) = 1 := by
  rw [label, Grothendieck.id_fiber]
  exact eqToHom_val _

/-- The group element of a composite. -/
theorem label_comp {x y z : Grothendieck (actionGroupoids A)} (f : x ⟶ y) (g : y ⟶ z) :
    label A (f ≫ g) = label A g * G.map g.base (label A f) := by
  rw [label, Grothendieck.comp_fiber]
  refine (congrArg ((label A g * G.map g.base (label A f)) * ·) ?_).trans (mul_one _)
  exact eqToHom_val _

variable {A} in
/-- A point of the quotient prestack as one of the Grothendieck construction. -/
def toGrothendieck (a : (ClassicalPrestack.quotient A).obj) : Grothendieck (actionGroupoids A) :=
  ⟨a.base, (a.point : ActionCategory (G.obj a.base) (A.space.obj a.base))⟩

variable {A} in
/-- A morphism of the quotient prestack as one of the Grothendieck construction. -/
def toGrothendieckHom {a b : (ClassicalPrestack.quotient A).obj} (f : a ⟶ b) :
    toGrothendieck a ⟶ toGrothendieck b :=
  ⟨f.base, ⟨f.elem, f.act_map⟩⟩

/-- The quotient prestack is the Grothendieck construction of the action groupoids of the points
over each algebra. -/
theorem exists_equivalence_grothendieck :
    ∃ e : (ClassicalPrestack.quotient A).obj ⥤ Grothendieck (actionGroupoids A),
      e.IsEquivalence ∧ Function.Bijective e.obj ∧
        e ⋙ Grothendieck.forget _ = (ClassicalPrestack.quotient A).p := by
  let e : (ClassicalPrestack.quotient A).obj ⥤ Grothendieck (actionGroupoids A) :=
    { obj := toGrothendieck
      map := toGrothendieckHom
      map_id a := grothendieck_hom_ext rfl (label_id A (toGrothendieck a)).symm
      map_comp f g := grothendieck_hom_ext rfl
        (label_comp A (toGrothendieckHom f) (toGrothendieckHom g)).symm }
  have hb : Function.Bijective e.obj := by
    refine ⟨fun a b h => ?_, fun x => ⟨⟨x.base, x.fiber.back⟩, rfl⟩⟩
    obtain ⟨R, x⟩ := a
    obtain ⟨S, y⟩ := b
    obtain ⟨rfl, h⟩ := Grothendieck.mk.inj h
    exact congrArg (ActedFunctor.QuotientPoint.mk R) (congrArg ActionCategory.back (eq_of_heq h))
  have : e.Faithful := ⟨fun {a b f g} h => ActedFunctor.QuotientPoint.Hom.ext
    (congrArg Grothendieck.Hom.base h) (congrArg (label A) h)⟩
  have : e.Full := ⟨fun g => ⟨⟨g.base, label A g, g.fiber.2⟩, rfl⟩⟩
  have : e.EssSurj := ⟨fun x => (hb.2 x).imp fun _ h => ⟨eqToIso h⟩⟩
  exact ⟨e, { }, hb, rfl⟩

/-- The points of the quotient prestack over one algebra form the action groupoid. -/
theorem exists_equivalence_fiber (R : CommAlgCat.{u} k) :
    ∃ e : ActionCategory (G.obj R) (A.space.obj R) ⥤ (ClassicalPrestack.quotient A).p.Fiber R,
      e.IsEquivalence ∧ ∀ x, (e.obj x).1 = (⟨R, x.back⟩ : ActedFunctor.QuotientPoint A) := by
  let hom {x y : ActionCategory (G.obj R) (A.space.obj R)} (g : x ⟶ y) :
      (⟨R, x.back⟩ : ActedFunctor.QuotientPoint A) ⟶ ⟨R, y.back⟩ :=
    ⟨𝟙 R, g.1, (congrArg (A.act R g.1) (A.space.map_id_apply R _)).trans g.2⟩
  let e : ActionCategory (G.obj R) (A.space.obj R) ⥤ (ClassicalPrestack.quotient A).p.Fiber R :=
    { obj x := ⟨⟨R, x.back⟩, rfl⟩
      map g := ⟨hom g, IsHomLift.map (ActedFunctor.QuotientPoint.forget A) (hom g)⟩
      map_id x := rfl
      map_comp g h := Subtype.ext (ActedFunctor.QuotientPoint.Hom.ext (Category.comp_id _).symm
        (congrArg ((show G.obj R from h.1) * ·)
          (G.map_id_apply R (show G.obj R from g.1)).symm)) }
  have : e.Faithful := ⟨fun h => Subtype.ext
    (congrArg (fun φ => ActedFunctor.QuotientPoint.Hom.elem φ.1) h)⟩
  have : e.Full := ⟨fun {x y} ⟨φ, hφ⟩ => by
    have h : φ.base = 𝟙 R := (@IsHomLift.eq_of_isHomLift _ _ _ _
      (ActedFunctor.QuotientPoint.forget A) ⟨R, x.back⟩ ⟨R, y.back⟩ (𝟙 R) φ hφ).symm
    have h' := φ.act_map
    rw [h] at h'
    exact ⟨⟨φ.elem, (congrArg (A.act R φ.elem) (A.space.map_id_apply R _)).symm.trans h'⟩,
      Subtype.ext (ActedFunctor.QuotientPoint.Hom.ext h.symm rfl)⟩⟩
  have : e.EssSurj := ⟨fun ⟨⟨S, x⟩, h⟩ => by
    obtain rfl : S = R := h
    exact ⟨(x : ActionCategory (G.obj S) (A.space.obj S)), ⟨Iso.refl _⟩⟩⟩
  exact ⟨e, { }, fun _ => rfl⟩

end SatakeTheory.DerivedFoundations
