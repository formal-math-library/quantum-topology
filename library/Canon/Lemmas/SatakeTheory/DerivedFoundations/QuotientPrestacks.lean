import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The points of a quotient prestack

The points of the quotient prestack `[F/G]` over an algebra `R` form the action groupoid of `G(R)`
on `F(R)`, and its morphisms to a functor to sets are the invariant maps out of `F`.  For the units
acting on the line by scaling there are two isomorphism classes of points over a field.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.fromActionCategory`: the comparison with the action groupoid, an
  equivalence.
* `SatakeTheory.DerivedFoundations.quotientHomEquiv`: morphisms to functors to sets.
* `SatakeTheory.DerivedFoundations.exists_isHomLift_id_scaling_iff`: the line modulo scaling.
-/

universe u

open CategoryTheory

noncomputable section

namespace SatakeTheory.DerivedFoundations

open DerivedGeometry ActedFunctor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)

/-- The action of the group of points over an algebra. -/
@[reducible]
def mulActionPoints (R : CommAlgCat.{u} k) : MulAction (G.obj R) (A.space.obj R) :=
  .ofEndHom (A.act R)

attribute [local instance] mulActionPoints

variable {R : CommAlgCat.{u} k} {x y : A.space.obj R}

/-- A group element as an isomorphism of points of the quotient. -/
def homOfElem (g : G.obj R) (h : A.act R g x = y) : (⟨R, x⟩ : QuotientPoint A) ⟶ ⟨R, y⟩ :=
  { base := 𝟙 R, elem := g, act_map := by rwa [A.space.map_id_apply] }

variable {A} in
/-- Morphisms over the identity are given by group elements. -/
theorem exists_eq_homOfElem (φ : (⟨R, x⟩ : QuotientPoint A) ⟶ ⟨R, y⟩)
    (hφ : (QuotientPoint.forget A).IsHomLift (𝟙 R) φ) : ∃ g h, homOfElem A g h = φ := by
  have hb : 𝟙 R = φ.base := @IsHomLift.eq_of_isHomLift _ _ _ _ (QuotientPoint.forget A)
    (⟨R, x⟩ : QuotientPoint A) ⟨R, y⟩ (𝟙 R) φ hφ
  have h := φ.act_map
  rw [← hb, A.space.map_id_apply] at h
  exact ⟨φ.elem, h, QuotientPoint.Hom.ext hb rfl⟩

/-- **Two points of the quotient are isomorphic exactly when they lie in one orbit.** -/
theorem exists_isHomLift_id_iff (x y : A.space.obj R) :
    (∃ φ : (⟨R, x⟩ : QuotientPoint A) ⟶ ⟨R, y⟩, (QuotientPoint.forget A).IsHomLift (𝟙 R) φ) ↔
      ∃ g : G.obj R, A.act R g x = y := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, h, -⟩ := exists_eq_homOfElem φ hφ
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨homOfElem A g h, IsHomLift.map (QuotientPoint.forget A) (homOfElem A g h)⟩

/-- The functor from the action groupoid to the points of the quotient over an algebra. -/
def fromActionCategory (R : CommAlgCat.{u} k) :
    ActionCategory (G.obj R) (A.space.obj R) ⥤ (ClassicalPrestack.quotient A).p.Fiber R where
  obj x := ⟨⟨R, x.back⟩, rfl⟩
  map {x y} f := ⟨homOfElem A f.val f.2,
    IsHomLift.map (QuotientPoint.forget A) (homOfElem A f.val f.2)⟩
  map_id _ := rfl
  map_comp {x y z} f g := by
    refine Subtype.ext (QuotientPoint.Hom.ext (Category.comp_id _).symm ?_)
    have h (a b : G.obj R) : a * b = a * G.map (𝟙 R) b := by rw [G.map_id]; rfl
    exact h g.val f.val

/-- **The points of `[F/G]` over an algebra form the action groupoid.** -/
instance isEquivalence_fromActionCategory (R : CommAlgCat.{u} k) :
    (fromActionCategory A R).IsEquivalence where
  faithful := ⟨fun {x y f g} h => Subtype.ext (congrArg (fun φ => φ.val.elem) h)⟩
  full := ⟨fun {x y} φ => by
    obtain ⟨g, h, e⟩ := exists_eq_homOfElem φ.1 φ.2
    exact ⟨⟨g, h⟩, Subtype.ext e⟩⟩
  essSurj := ⟨fun a => by
    obtain ⟨⟨S, x⟩, rfl⟩ := a
    exact ⟨ActionCategory.objEquiv _ _ x, ⟨Iso.refl _⟩⟩⟩

/-- A morphism of elements relates their values over given algebras. -/
theorem map_eqToHom_elements {Y : CommAlgCat.{u} k ⥤ Type u} {e e' : Y.Elements} (m : e ⟶ e')
    {S S' : CommAlgCat.{u} k} (h : e.1 = S) (h' : e'.1 = S') (f : S ⟶ S')
    (hm : m.val = eqToHom h ≫ f ≫ eqToHom h'.symm) :
    Y.map f (Y.map (eqToHom h) e.2) = Y.map (eqToHom h') e'.2 := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  rw [eqToHom_refl, eqToHom_refl, Y.map_id_apply, Y.map_id_apply, ← hm, m.2]

section

variable {A} {Y : CommAlgCat.{u} k ⥤ Type u}
  (Φ : (ClassicalPrestack.quotient A).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor Y).toBasedCategory)

/-- The value of a morphism to a functor to sets at a point of the quotient. -/
def valueAt (a : QuotientPoint A) : Y.obj a.base :=
  Y.map (eqToHom (Φ.w_obj a)) (Φ.obj a).2

/-- The values commute with the maps of points. -/
theorem map_valueAt {a b : QuotientPoint A} (φ : a ⟶ b) :
    Y.map φ.base (valueAt Φ a) = valueAt Φ b :=
  map_eqToHom_elements (Φ.map φ) (Φ.w_obj a) (Φ.w_obj b) φ.base
    (CategoryTheory.Functor.congr_hom Φ.w φ)

end

/-- Morphisms to a category that is faithful over the base agree when they do on objects. -/
theorem basedFunctor_ext {𝒮 : Type*} [Category* 𝒮] {𝒳 𝒴 : BasedCategory 𝒮} [𝒴.p.Faithful]
    {Φ Ψ : 𝒳 ⥤ᵇ 𝒴} (h : ∀ a, Φ.obj a = Ψ.obj a) : Φ = Ψ := by
  obtain ⟨Φ, hΦ⟩ := Φ
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain rfl : Φ = Ψ := by
    refine CategoryTheory.Functor.ext h fun a b φ => 𝒴.p.map_injective ?_
    have h₁ := CategoryTheory.Functor.congr_hom hΦ φ
    have h₂ := CategoryTheory.Functor.congr_hom hΨ φ
    rw [Functor.comp_map] at h₁ h₂
    rw [Functor.map_comp, Functor.map_comp, h₁, h₂]
    simp [eqToHom_map]
  rfl

/-- Elements over one algebra with the same value there are equal. -/
theorem eq_of_map_eqToHom {Y : CommAlgCat.{u} k ⥤ Type u} {e e' : Y.Elements}
    {S : CommAlgCat.{u} k} (h : e.1 = S) (h' : e'.1 = S)
    (he : Y.map (eqToHom h) e.2 = Y.map (eqToHom h') e'.2) : e = e' := by
  subst h
  refine Functor.Elements.ext _ _ h'.symm ?_
  rw [eqToHom_refl, Y.map_id_apply] at he
  rw [he, ← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl, Y.map_id_apply]

/-- **Morphisms from `[F/G]` to a functor to sets are the invariant maps out of `F`.** -/
def quotientHomEquiv (Y : CommAlgCat.{u} k ⥤ Type u) :
    ((ClassicalPrestack.quotient A).toBasedCategory ⥤ᵇ
        (ClassicalPrestack.ofFunctor Y).toBasedCategory) ≃
      {t : A.space ⟶ Y // ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (x : A.space.obj R),
        t.app R (A.act R g x) = t.app R x} where
  toFun Φ :=
    ⟨{ app R := ↾fun x => valueAt Φ ⟨R, x⟩
       naturality R S f := by
        ext x
        let φ : (⟨R, x⟩ : QuotientPoint A) ⟶ ⟨S, A.space.map f x⟩ :=
          { base := f, elem := 1, act_map := by rw [map_one]; rfl }
        exact (map_valueAt Φ φ).symm },
      fun R g x => ((Y.map_id_apply _ _).symm.trans (map_valueAt Φ (homOfElem A g rfl))).symm⟩
  invFun t :=
    { obj := fun a => ⟨a.base, t.1.app _ a.point⟩
      map := fun {a b} φ => CategoryOfElements.homMk _ _ φ.base (by
        change Y.map φ.base (t.1.app _ a.point) = t.1.app _ b.point
        rw [← NatTrans.naturality_apply, ← t.2 _ φ.elem, φ.act_map])
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      w := rfl }
  left_inv Φ := @basedFunctor_ext _ _ _ _ (inferInstanceAs (CategoryOfElements.π Y).Faithful) _ _
    fun a => eq_of_map_eqToHom rfl (Φ.w_obj a) (Y.map_id_apply _ _)
  right_inv t := Subtype.ext (by ext R x; exact Y.map_id_apply _ _)

/-- The units acting on the line by scaling. -/
def scaling (k : Type u) [CommRing k] : ActedFunctor (unitsFunctor k) where
  space := CategoryTheory.forget (CommAlgCat.{u} k)
  act R := (MulAction.toEndHom : Rˣ →* Function.End R)
  natural f _ _ := map_mul f.hom _ _

/-- **Two points of the line over a field are isomorphic modulo scaling exactly when both or
neither are zero**, so the line modulo scaling has two points over the field up to isomorphism. -/
theorem exists_isHomLift_id_scaling_iff {k : Type u} [CommRing k] {K : Type u} [Field K]
    [Algebra k K] (x y : K) :
    (∃ φ : (⟨.of k K, x⟩ : QuotientPoint (scaling k)) ⟶ ⟨.of k K, y⟩,
      (QuotientPoint.forget (scaling k)).IsHomLift (𝟙 (.of k K)) φ) ↔ (x = 0 ↔ y = 0) := by
  refine (exists_isHomLift_id_iff (R := .of k K) (scaling k) x y).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨c, h⟩
    rw [← show (show Kˣ from c) • x = y from h, smul_eq_zero_iff_eq]
  · by_cases hx : x = 0
    · exact ⟨(1 : Kˣ), (one_smul Kˣ x).trans (hx.trans (h.1 hx).symm)⟩
    · exact ⟨Units.mk0 (y / x) (div_ne_zero (mt h.2 hx) hx), div_mul_cancel₀ y hx⟩

end SatakeTheory.DerivedFoundations
