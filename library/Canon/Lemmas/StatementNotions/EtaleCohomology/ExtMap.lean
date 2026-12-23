import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Exact functors and extensions of isomorphic objects

An exact functor maps the extensions of two objects to those of objects that are isomorphic to their
images.

## Main definitions

* `EtaleCohomology.extMap`: the map of extensions.

## Main results

* `EtaleCohomology.extMap_mk₀`, `EtaleCohomology.extMap_comp`: morphisms and products.
* `EtaleCohomology.extMap_extMap`: composition of exact functors.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Abelian Limits

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{w''} C]
  (R : Type*) [CommRing R] [Linear R A] [Linear R B] [Linear R C]

/-- Isomorphic objects have the same extensions. -/
def extCongr {X X' Y Y' : A} (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) : Ext X Y n ≃ₗ[R] Ext X' Y' n where
  __ := (Ext.mk₀ f.hom).postcompOfLinear R X' (add_zero n) ∘ₗ
    (Ext.mk₀ e.inv).precompOfLinear R Y (zero_add n)
  invFun x := (Ext.mk₀ e.hom).comp (x.comp (Ext.mk₀ f.inv) (add_zero n)) (zero_add n)
  left_inv x := by simp
  right_inv x := by simp

variable {X Y Z : A} {X' Y' Z' : B} {X'' Y'' : C} (V : A ⥤ B) [V.Additive] [V.Linear R]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : V.obj X ≅ X') (f : V.obj Y ≅ Y')
  (g : V.obj Z ≅ Z')

/-- The action of an exact functor on extensions, for objects that are isomorphic to the values of
the functor. -/
def extMap (n : ℕ) : Ext X Y n →ₗ[R] Ext X' Y' n :=
  (extCongr R e f n).toLinearMap ∘ₗ V.mapExtLinearMap R X Y n

variable {e f} {n : ℕ}

theorem extMap_apply (x : Ext X Y n) : extMap R V e f n x =
    ((Ext.mk₀ e.inv).comp (x.mapExactFunctor V) (zero_add n)).comp (Ext.mk₀ f.hom) (add_zero n) :=
  rfl

theorem extMap_mk₀ {u : X ⟶ Y} {u' : X' ⟶ Y'} (h : V.map u ≫ f.hom = e.hom ≫ u') :
    extMap R V e f 0 (Ext.mk₀ u) = Ext.mk₀ u' := by
  rw [extMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Category.assoc, h,
    e.inv_hom_id_assoc]

variable (f) in
theorem extMap_comp {a b : ℕ} (x : Ext X Y a) (y : Ext Y Z b) (h : a + b = n) :
    extMap R V e g n (x.comp y h) = (extMap R V e f a x).comp (extMap R V f g b y) h := by
  subst h
  simp only [extMap_apply, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.comp_assoc (Ext.mk₀ e.inv) _ _ _ _ (by rw [zero_add]),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, f.hom_inv_id, Ext.mk₀_id_comp]

/-- The action on extensions is natural in the first object. -/
theorem extMap_mk₀_comp {u : X ⟶ Y} {u' : X' ⟶ Y'} (h : V.map u ≫ f.hom = e.hom ≫ u')
    (x : Ext Y Z n) : extMap R V e g n ((Ext.mk₀ u).comp x (zero_add n)) =
      (Ext.mk₀ u').comp (extMap R V f g n x) (zero_add n) := by
  rw [extMap_comp R V f, extMap_mk₀ R V h]

/-- If an element of `Y` is mapped to a multiple, products with it are mapped to multiples. -/
theorem extMap_comp_eq_zsmul {a b : ℕ} (x : Ext X Y a) {y : Ext Y Z b} {y' : Ext Y' Z' b} {m : ℤ}
    (hy : (y.mapExactFunctor V).comp (Ext.mk₀ g.hom) (add_zero b) =
      m • (Ext.mk₀ f.hom).comp y' (zero_add b)) (h : a + b = n) :
    extMap R V e g n (x.comp y h) = m • (extMap R V e f a x).comp y' h := by
  have hy' : extMap R V f g b y = m • y' := by
    rw [extMap_apply, Ext.comp_assoc_of_third_deg_zero, hy]
    exact (map_zsmul ((Ext.mk₀ f.inv).precomp Z' (zero_add b)) m _).trans (by simp)
  rw [extMap_comp R V f g, hy']
  exact map_zsmul ((extMap R V e f a x).precomp Z' h) m y'

theorem extMap_eq_zero_iff (x : Ext X Y n) : extMap R V e f n x = 0 ↔ x.mapExactFunctor V = 0 :=
  (extCongr R e f n).map_eq_zero_iff

theorem injective_extMap_iff : Function.Injective (extMap R V e f n) ↔
    Function.Injective fun x : Ext X Y n ↦ x.mapExactFunctor V :=
  (extCongr R e f n).injective.of_comp_iff _

theorem surjective_extMap_iff : Function.Surjective (extMap R V e f n) ↔
    Function.Surjective fun x : Ext X Y n ↦ x.mapExactFunctor V :=
  (extCongr R e f n).toEquiv.comp_surjective _

theorem extMap_extMap [EnoughInjectives A] {W : B ⥤ C} [W.Additive] [W.Linear R]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W] {G : A ⥤ C} [G.Additive] [G.Linear R]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : V ⋙ W ⟶ G) {e' : W.obj X' ≅ X''}
    {f' : W.obj Y' ≅ Y''} {e'' : G.obj X ≅ X''} {f'' : G.obj Y ≅ Y''}
    (he : W.map e.hom ≫ e'.hom = α.app X ≫ e''.hom)
    (hf : W.map f.hom ≫ f'.hom = α.app Y ≫ f''.hom) (x : Ext X Y n) :
    extMap R W e' f' n (extMap R V e f n x) = extMap R G e'' f'' n x := by
  have := comp_preservesFiniteLimits V W
  have := comp_preservesFiniteColimits V W
  have he' : e'.inv ≫ W.map e.inv ≫ α.app X = e''.inv := by
    rw [← cancel_mono e''.hom, Category.assoc, Category.assoc, ← he, ← W.map_comp_assoc]
    simp
  have h := mapExactFunctor_comp_mk₀_app α x
  rw [mapExactFunctor_functor_comp] at h
  simp only [extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hf, ← he']
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero (Ext.mapExactFunctor W _), h]
  simp

end StatementNotions.EtaleCohomology
