import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact functors and extensions

The action of an exact functor on extensions is natural in the functor, and it respects the
composition of functors.

## Main results

* `EtaleCohomology.ext_induction`: every extension is a product of classes of short exact sequences.
* `EtaleCohomology.mapExactFunctor_comp_mk₀_app`: natural transformations of exact functors.
* `EtaleCohomology.mapExactFunctor_functor_comp`: composition of exact functors.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Abelian Limits

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]

/-- Every extension is the product of a morphism and of classes of short exact sequences. -/
theorem ext_induction {X : A} {P : ∀ {Y : A} {n : ℕ}, Ext X Y n → Prop}
    (zero : ∀ {Y : A} (f : X ⟶ Y), P (Ext.mk₀ f))
    (succ : ∀ {S : ShortComplex A} (hS : S.ShortExact) {n : ℕ} (x : Ext X S.X₃ n), P x →
      P (x.comp hS.extClass rfl)) {Y : A} {n : ℕ} (x : Ext X Y n) : P x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    exact zero f
  | succ n hn =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under Y))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    exact succ hS y (hn y)

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] {F G : A ⥤ B} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- The action of an exact functor on extensions is natural in the functor. -/
theorem mapExactFunctor_comp_mk₀_app (α : F ⟶ G) {X Y : A} {n : ℕ} (x : Ext X Y n) :
    (x.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n) =
      (Ext.mk₀ (α.app X)).comp (x.mapExactFunctor G) (zero_add n) := by
  induction x using ext_induction with
  | zero f =>
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      α.naturality]
  | succ hS x hx =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    refine (congrArg (Ext.comp _ · _) ((hS.map_of_exact F).extClass_naturality (hS.map_of_exact G)
      (ShortComplex.mapNatTrans _ α))).trans ?_
    refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
    exact (congrArg (Ext.comp · _ _) hx).trans (Ext.comp_assoc _ _ _ _ _ (by lia))

variable {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{w''} C] (F) (H : B ⥤ C) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [PreservesFiniteLimits (F ⋙ H)]
  [PreservesFiniteColimits (F ⋙ H)]

/-- The composite of two exact functors acts on extensions by the composite of the actions. -/
theorem mapExactFunctor_functor_comp {X Y : A} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (F ⋙ H) = (x.mapExactFunctor F).mapExactFunctor H := by
  induction x using ext_induction with
  | zero f => simp only [Ext.mapExactFunctor_mk₀, Functor.comp_map]
  | succ hS x hx =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, hx,
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact congrArg (Ext.comp _ · _) (Ext.mapExactFunctor_extClass H (hS.map_of_exact F)).symm

end StatementNotions.EtaleCohomology
