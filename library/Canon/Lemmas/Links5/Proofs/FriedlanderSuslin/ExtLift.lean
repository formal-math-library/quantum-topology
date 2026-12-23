import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Extension classes in the image of an exact functor

Let `F` be an exact fully faithful functor.  The classes between objects in its image that are
images of classes are closed under composition and contain the classes of the short exact sequences
in its image.

## Main statements

* `Published5.FriedlanderSuslin.IsLifted.comp`: composition.
* `Published5.FriedlanderSuslin.isLifted_extClass`: short exact sequences.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Abelian Limits

namespace Published5.FriedlanderSuslin

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {D : Type u'} [Category.{v'} D]
  [Abelian D] [HasExt.{w'} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- A class comes from `C` when it is the image of a class, for every choice of objects of `C`
that give its ends. -/
def IsLifted {X Y : D} {n : ℕ} (x : Ext.{w'} X Y n) : Prop :=
  ∀ (X' Y' : C) (e : F.obj X' ≅ X) (e' : F.obj Y' ≅ Y), ∃ x' : Ext.{w} X' Y' n,
    (x'.mapExactFunctor F).comp (Ext.mk₀ e'.hom) (add_zero n) =
      (Ext.mk₀ e.hom).comp x (zero_add n)

variable {F}

/-- A composite through an object in the image. -/
theorem IsLifted.comp {X Y Z : D} {a b n : ℕ} {x : Ext.{w'} X Y a} {y : Ext.{w'} Y Z b}
    (hx : IsLifted F x) (hy : IsLifted F y) (h : a + b = n) {Y' : C} (e : F.obj Y' ≅ Y) :
    IsLifted F (x.comp y h) := fun X' Z' eX eZ => by
  obtain ⟨x', hx'⟩ := hx X' Y' eX e
  obtain ⟨y', hy'⟩ := hy Y' Z' e eZ
  refine ⟨x'.comp y' h, ?_⟩
  rw [Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, hy',
    ← Ext.comp_assoc_of_second_deg_zero, hx', Ext.comp_assoc _ _ _ (zero_add a) h (by omega)]

/-- The class of a map. -/
theorem isLifted_mk₀ [F.Full] {X Y : D} (f : X ⟶ Y) : IsLifted F (Ext.mk₀.{w'} f) :=
  fun _ _ e e' => ⟨Ext.mk₀ (F.preimage (e.hom ≫ f ≫ e'.inv)), by
    simp [Ext.mapExactFunctor_mk₀]⟩

/-- The class of a short exact sequence with middle term in the image. -/
theorem isLifted_extClass [F.Full] [F.Faithful] {S : ShortComplex D} (hS : S.ShortExact) {Y' : C}
    (e : F.obj Y' ≅ S.X₂) : IsLifted F hS.extClass := fun X' Z' eX eZ => by
  let f : Z' ⟶ Y' := F.preimage (eZ.hom ≫ S.f ≫ e.inv)
  let g : Y' ⟶ X' := F.preimage (e.hom ≫ S.g ≫ eX.inv)
  have hfg : f ≫ g = 0 := F.map_injective (by simp [f, g])
  have hf : eZ.hom ≫ S.f = F.map f ≫ e.hom := by simp [f]
  have hg : e.hom ≫ S.g = F.map g ≫ eX.hom := by simp [g]
  let S' : ShortComplex C := ShortComplex.mk f g hfg
  let iso : S'.map F ≅ S := ShortComplex.isoMk eZ e eX hf hg
  have hS'F : (S'.map F).ShortExact := ShortComplex.shortExact_of_iso iso.symm hS
  have hS' : S'.ShortExact :=
    { exact := (ShortComplex.exact_map_iff_of_faithful S' F).1 hS'F.exact
      mono_f := F.mono_of_mono_map hS'F.mono_f
      epi_g := F.epi_of_epi_map hS'F.epi_g }
  refine ⟨hS'.extClass, ?_⟩
  rw [Ext.mapExactFunctor_extClass]
  exact ShortComplex.ShortExact.extClass_naturality (hS'.map_of_exact F) hS iso.hom

end Published5.FriedlanderSuslin
