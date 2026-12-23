import Canon.Lemmas.TensorCat.HomSystem
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Categories with all morphisms zero

A preadditive category in which the identities vanish, and which has an object, is a semisimple
finite abelian category without simple objects.

* `TensorCat.ZeroCategory.isFiniteAbelian`, `TensorCat.ZeroCategory.isSemisimple`,
  `TensorCat.ZeroCategory.isModuleCategory`: these properties.
* `TensorCat.ZeroCategory.Zero`: a linear category with all morphisms zero.
-/

universe w v u v' u'

namespace TensorCat.ZeroCategory

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [∀ X Y : C, Subsingleton (X ⟶ Y)]

/-- A cone over any diagram is a limit. -/
def isLimit {J : Type u'} [Category.{v'} J] {F : J ⥤ C} (c : Cone F) : IsLimit c where
  lift _ := 0
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- A cocone over any diagram is a colimit. -/
def isColimit {J : Type u'} [Category.{v'} J] {F : J ⥤ C} (c : Cocone F) : IsColimit c where
  desc _ := 0
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

theorem isZero (X : C) : IsZero X where
  unique_to _ := ⟨⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩⟩
  unique_from _ := ⟨⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩⟩

theorem not_simple (X : C) : ¬ Simple X := fun _ =>
  ((Simple.mono_isIso_iff_nonzero (𝟙 X)).1 inferInstance) (Subsingleton.elim _ _)

variable [Inhabited C]

/-- The abelian structure. -/
noncomputable abbrev abelian : Abelian C where
  normalMonoOfMono {_ _} _ _ := ⟨{ Z := default, g := 0, w := comp_zero, isLimit := isLimit _ }⟩
  normalEpiOfEpi {_ _} _ _ := ⟨{ W := default, g := 0, w := zero_comp, isColimit := isColimit _ }⟩
  has_finite_products := ⟨fun _ => ⟨fun _ => HasLimit.mk
    ⟨⟨default, { app := fun _ => 0, naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩,
      isLimit _⟩⟩⟩
  has_kernels := ⟨fun _ => HasLimit.mk
    ⟨KernelFork.ofι (0 : default ⟶ _) zero_comp, isLimit _⟩⟩
  has_cokernels := ⟨fun _ => HasColimit.mk
    ⟨CokernelCofork.ofπ (0 : _ ⟶ default) comp_zero, isColimit _⟩⟩

variable (k : Type w) [Field k] [Linear k C]

theorem isLocallyFinite : IsLocallyFinite k C where
  abelian := ⟨abelian, rfl⟩
  finite_hom _ _ := Module.Finite.of_surjective (0 : k →ₗ[k] _) fun y => ⟨0, Subsingleton.elim _ y⟩
  hasFiniteLength X := .zero X (isZero X)

theorem isFiniteAbelian : IsFiniteAbelian k C :=
  { isLocallyFinite k with
    enoughProjectives := ⟨fun X =>
      ⟨{ p := X
         projective := ⟨fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩
         f := 𝟙 X }⟩⟩
    finite_simples := ⟨0, Fin.elim0, fun i => i.elim0, fun X hX => absurd hX (not_simple X)⟩ }

omit [Inhabited C] in
theorem isSemisimple : IsSemisimple C where
  isSemisimpleObject X :=
    ⟨0, Fin.elim0, ⟨X, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, ⟨⟨isLimit _, isColimit _⟩⟩, ⟨Iso.refl X⟩⟩

variable (W : Type u') [Category.{v'} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
  [MonoidalLeftAction W C]

theorem isModuleCategory : IsModuleCategory k W C :=
  { isLocallyFinite k with
    toActionLinear :=
      { add_actionHomLeft := fun _ _ _ => Subsingleton.elim _ _
        actionHomRight_add := fun _ _ _ _ _ => Subsingleton.elim _ _
        smul_actionHomLeft := fun _ _ _ _ _ => Subsingleton.elim _ _
        actionHomRight_smul := fun _ _ _ _ _ => Subsingleton.elim _ _ }
    preservesFiniteLimits_actionRight := fun _ =>
      ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {_} _ => ⟨isLimit _⟩⟩⟩⟩
    preservesFiniteColimits_actionRight := fun _ =>
      ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {_} _ => ⟨isColimit _⟩⟩⟩⟩ }

/-- A linear category in which every morphism is zero. -/
abbrev Zero : Type := (HomSystem.ofLE ℚ PUnit.{1} ℤ).Cat

instance : Inhabited Zero := ⟨⟨0⟩⟩

instance (X Y : Zero) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => HomSystem.hom_ext (Subsingleton.elim _ _)⟩

end TensorCat.ZeroCategory
