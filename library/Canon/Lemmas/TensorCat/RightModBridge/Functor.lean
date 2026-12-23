/-
The free module functor from the free modules of the reverse braiding to right modules.
-/
import Canon.Lemmas.TensorCat.FreeMod.Forget
import Canon.Lemmas.TensorCat.RevBraidedAlgebra
import Canon.Lemmas.TensorCat.RightModBridge.FreeNatural

/-!
# Free modules for the reverse braiding are free right modules, monoidally

In the category `TensorCat.FreeMod` a factor `A` moves to the right past an object `W` by the
inverse braiding `c_{W,A}⁻¹`, while in `TensorCat.RightMod A` it moves by `c_{A,W}`.  So the
free modules over `A` in `RightMod A` are, monoidally, the category `FreeMod` of the algebra
`RevBraided.of A` of the category with the reverse braiding:
`TensorCat.RightMod.freeFunctor A : FreeMod (RevBraided.of A) ⥤ RightMod A` is fully faithful
and monoidal, and linear when the category is.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

namespace RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (A : C) [MonObj A]

/-- The functor sending a generating object to its free right module, and a morphism of free
modules to the map of modules it induces. -/
def freeFunctor : FreeMod (RevBraided.of A) ⥤ RightMod A where
  obj V := free A (V.obj : C)
  map {_ W} f := freeDesc (free A (W.obj : C)) f.hom
  map_id V := free_hom_ext ((unit_whiskerRight_act (free A (V.obj : C)) _).trans
    (Category.comp_id (FreeMod.unit A (V.obj : C))).symm)
  map_comp {V W U} f g := free_hom_ext ((unit_whiskerRight_act (free A (U.obj : C))
      (f.hom ≫ g.hom ▷ RevBraided.of A ≫ FreeMod.act (RevBraided.of A) U.obj)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (fun t : (V.obj : C) ⟶ W.obj ⊗ A =>
        t ≫ (freeDesc (free A (U.obj : C)) g.hom).1)
      (unit_whiskerRight_act (free A (W.obj : C)) f.hom))).symm))

/-- The functor from free modules to right modules is faithful. -/
instance freeFunctor_faithful : (freeFunctor A).Faithful where
  map_injective {V W f g} h :=
    FreeMod.hom_ext ((unit_whiskerRight_act (free A (W.obj : C)) f.hom).symm.trans
      ((congrArg (fun t : free A (V.obj : C) ⟶ free A (W.obj : C) =>
        FreeMod.unit A (V.obj : C) ≫ t.1) h).trans
          (unit_whiskerRight_act (free A (W.obj : C)) g.hom)))

/-- The functor from free modules to right modules is full. -/
instance freeFunctor_full : (freeFunctor A).Full where
  map_surjective {V W} φ :=
    ⟨⟨(FreeMod.unit A (V.obj : C) ≫ φ.1 : (V.obj : C) ⟶ W.obj ⊗ A)⟩,
      free_hom_ext (unit_whiskerRight_act (free A (W.obj : C)) _)⟩

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

variable {A} in
/-- The extension of morphisms to maps of modules out of a free module is additive. -/
theorem freeDesc_add {M : RightMod A} {X : C} (f g : X ⟶ M.X) :
    freeDesc M (f + g) = freeDesc M f + freeDesc M g :=
  hom_ext (by
    change (f + g) ▷ A ≫ M.act = f ▷ A ≫ M.act + g ▷ A ≫ M.act
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp])

/-- The functor from free modules to right modules is additive. -/
instance freeFunctor_additive : (freeFunctor A).Additive where
  map_add {_ W f g} := freeDesc_add (C := C) (M := free A (W.obj : C)) f.hom g.hom

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

variable {A} in
/-- The extension of morphisms to maps of modules out of a free module is linear. -/
theorem freeDesc_smul {M : RightMod A} {X : C} (c : k) (f : X ⟶ M.X) :
    freeDesc M (c • f) = c • freeDesc M f :=
  hom_ext (by
    change (c • f) ▷ A ≫ M.act = c • (f ▷ A ≫ M.act)
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp])

/-- The functor from free modules to right modules is linear. -/
instance freeFunctor_linear : (freeFunctor A).Linear k where
  map_smul {_ W} f c := freeDesc_smul (C := C) k (M := free A (W.obj : C)) c f.hom

end Preadditive

variable [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor from the free modules of the reverse braiding to right modules is monoidal. -/
noncomputable instance freeFunctorMonoidal : (freeFunctor A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitFreeIso A
      μIso := fun V W => freeTensorIso A (V.obj : C) (W.obj : C)
      μIso_hom_natural_left := fun {V V'} f W => by
        let X : C := V.obj
        let X' : C := V'.obj
        let a : X ⟶ X' ⊗ A := f.hom
        let Y : C := W.obj
        have h := freeMap_whiskerRight_freeTensorIso a Y
        exact h
      μIso_hom_natural_right := fun {W W'} V g => by
        let X : C := W.obj
        let X' : C := W'.obj
        let a : X ⟶ X' ⊗ A := g.hom
        let Y : C := V.obj
        have h := whiskerLeft_freeMap_freeTensorIso Y a
        exact h
      associativity := fun V W U => by
        have h := freeTensorIso_associativity (C := C) (A := A) (V.obj : C) (W.obj : C) (U.obj : C)
        exact h
      left_unitality := fun V => by
        have h := freeTensorIso_left_unitality (C := C) (A := A) (V.obj : C)
        exact h
      right_unitality := fun V => by
        have h := freeTensorIso_right_unitality (C := C) (A := A) (V.obj : C)
        exact h }

end RightMod

end TensorCat
