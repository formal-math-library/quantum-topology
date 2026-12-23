import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Categories of modules are locally presentable

The free module of rank one is a strong generator, and it is finitely presentable because the
functor of underlying sets commutes with filtered colimits.
-/

universe u

namespace Canon

open CategoryTheory Limits Opposite

variable (R : Type u) [Ring R]

/-- Maps out of the free module of rank one are the elements. -/
def coyonedaRegularIso :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun X => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
      left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
      right_inv := fun x => by simp })
    (fun f => rfl)

lemma isStrongGenerator_regular :
    (ObjectProperty.singleton (ModuleCat.of R R)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i hi hs => ?_⟩
  · ext x
    simpa using congr($(h _ ⟨.unit⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x))).hom 1)
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(ModuleCat.mono_iff_injective i).1 hi, fun y => ?_⟩
    obtain ⟨f, hf⟩ := hs _ ⟨.unit⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y))
    exact ⟨f.hom 1, by simpa using congr($(hf).hom 1)⟩

/-- The category of modules over a ring is locally presentable. -/
lemma isLocallyPresentable_moduleCat : IsLocallyPresentable.{u} (ModuleCat.{u} R) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨Cardinal.aleph0, this, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
      ⟨_, inferInstance, isStrongGenerator_regular R, ObjectProperty.singleton_le_iff.2 ?_⟩⟩
  exact (isFinitelyPresentable_iff_preservesFilteredColimits (X := ModuleCat.of R R)).2
    ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaRegularIso R).symm⟩

end Canon
