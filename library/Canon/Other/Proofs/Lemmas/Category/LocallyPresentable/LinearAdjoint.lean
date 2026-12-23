import Canon.Other.Proofs.Category.DeligneKellyProduct
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Linearity of cocontinuous functors and of adjoints

A cocontinuous functor between linear categories with finite coproducts is additive, and linear as
soon as it respects scalar multiples of identities. An adjoint of a linear functor is linear.
-/

open CategoryTheory Limits

namespace Canon

universe w v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]

/-- A cocontinuous functor between preadditive categories with finite coproducts is additive. -/
theorem additive_of_preservesColimits [HasColimitsOfSize.{v, v} C] (F : C ⥤ D)
    [PreservesColimitsOfSize.{v, v} F] : F.Additive := by
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0} C
  have : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : HasInitial D := (IsInitial.isInitialObj F _ (initialIsInitial (C := C))).hasInitial
  have : HasZeroObject D := hasZeroObject_of_hasInitial_object
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

variable {k : Type w} [CommRing k] [Linear k C] [Linear k D]

/-- An additive functor which respects scalar multiples of identities is linear. -/
theorem linear_of_map_smul_id (F : C ⥤ D)
    (h : ∀ (r : k) (X : C), F.map (r • 𝟙 X) = r • 𝟙 (F.obj X)) : F.Linear k where
  map_smul {X Y} f r := by
    have : r • f = (r • 𝟙 X) ≫ f := by simp
    rw [this, F.map_comp, h]
    simp

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- A left adjoint of a linear functor is linear. -/
theorem linear_leftAdjoint [G.Additive] [G.Linear k] : F.Linear k where
  map_smul {X Y} f r := (adj.homEquiv X (F.obj Y)).injective <| by
    simp only [adj.homEquiv_apply, G.map_smul, Linear.comp_smul]
    exact (adj.unit.naturality (r • f)).symm.trans ((Linear.smul_comp _ _ _ r f _).trans
      (congrArg (r • ·) (adj.unit.naturality f)))

/-- A right adjoint of a linear functor is linear. -/
theorem linear_rightAdjoint [F.Additive] [F.Linear k] : G.Linear k where
  map_smul {X Y} f r := (adj.homEquiv (G.obj X) Y).symm.injective <| by
    simp only [adj.homEquiv_counit, F.map_smul, Linear.smul_comp]
    exact (adj.counit.naturality (r • f)).trans ((Linear.comp_smul _ _ _ _ r f).trans
      (congrArg (r • ·) (adj.counit.naturality f).symm))

end Canon
