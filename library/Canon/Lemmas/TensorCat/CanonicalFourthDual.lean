/-
The canonical isomorphism of a fusion category with the fourth dual is determined by rotation.
-/
import Canon.Lemmas.TensorCat.FourthDualRotation
import Canon.TensorCat.PivotalCover

/-!
# The canonical isomorphism with the fourth dual and rotation

In a fusion category over an algebraically closed field the canonical isomorphism `X ≅ Xᘁᘁᘁᘁ` is the
only morphism by which rotation preserves the composition of morphisms `𝟙 ⟶ X ⊗ Y` with morphisms
`Y ⊗ Xᘁᘁ ⟶ 𝟙`, and the only one by which the quantum trace of every `c : Xᘁ ⟶ Xᘁᘁᘁ` is that of its
dual. It was defined as the one that is natural, compatible with tensor products and normalised on
simple objects.

## Main results

* `TensorCat.quantumTrace_canonicalFourthDual`, `TensorCat.rotateFromUnit_comp_eq`: the canonical
  isomorphism preserves quantum traces, and rotation preserves composition by it.
* `TensorCat.eq_canonicalFourthDual_of_quantumTrace_eq`,
  `TensorCat.eq_canonicalFourthDual_of_rotateFromUnit_comp_eq`: these properties determine it.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The quantum trace of `c : Xᘁ ⟶ Xᘁᘁᘁ` is that of the canonical isomorphism `X ≅ Xᘁᘁᘁᘁ` followed
by the dual of `c`. -/
theorem quantumTrace_canonicalFourthDual {X : C} (c : (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C)) :
    quantumTraceB c = quantumTraceB ((canonicalFourthDual k C X).hom ≫ cᘁ) :=
  quantumTrace_eq_quantumTrace_comp_mate k (canonicalFourthDual.family k C).naturality
    (canonicalFourthDual.family k C).simple c

/-- Rotation preserves the composition of `f : 𝟙 ⟶ X ⊗ Y` with `h : Y ⊗ Xᘁᘁ ⟶ 𝟙`, up to the
canonical isomorphism `X ≅ Xᘁᘁᘁᘁ`. -/
theorem rotateFromUnit_comp_eq {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (h : Y ⊗ ((Xᘁ : C)ᘁ : C) ⟶ 𝟙_ C) :
    rotateFromUnit f ≫ h = f ≫ (canonicalFourthDual k C X).hom ▷ Y ≫ rotateToUnit h := by
  rw [rotateFromUnit_comp, comp_rotateToUnit, quantumTrace_canonicalFourthDual k]

/-- The canonical isomorphism `X ≅ Xᘁᘁᘁᘁ` is the only morphism by which the quantum trace of every
`c : Xᘁ ⟶ Xᘁᘁᘁ` is that of its dual. -/
theorem eq_canonicalFourthDual_of_quantumTrace_eq {X : C} (g : X ⟶ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C))
    (hg : ∀ c : (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C), quantumTraceB c = quantumTraceB (g ≫ cᘁ)) :
    g = (canonicalFourthDual k C X).hom :=
  eq_of_quantumTrace_comp_mate_eq k _ _ fun c =>
    (hg c).symm.trans (quantumTrace_canonicalFourthDual k c)

/-- The canonical isomorphism `X ≅ Xᘁᘁᘁᘁ` is the only morphism by which rotation preserves the
composition of morphisms `𝟙 ⟶ X ⊗ Y` with morphisms `Y ⊗ Xᘁᘁ ⟶ 𝟙`. -/
theorem eq_canonicalFourthDual_of_rotateFromUnit_comp_eq {X : C}
    (g : X ⟶ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C))
    (hg : ∀ {Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (h : Y ⊗ ((Xᘁ : C)ᘁ : C) ⟶ 𝟙_ C),
      rotateFromUnit f ≫ h = f ≫ g ▷ Y ≫ rotateToUnit h) :
    g = (canonicalFourthDual k C X).hom :=
  eq_canonicalFourthDual_of_quantumTrace_eq k g fun c => by
    rw [← bendComp_coevaluation c, ← rotateFromUnit_comp, hg, comp_rotateToUnit]

end TensorCat
