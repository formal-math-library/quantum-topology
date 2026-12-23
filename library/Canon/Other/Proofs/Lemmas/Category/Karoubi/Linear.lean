import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# The linear structure on an idempotent completion

A scalar multiple of a morphism compatible with two idempotents is compatible with them, so the
idempotent completion of a linear category is linear.
-/

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

/-- The linear structure on the idempotent completion of a linear category. -/
@[instance_reducible]
def karoubiLinear (k : Type*) [Semiring k] (C : Type*) [Category* C] [Preadditive C]
    [Linear k C] : Linear k (Karoubi C) where
  homModule P Q :=
    letI : SMul k (P ⟶ Q) := ⟨fun a f => ⟨a • f.f, by simp⟩⟩
    Function.Injective.module k (Karoubi.inclusionHom P Q)
      (fun _ _ h => Karoubi.hom_ext _ _ h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Karoubi.hom_ext _ _ (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Karoubi.hom_ext _ _ (Linear.comp_smul ..)

end Canon
