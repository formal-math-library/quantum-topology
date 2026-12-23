import Canon.Supergeometry.EuclideanLine.Bordism
import Canon.Supergeometry.EuclideanLine.Twist.Spinor

/-!
# Harmonic spinors on the closed components of a bordism

## Main definitions

* `Supermanifold.LineBordism.closedSpinors`: the harmonic spinors on the closed components.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.LineBordism

variable {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

/-- The harmonic spinors on the closed components of a bordism over the point: those that vanish
outside the core. -/
def closedSpinors : Submodule ℝ (B.family.total.functions ⊤) where
  carrier := {a | a ∈ harmonicSpinors B.family ⊤ ∧ ∀ W : Opens B.family.total.space,
    Disjoint (W : Set B.family.total.space) B.core →
      B.family.total.restrict (le_top : W ≤ ⊤) a = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => map_zero _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun W h => by rw [map_add, ha.2 W h, hb.2 W h, add_zero]⟩
  smul_mem' c a ha :=
    ⟨Submodule.smul_mem _ c ha.1, fun W h => by rw [map_smul, ha.2 W h, smul_zero]⟩

end Supermanifold.LineBordism

end
