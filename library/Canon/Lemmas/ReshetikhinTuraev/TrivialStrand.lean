/-
The invariant of the trivial braid on one strand.
-/
import Canon.Lemmas.BraidRep.Scalar
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.ReshetikhinTuraev.Invariant

/-!
# The trivial braid on one strand

## Main results

* `ReshetikhinTuraev.colouredTrace_trivialStrand`: the closure of the trivial braid on one
  strand, coloured by `X`, has the invariant `dim X`.
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat
open braidClosureValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V]

/-- The invariant of the unknot with framing `0` is the dimension of its colour. -/
theorem colouredTrace_trivialStrand (hθ : IsTwist θ)
    (col : Component ([] : List (Fin (1 - 1) × Bool)) → I) :
    colouredTrace θ V ([] : List (Fin (1 - 1) × Bool)) col =
      ribbonDim θ (V (col (Component.mk _ 0))) := by
  have h : (BraidRep.rep (⨁ V) 1 (Braid.BraidGroup.mk 1
      (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))).hom = 𝟙 _ := by
    rw [BraidRep.rep_eq_one_of_le_one (⨁ V) le_rfl]
    rfl
  unfold colouredTrace
  rw [h, Category.comp_id]
  have h1 : ribbonTrace θ (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := ribbonDim_unit θ hθ.app_unit
  change ribbonTrace θ ((biproduct.π V _ ≫ biproduct.ι V _) ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [ribbonTrace_tensorHom hθ, ribbonTrace_π_ι, h1, Category.comp_id]

end ReshetikhinTuraev
