/-
The first cut of a word of cuts.
-/
import Canon.Lyubashenko.Proofs.Contraction.Legs
import Canon.Lyubashenko.Proofs.Contraction.Mate
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The first cut of a word of cuts
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {α : 𝟙_ C ⟶ F}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The slice of a leg on a pair at the left, whose left strand points down. -/
theorem eval_legS_false (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (R : List (TangleEnd C)) (Y : C) :
    (legS j [] R false Y).eval id boxMap =
      (α_ (Yᘁ : C) Y (lineObj R)).inv ≫ j Y ▷ lineObj R := by
  simp [legS, legBox, pairIso, Slice.eval, Generator.eval, Generator.src, Generator.tgt, boxMap,
    padEnds]
  dsimp [endObject, signedObject]
  simp
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] in
/-- The slice of an element of the coend at the left of a line. -/
theorem eval_pointS [RightRigidCategory C] [Canon.RibbonCategory C] (R : List (TangleEnd C)) :
    (pointS [] R α).eval id boxMap = (λ_ (lineObj R)).inv ≫ α ▷ lineObj R := by
  simp [pointS, Slice.eval, Generator.eval, Generator.src, Generator.tgt, boxMap, padEnds]
  dsimp [endObject, signedObject]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Category.{v} C] in
/-- Behind the first little arc the arcs still join the two ends of each cut. -/
theorem mate_cup_cut {m : ℕ} {w : List Ev} (hm : ∀ a < m + 1, mate w (2 * a) = 2 * a + 1) :
    ∀ a < m, mate (.cup 0 false :: w) (2 * a) = 2 * a + 1 := by
  intro a ha
  have h := hm (a + 1) (by omega)
  have e : ins2 0 (2 * a) = 2 * (a + 1) := by simp [ins2]; omega
  simp only [mate, e, h]
  rw [if_neg (by omega), if_neg (by omega)]
  simp [del2]
  omega

end Lyubashenko.Contraction
