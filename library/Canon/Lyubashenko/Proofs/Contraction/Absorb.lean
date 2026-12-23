import Canon.Lyubashenko.Proofs.Contraction.Commute

/-!
# A strand beside a closed arc

Two parallel strands of colours `A` and `U` merge to one strand of colour `A ⊗ U`.  An element of
the coend absorbs a parallel strand when putting it in for the inner one of two merged pairs
leaves a maximum on the outer pair.

## Main definitions

* `Lyubashenko.Contraction.mergeUp`, `Lyubashenko.Contraction.mergeDown`: merging.
* `Lyubashenko.Contraction.IsAbsorbing`: the element absorbs a parallel strand.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- Two upward strands become one of the product of their colours. -/
def mergeUp (A U : C) : Box C [(A, true), (U, true)] [(A ⊗ U, true)] :=
  A ◁ (ρ_ U).hom ≫ (ρ_ (A ⊗ U)).inv

/-- Two downward strands become one of the product of their colours in the other order. -/
def mergeDown (A U : C) : Box C [(U, false), (A, false)] [(A ⊗ U, false)] :=
  (Uᘁ : C) ◁ (ρ_ (Aᘁ : C)).hom ≫ (rightDualTensorIso A U).inv ≫ (ρ_ ((A ⊗ U : C)ᘁ : C)).inv

/-- The two slices that merge a pair inside a pair, on lines `l` and `r` beside them. -/
def mergeW (l r : List (TangleEnd C)) (A U : C) : List (Sl C) :=
  [⟨l, .coupon (mergeUp A U), (U, false) :: (A, false) :: r⟩,
    ⟨l ++ [(A ⊗ U, true)], .coupon (mergeDown A U), r⟩]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem isPath_mergeW (l r : List (TangleEnd C)) (A U : C) :
    IsPath (l ++ (A, true) :: (U, true) :: (U, false) :: (A, false) :: r) (mergeW l r A U)
      (l ++ (A ⊗ U, true) :: (A ⊗ U, false) :: r) := by
  simp [mergeW, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

variable {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F)

/-- The element absorbs a parallel strand: for a family `K` in the colour of a pair, closing the
inner of two merged pairs leaves a maximum of the outer pair before the closing of `K`. -/
def IsAbsorbing : Prop :=
  ∀ (A : C) (l r : List (TangleEnd C)) (K K₂ H : Val C), IsLift j l r true K H →
    (∀ U : C, K₂ (l ++ (A, true) :: (U, true) :: (U, false) :: (A, false) :: r) =
      pullW (mergeW l r A U) K (l ++ (A, true) :: (U, true) :: (U, false) :: (A, false) :: r)) →
    closeV j α (l.length + 1) true K₂ (l ++ (A, true) :: (A, false) :: r) =
      pullW [⟨l, .cap (A, true), r⟩] (closeV j α l.length true K)
        (l ++ (A, true) :: (A, false) :: r)

end Lyubashenko.Contraction
