/-
All cuttings of a ribbon diagram without annular ribbons have the same value.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.BlockSwap
import Canon.Lemmas.RibbonGraph.EvalLaws.CutOrder
import Canon.Lemmas.RibbonGraph.TailIndep.SameOrder

/-!
# The value of a cutting does not depend on the cutting

A cutting of a ribbon diagram without annular ribbons over a ribbon category chooses a tail for
every coupon, and its value `RibbonGraphB.Diagram.Cutting.val` is the value of the cut diagram
after the morphisms put in at the feet of the tails. This file puts together the two halves of
the independence of this value of the cutting: two cuttings whose feet carry the coupons in the
same order have the same value (`RibbonGraphB.Diagram.Cutting.val_eq_of_order_eq`), and two
neighbours in the order are exchanged by a cutting with the same value
(`RibbonGraphB.Diagram.Cutting.exists_swap`).

## Main results

* `RibbonGraphB.Diagram.Cutting.val_eq_val`: any two cuttings have the same value.
* `RibbonGraphB.Diagram.val_eq_cutting_val`: the value of a diagram without annular ribbons is
  the value of each of its cuttings.
-/

open CategoryTheory MonoidalCategory Autonomous

universe v u

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Cutting

/-- **The value of a cutting does not depend on the cutting**: any two cuttings of a ribbon
diagram without annular ribbons have the same value. Cuttings with the coupons in the same
order have the same value (`RibbonGraphB.Diagram.Cutting.val_eq_of_order_eq`), and two
neighbours in the order are exchanged by a cutting with the same value
(`RibbonGraphB.Diagram.Cutting.exists_swap`). -/
theorem val_eq_val (hann : ∀ r, D.graph.annular r = false) (X X' : D.Cutting)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = X'.val hθ p hA hB :=
  val_eq_of_forall_swap (fun _ _ hσ => val_eq_of_order_eq hθ hann hσ p hA hB)
    (fun X _ _ _ _ h => (exists_swap hθ hann X h).imp fun _ h' => ⟨h'.1, h'.2 p hA hB⟩) X X'

end Cutting

/-- **The value of a diagram without annular ribbons is the value of each of its cuttings**,
with the plugs of the coupons put in at the feet of the tails. -/
theorem val_eq_cutting_val (hann : ∀ r, D.graph.annular r = false) (hA : A.IsCentred)
    (hB : B.IsCentred) (X : D.Cutting) : D.val hθ hA hB = X.val hθ (D.plug θ) hA hB :=
  val_eq_of_forall_eq hθ hA hB (fun X X' => X.val_eq_val hθ hann X' _ hA hB) X

end Diagram

end RibbonGraphB
