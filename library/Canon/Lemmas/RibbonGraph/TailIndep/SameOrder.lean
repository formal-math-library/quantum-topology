/-
Two cuttings of a ribbon diagram without annular ribbons with the coupons in the same order have
the same value.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.MixedRuled
import Canon.Lemmas.RibbonGraph.TailIndep.NormalForm
import Canon.Lemmas.RibbonGraph.TailIndep.SlideCut

/-!
# Cuttings with the coupons in the same order

Two cuttings of a ribbon diagram without annular ribbons between centred boundaries with the
coupons in the same order have the same value. The two cuttings are first brought to a common
position at the feet, then their tails are made ruled with the same charts near the coupons, and
the ruled tails of the first are replaced by those of the second one coupon after the other.

* `RibbonGraphB.Diagram.Cutting.val_eq_of_order_eq`: two cuttings with the coupons in the same
  order have the same value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

open TangleB.RibbonCat TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Two cuttings of a diagram without annular ribbons with the coupons in the same order have
the same value.** -/
theorem Cutting.val_eq_of_order_eq (hann : ∀ r, D.graph.annular r = false)
    {X X' : D.Cutting} (hσ : X.order = X'.order)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = X'.val hθ p hA hB := by
  -- a common position at the feet
  obtain ⟨Y, Y', hY, hY', hYv, hYv', hal⟩ := Cutting.exists_aligned hθ X X' hσ hA hB one_pos
  -- ruled tails with the same charts near the coupons
  obtain ⟨Z, Z', t₁, r, hZ, hZ', hZv, hZv', hrt, hdata⟩ := Cutting.exists_ruled_val hθ Y Y'
    (fun c => ⟨(hal c).2.2.2, (hal c).2.1⟩) hA hB
  rw [← hYv p, ← hYv' p, ← hZv p, ← hZv' p]
  exact Cutting.val_eq_of_isRuled hθ hann Z Z' (hZ.trans (hY.trans (hY'.symm.trans hZ'.symm)))
    (t₁ := fun _ => t₁) (z₁ := fun c => r + (Z.tails c).depth) (fun c => (hdata c).1)
    (fun c => (hdata c).2.1) (fun c => (hdata c).2.2.1) (fun c => (hdata c).2.2.2.1)
    (fun c => (hdata c).2.2.2.2.1) (fun c => by linarith) (fun c => (hdata c).2.2.2.2.2.2.1)
    (fun c q hq => (hdata c).2.2.2.2.2.2.2 q (by linarith)) p hA hB

end Diagram

end RibbonGraphB

end
