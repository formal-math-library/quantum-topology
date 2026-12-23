import Canon.PrTensor.MonodromyCells

/-!
# Monodromies as 2-simplices of presentable categories

A braided module category `(M, E)` over `A` has natural automorphisms `E_{m,a}` of the objects
`m ⊙ᵣ a`.  They are the components of one automorphism of the action, and its homotopy is the
monodromy among the 2-simplices of presentable categories.

## Main results

* `PrTensor.PrOp.isMonodromyCell_iff`: the monodromy by its components.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial

namespace PrTensor.PrOp

open Fam

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] [BraidedCategory A.carrier]

/-- **The monodromy of a braided module category by its components**: a 2-simplex of presentable
categories is the monodromy of `(M, E)` exactly when it is the homotopy of an automorphism of the
action `(m, a) ↦ m ⊙ᵣ a` with the components `E_{m,a}`. -/
theorem isMonodromyCell_iff (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (H : (PrOp.{w} k) _⦋2⦌) :
    IsMonodromyCell A M E H ↔
      ∃ (hM : IsCocontinuousMultilinear k
          (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
        (c : actionHom A M hM ⟶ actionHom A M hM), H = homotopy c ∧
          ∀ x, (Hom.multiIso c).app x = E.aut ((pairFst M A).obj x) ((pairSnd M A).obj x) := by
  refine ⟨fun ⟨hM, h⟩ => ⟨hM, _, h, fun _ => rfl⟩, ?_⟩
  rintro ⟨hM, c, rfl, hc⟩
  exact ⟨hM, congrArg _ (Hom.multiIso_injective (Iso.ext (NatTrans.ext (funext fun x =>
    congrArg Iso.hom (hc x)))))⟩

end PrTensor.PrOp
