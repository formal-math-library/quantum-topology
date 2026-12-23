import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismProgram.MonotoneSquareHo
import Canon.Lemmas.StandardForms.AnySize.OnObjectsLevels

/-!
# Adjoint pairs among truth values

The target of monotone squares has two objects, `Z` and the unit.  With the 2-morphisms going
upwards an arrow from the unit to `Z` has no right adjoint in the full sub-(∞,2)-category on any
family of objects.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.monotoneSquareHo

namespace StandardForms.AnySize

/-- With the 2-morphisms going upwards an arrow from the unit to `Z` is not the first arrow of an
adjoint pair in the full sub-(∞,2)-category on a family of objects. -/
theorem not_isAdjointPair_labelledArrow_target {ι : Type} (x : ι → (truncTarget true).Obj) {i j : ι}
    (hi : truth (x i) = true) (hj : truth (x j) = false)
    (f : ((truncTarget true).homSpace (x i) (x j)).Obj)
    (g : ((truncTarget true).homSpace (x j) (x i)).Obj) :
    ¬ AdmitsAdjoints.IsAdjointPair (onObjects (target true) fun p => ofTruncObj (target true) (x p))
      (labelledArrow (target true) x i j f) (labelledArrow (target true) x j i g) := by
  let e : pairLevels (target true) ≅ monotoneSquareNerve true :=
    NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
      (fun _ => rfl)
  have key : ∀ a b : Fin 2, (monotoneSquareNerve.square
      ((((onObjects.forget (target true) _ ≫ e.hom).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (labelledArrow (target true) x i j f))).val a b 0 0 = (arrowSquare f).val a b 0 0 :=
    fun a b => congrArg
      (fun c : MonoidChain (monotoneSquares true 1 0) 1 => (c.1 0 1).1.val a b 0 0)
      (onObjects.forget_labelledArrow (target true) x i j f)
  refine fun h => monotoneSquareNerve.not_isAdjointPair_up ?_ ?_
    (CobordismLow.DualLink.isAdjointPair_map (onObjects.forget (target true) _ ≫ e.hom) h)
  · exact (key 0 0).trans ((arrowSquare_ends f).1.trans hi)
  · exact (key 1 1).trans ((arrowSquare_ends f).2.trans hj)

end StandardForms.AnySize
