import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Hopf.BalancedElement

/-!
# Balanced elements of ribbon Hopf algebras: the two definitions agree

`Hopf.balancedElement` is the balanced element of a ribbon Hopf algebra that is complete for the
topology of an ideal, `Canon.balancedElement` that of an ordinary ribbon Hopf algebra. For the ideal
`0` they are the same: `SharedLemmasB.BalancedElement.balancedElement_bot`.
-/

open TensorProduct

namespace SharedLemmasB.BalancedElement

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- For the ideal `0` the balanced element is that of an ordinary ribbon Hopf algebra. -/
theorem balancedElement_bot (hv : Hopf.IsRibbonElement k R v) :
    Hopf.balancedElement (⊥ : Ideal k) (HopfAlgebra.antipode k)
      (AdicCompletion.of ⊥ (A ⊗[k] A) R) v = Canon.balancedElement hv.toOther := by
  rw [← Hopf.balancingElement_eq_balancedElement hv, Hopf.balancingElement, Hopf.balancedElement,
    AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  refine congrArg (· * Ring.inverse v) (R.induction_on ?_ (fun a b => ?_) fun x y hx hy => ?_)
  · simp [Hopf.drinfeldElement]
  · simp [Hopf.drinfeldElement]
  · rw [map_add, hx, hy]
    simp [Hopf.drinfeldElement]

end SharedLemmasB.BalancedElement
