/-
The dual of a direct sum of representations.
-/
import Canon.Lemmas.Hopf.Representation

/-!
# The dual of a direct sum of representations
-/

namespace Tilting

section DualProd

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A]
  {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The dual of a direct sum of two representations of a Hopf algebra is the direct sum of
their duals. -/
theorem isRepHom_dualProdDualEquivDual (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k V') :
    Hopf.IsRepHom (Hopf.prodRep (Hopf.dualRep ρ) (Hopf.dualRep σ))
      (Hopf.dualRep (Hopf.prodRep ρ σ)) (Module.dualProdDualEquivDual k V V').toLinearMap := by
  intro a
  refine LinearMap.ext fun p => LinearMap.ext fun w => ?_
  rfl

end DualProd

end Tilting
