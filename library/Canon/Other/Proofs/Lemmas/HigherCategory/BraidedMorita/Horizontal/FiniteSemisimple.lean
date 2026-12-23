import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence

/-!
# Horizontal composites of finite semisimple centred bimodules

A centred bimodule is balanced over the braided category in the middle through its source and
target, with actions cocontinuous and linear in each variable. So in characteristic zero every
horizontal composite of finite semisimple centred bimodules over a braided fusion category is
finite semisimple.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2
and Proposition 5.17.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

namespace CenteredBimodule

attribute [local instance] outerRightAction outerLeftAction

section

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D)

/-- The outer right action by an object is cocontinuous linear. -/
theorem isCocontinuousLinear_outerRight (b : B.carrier) :
    IsCocontinuousLinear k (MonoidalRightAction.actionRight M.carrier b) :=
  M.isCocontinuousLinear_right (D.rightFunctor.obj b)

/-- The outer right action on a fixed object is cocontinuous linear. -/
theorem isCocontinuousLinear_outerRight' (m : M.carrier) :
    IsCocontinuousLinear k (MonoidalRightAction.actionLeft B.carrier m) :=
  (show IsCocontinuousLinear k D.rightFunctor from ⟨D.central.right_additive,
    D.central.right_linear, D.central.right_preservesColimits⟩).comp
      (M.isCocontinuousLinear_right' m)

/-- The outer left action by an object is cocontinuous linear. -/
theorem isCocontinuousLinear_outerLeft (a : A.carrier) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M.carrier a) :=
  M.isCocontinuousLinear_left (C.leftFunctor.obj a)

/-- The outer left action on a fixed object is cocontinuous linear. -/
theorem isCocontinuousLinear_outerLeft' (m : M.carrier) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionRight A.carrier m) :=
  (show IsCocontinuousLinear k C.leftFunctor from ⟨C.central.left_additive,
    C.central.left_linear, C.central.left_preservesColimits⟩).comp
      (M.isCocontinuousLinear_left' m)

end

variable {k : Type w} [Field k] [CharZero k] {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}

/-- In characteristic zero every horizontal composite of finite semisimple centred bimodules over
a braided fusion category is finite semisimple. -/
theorem IsFiniteSemisimple.of_horizontalComposition (h : HorizontalComposition γ γ' M N Z)
    (hA : A₂.IsBraidedFusion) (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) :
    Z.IsFiniteSemisimple := by
  obtain ⟨iA, hA⟩ := hA
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  exact h.universal.exists_isIndFiniteSemisimple N.isCocontinuousLinear_outerLeft'
    N.isCocontinuousLinear_outerLeft M.isCocontinuousLinear_outerRight
    M.isCocontinuousLinear_outerRight'

end CenteredBimodule

end Canon
