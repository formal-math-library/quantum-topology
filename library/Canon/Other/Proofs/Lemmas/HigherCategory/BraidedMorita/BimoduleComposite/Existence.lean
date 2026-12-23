import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Centering

/-!
# Existence of vertical composites of centred bimodules

Any two composable centred bimodules have a vertical composite, the balanced Deligne–Kelly product
over the middle algebra. Over a field of characteristic zero, if they are finite semisimple and
the middle algebra is multifusion, every composite of them is finite semisimple.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6 and Proposition 5.17.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

namespace CenteredBimodule

attribute [local instance] BalancedPair.leftAction BalancedPair.rightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D E : CentralAlgebra A B}

/-- Any two composable centred bimodules have a vertical composite. -/
theorem exists_isComposite (M : CenteredBimodule C D) (N : CenteredBimodule D E) :
    ∃ P : CenteredBimodule C E, M.IsComposite N P := by
  have := M.isLocallyPresentable
  have := N.isLocallyPresentable
  have := D.isLocallyPresentable
  have := D.preservesColimits_tensorLeft
  have := D.preservesColimits_tensorRight
  have := M.preservesColimits_right
  have := M.preservesColimits_right'
  have := N.preservesColimits_left
  have := N.preservesColimits_left'
  obtain ⟨P, _, _, _, _, T, hT, -⟩ :=
    exists_isBalancedDeligneKellyProduct k D.carrier M.carrier N.carrier
  have : ∀ d : D.carrier, (MonoidalRightAction.actionRight M.carrier d).Additive :=
    fun d ↦ (M.isCocontinuousLinear_right d).additive
  have : ∀ d : D.carrier, (MonoidalRightAction.actionRight M.carrier d).Linear k :=
    fun d ↦ (M.isCocontinuousLinear_right d).linear
  have : ∀ d : D.carrier, (MonoidalLeftAction.actionLeft N.carrier d).Additive :=
    fun d ↦ (N.isCocontinuousLinear_left d).additive
  have : ∀ d : D.carrier, (MonoidalLeftAction.actionLeft N.carrier d).Linear k :=
    fun d ↦ (N.isCocontinuousLinear_left d).linear
  obtain ⟨L⟩ := hT.nonempty_actionExtension_left (A := C.carrier) M.isCocontinuousLinear_left
  obtain ⟨R⟩ := hT.nonempty_actionExtension_right (E := E.carrier)
    N.isCocontinuousLinear_right
  let hMl' := M.isCocontinuousLinear_left'
  let hNr' := N.isCocontinuousLinear_right'
  let Q : CenteredBimodule C E :=
    { carrier := P
      leftAction := L.toAction hT.restrictsUniquely
      rightAction := hT.outerRightAction R
      bimodule := hT.outerBimodule hMl' hNr' L R
      preservesColimits_left := fun c ↦ (L.mem c).preservesColimits
      preservesColimits_left' := fun p ↦
        (hT.isCocontinuousLinear_outer_actionRight hMl' L p).preservesColimits
      preservesColimits_right := fun e ↦ (R.mem (.mop e)).preservesColimits
      preservesColimits_right' := fun p ↦
        (hT.isCocontinuousLinear_outer_actionLeft hNr' R p).preservesColimits
      centeredLeft := BalancedFunctor.IsBalancedDeligneKellyProduct.outerCenteredStructure
        hT hMl' hNr' L R M.centeredLeft N.centeredLeft
      centeredRight := BalancedFunctor.IsBalancedDeligneKellyProduct.outerCenteredStructure
        hT hMl' hNr' L R M.centeredRight N.centeredRight }
  exact ⟨Q, hT.outerBalanced hMl' hNr' L R, hT,
    BalancedFunctor.IsBalancedDeligneKellyProduct.carriesCentering hT hMl' hNr' L R _ _,
    BalancedFunctor.IsBalancedDeligneKellyProduct.carriesCentering hT hMl' hNr' L R _ _⟩

section CharZero

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D E : CentralAlgebra A B} {M : CenteredBimodule C D} {N : CenteredBimodule D E}

/-- In characteristic zero every composite of finite semisimple centred bimodules over a
multifusion algebra is finite semisimple. -/
theorem IsFiniteSemisimple.of_isComposite (hD : D.IsMultifusion) (hM : M.IsFiniteSemisimple)
    (hN : N.IsFiniteSemisimple) {P : CenteredBimodule C E} (hP : M.IsComposite N P) :
    P.IsFiniteSemisimple := by
  obtain ⟨iD, hD⟩ := hD
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  obtain ⟨T, hT, -, -⟩ := hP
  let _ := iD.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  exact hT.exists_isIndFiniteSemisimple N.isCocontinuousLinear_left' N.isCocontinuousLinear_left
    M.isCocontinuousLinear_right M.isCocontinuousLinear_right'

/-- In characteristic zero two finite semisimple centred bimodules over a multifusion algebra
have a composite that is finite semisimple. -/
theorem exists_isComposite_isFiniteSemisimple (hD : D.IsMultifusion) (hM : M.IsFiniteSemisimple)
    (hN : N.IsFiniteSemisimple) :
    ∃ P : CenteredBimodule C E, M.IsComposite N P ∧ P.IsFiniteSemisimple :=
  (exists_isComposite M N).imp fun _ hP ↦ ⟨hP, .of_isComposite hD hM hN hP⟩

end CharZero

end CenteredBimodule

end Canon
