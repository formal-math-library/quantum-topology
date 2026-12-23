import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightUnit

/-!
# The right unit for vertical composition of centred bimodules

The right action exhibits a centred bimodule as its vertical composite with the identity bimodule
of the algebra acting on the right.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

/-- The right action of the algebra on a centred bimodule, as a balanced functor compatible with
the outer actions. -/
def CenteredBimodule.rightUnitBalanced (M : CenteredBimodule C D) :
    BimoduleBalancedFunctor k C.carrier D.carrier D.carrier M.carrier
      D.identityBimodule.carrier M.carrier :=
  rightActionBimoduleBalanced k C.carrier D.carrier M.carrier

open MonoidalCategory in
/-- The right action carries the half-braidings and the centred structure to the centred
structure. -/
theorem CenteredBimodule.carriesCentering_rightUnit {A' : Type u} [Category.{v} A']
    [MonoidalCategory A'] {F : A' ⥤ DrinfeldCenter C.carrier} [F.Monoidal]
    {G : A' ⥤ DrinfeldCenter D.carrier} [G.Monoidal] (M : CenteredBimodule C D)
    (η : CenteredStructure k F G M.carrier) :
    letI := MonoidalCategory.selfLeftAction D.carrier
    letI := MonoidalCategory.selRightfAction D.carrier
    letI := BimoduleCategory.regular k D.carrier
    (rightActionBimoduleBalanced k C.carrier D.carrier M.carrier).CarriesCentering η
      (CenteredStructure.regular k G) η := fun a m n ↦ by
  change (η.iso a (m ⊙ᵣ n)).hom ≫ (αᵣ m n (G.obj a).1).inv =
    (BimoduleCategory.middle k (F.obj a).1 m n).inv ≫ (η.iso a m).hom ⊵ᵣ n ≫
      (αᵣ m (G.obj a).1 n).inv ≫ m ⊴ᵣ ((G.obj a).2.β n).hom
  rw [η.iso_right_action]
  simp

/-- The right action exhibits a centred bimodule as a balanced Deligne–Kelly product of itself
and the algebra. -/
theorem CenteredBimodule.isBalancedDeligneKellyProduct_rightUnit (M : CenteredBimodule C D) :
    M.rightUnitBalanced.toBalancedFunctor.IsBalancedDeligneKellyProduct := by
  have := M.isLocallyPresentable
  refine isBalancedDeligneKellyProduct_rightAction (k := k) (C := C.carrier) (D := D.carrier)
    (M := M.carrier) ⟨fun m ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := BimoduleCategory.right_actionLeft (k := k) (C := C.carrier)
      (D := D.carrier) m
    exact ⟨h₁, h₂, M.preservesColimits_right' m⟩
  · obtain ⟨h₁, h₂, -⟩ := BimoduleCategory.right_actionRight (k := k) (C := C.carrier)
      (M := M.carrier) d
    exact ⟨h₁, h₂, M.preservesColimits_right d⟩

/-- Vertical composition with an identity bimodule changes nothing. -/
theorem CenteredBimodule.isComposite_identityBimodule (M : CenteredBimodule C D) :
    M.IsComposite D.identityBimodule M :=
  ⟨M.rightUnitBalanced, M.isBalancedDeligneKellyProduct_rightUnit,
    M.carriesCentering_rightUnit M.centeredLeft, M.carriesCentering_rightUnit M.centeredRight⟩

end Canon
