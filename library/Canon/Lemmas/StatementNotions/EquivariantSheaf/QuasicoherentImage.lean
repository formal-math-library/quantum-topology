/-
Direct images of quasi-coherent modules.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ImageTensor
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Quasicoherent

/-!
# Direct images of quasi-coherent modules

For a section `ρ` of a morphism `p` the pullback of a quasi-coherent module along `p`, tensored with
the functions on preimages, is the direct image along `ρ`.

## Main results

* `StatementNotions.EquivariantSheaf.isIso_imageTensorMap_app`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule LaurentCoaction
open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram DirectSum TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q} {ρ : Comorphism W A} {p : Map W A} (hρ : ρ.IsSectionOf p)

/-- The functions on the preimage of an open, over the functions on the open below. -/
def factorEquiv (U : P) :
    p.openFactor (imageFunctions ρ) U ≃ₗ[A.ring (p.base U)]
      (ModuleCat.restrictScalars (A.res (hρ.base_le U)).toRingHom).obj
        (ModuleCat.of (A.ring (ρ.base U)) (A.ring (ρ.base U))) :=
  AddEquiv.toLinearEquiv
    ((p.factorOf (imageFunctions ρ) U).symm.trans
      (Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U).toAddEquiv)
    fun r w => by
      obtain ⟨w, rfl⟩ := (p.factorOf (imageFunctions ρ) U).surjective w
      refine (Comorphism.IsSectionOf.imageUnitValue_smul U (p.app U r) w).trans ?_
      exact congrArg (· * _) (hρ.app_app U r)

/-- **On a quasi-coherent module the map is invertible.** -/
theorem isIso_imageTensorMap_app {M : A.Modules} (hM : isQuasicoherent A M) :
    IsIso ((imageTensorMap hρ).app M) := by
  refine isIso_of_bijective_totMap _ fun U => ?_
  let i : Inclusion Q := ⟨(p.base U, ρ.base U), hρ.base_le U⟩
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (hM i)
  let e := (TensorProduct.comm (A.ring (p.base U)) (Tot M (p.base U))
    (p.openFactor (imageFunctions ρ) U)).trans
    (TensorProduct.congr (factorEquiv hρ U) (LinearEquiv.refl _ _))
  have key (t : Tot M (p.base U) ⊗[A.ring (p.base U)] p.openFactor (imageFunctions ρ) U) :
      ρ.totEquiv M U (totMap U ((imageTensorMap hρ).app M)
        (p.tensorToPull (imageFunctions ρ) U M t)) =
      (extendedRestriction A i).app M (e t) := by
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact (map_zero ((extendedRestriction A i).app M).hom).symm
    | add t t' ht ht' =>
      simp only [map_add, ht, ht']
      exact (map_add ((extendedRestriction A i).app M).hom _ _).symm
    | tmul z w =>
      obtain ⟨w, rfl⟩ := (p.factorOf (imageFunctions ρ) U).surjective w
      exact totMap_imageTensorMap hρ M U z w
  have hb : Function.Bijective (p.tensorToPull (imageFunctions ρ) U M) :=
    (p.pullTensorTotEquiv (imageFunctions ρ) U M).bijective
  refine (Function.Bijective.of_comp_iff _ hb).1 ?_
  refine (Function.Bijective.of_comp_iff' (ρ.totEquiv M U).bijective _).1 ?_
  exact (congrArg Function.Bijective (funext key)).mpr (hi.comp e.bijective)

end StatementNotions.EquivariantSheaf

end
