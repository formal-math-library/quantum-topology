/-
The cancelled commutation of two actions of alpha induction as a modification.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cancel
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinModification
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftNatural

/-!
# Commuting and then cancelling, as a modification

Alpha induction at `x` passed by `b` and followed by joining `x` and `b` is joining `b` and `x`
followed by the action of the braiding, naturally in the point.

* `FarTopology.Fusion.braidCancel_squareComm_id`: naturality in the point.
* `FarTopology.Fusion.braidCancelIso`: the modification.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

/-- The comparison is natural in the point, the unit legs being read as identities. -/
theorem braidCancel_squareComm_id {C M : Type*} [Bicategory C] {MC : MonoidalBicategory C}
    [Bicategory M] (A : ModuleTwoCategory MC M) (β : Braiding MC.toTensorAssociator) (b x : C)
    {m m' : M} (y : m ⟶ m') :
    SquareComm (pasteNat (Twist.twistNat A β (𝟙 b) (𝟙 x) y) (assocInvIdNat A x b y))
      (pasteNat (assocInvIdNat A b x y) (A.actNat (idNat (β.bApp b x)).symm (idNat y)))
      (braidCancel A β b x m).hom (braidCancel A β b x m').hom :=
  SquareComm.of_legsComm_iso (Iso.refl _) (A.actHomIso (MC.tensorIdIso x b) (Iso.refl y))
    ((LegsComm.refl _).pasteNat (legsComm_assocInvIdNat x b y))
    ((legsComm_assocInvIdNat b x y).pasteNat (legsComm_actNat_bNat_id A β b x y))
    (braidCancel_squareComm A β (𝟙 b) (𝟙 x) y)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- **Commuting and then cancelling, as a modification.** -/
def braidCancelIso (b x : B) :
    passTrans (algActFunctor (μ := μ) (η := η) H x) b ≫ pairTrans (algModule MB μ η) x b ≅
      pairTrans (algModule MB μ η) b x ≫ (curryPseudo (algModule MB μ η).act).map (β.bApp b x) :=
  Pseudofunctor.StrongTrans.isoMk (fun m => braidCancel (algModule MB μ η) β b x m)
    fun {m m'} y => by
      have h := braidCancel_squareComm_id (algModule MB μ η) β b x y
      rw [← algActFunctor_χNat H x (𝟙 b) y] at h
      exact h

end FarTopology.Fusion

end
