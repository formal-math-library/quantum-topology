/-
A join of alpha induction at two objects is an equivalence.
-/
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual

/-!
# Joins are equivalences

* `FarTopology.Fusion.IsPairing.isEquivalence`: a pairing is an equivalence in the endofunctors.
* `FarTopology.Fusion.isEquivalence_of_isPairing`: a tensor comparison of alpha induction whose
  components are pairings is an equivalence of transformations.
* `FarTopology.Fusion.pairingEquivalence`: the adjoint equivalence of the comparison made of
  pairings.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **A pairing is an equivalence.** -/
theorem IsPairing.isEquivalence {x y : B}
    {χ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
        (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)}
    (hχ : IsPairing H k hlin x y χ) : Bicategory.IsEquivalence χ :=
  LinearModuleEnd.isEquivalence_of_app χ fun m => by
    rw [hχ.trans_eq]
    exact ⟨(algModule MB μ η).assocApp x y m, ⟨(actCounit (algModule MB μ η) x y m).symm⟩,
      ⟨((algModule MB μ η).assocUnit x y m).symm⟩⟩

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **A tensor comparison made of pairings is an equivalence.** -/
theorem isEquivalence_of_isPairing
    {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
        (OppEnd.monoidal k (algModule MB μ η)).tensor ⟶
      MB.tensor.comp (alphaPseudo H k hlin)}
    (hχ : ∀ x y, IsPairing H k hlin x y (χ.app (x, y))) : Bicategory.IsEquivalence χ :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app χ fun p => (hχ p.1 p.2).isEquivalence

variable (H k hlin)
  (ψ : ∀ x y : B, (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
    (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y))
  (hψ : ∀ x y : B, IsPairing H k hlin x y (ψ x y))

/-- **The tensor comparison made of pairings as an adjoint equivalence**; its `hom` is that
comparison. -/
def pairingEquivalence :
    Bicategory.Equivalence
      (((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
        (OppEnd.monoidal k (algModule MB μ η)).tensor)
      (MB.tensor.comp (alphaPseudo H k hlin)) :=
  have h : Bicategory.IsEquivalence (pairingComparison H k hlin ψ hψ) :=
    isEquivalence_of_isPairing fun x y => hψ x y
  Bicategory.Equivalence.mkOfAdjointifyCounit h.choose_spec.1.some h.choose_spec.2.some

end FarTopology.Fusion

end
