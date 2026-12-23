/-
Joining successive 1-morphisms as an invertible module modification.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinLaw
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing

/-!
# The naturality of joining two actions of alpha induction

For `f : x ⟶ x'` and `g : y ⟶ y'` the cells that join `g` and then `f` form an invertible module
modification from acting by `g` and `f` and joining to joining and acting by `f ⊗ g`.

* `FarTopology.Fusion.joinModIso`: the modification.
* `FarTopology.Fusion.joinModIso_app`: its component is `joinNat`.
* `FarTopology.Fusion.joinNatCell`, `FarTopology.Fusion.cellApp_joinNatCell`: the same among
  the linear module endofunctors, the naturality of a tensor comparison made of pairings.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp)

/-- Merging and splitting the legs of three factors cancel. -/
theorem core_legCancel {D : Type*} [Bicategory D] {a b c b' : D} {p : a ⟶ b'} {q : b' ⟶ b}
    {r : b ⟶ c} {pq : a ⟶ b} {z z' t : a ⟶ c} (M₁ : p ≫ q ≅ pq) (M₂ : pq ≫ r ≅ z)
    (Z : z ⟶ z') (M₃ : t ≅ z') :
    ((M₂.inv ≫ M₁.inv ▷ r ≫ (p ≫ q) ◁ 𝟙 r) ≫ M₁.hom ▷ r ≫ M₂.hom ≫ Z ≫ M₃.inv) ≫ M₃.hom =
      Z := by
  simp

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  {x x' y y' : B} (f : x ⟶ x') (g : y ⟶ y')

/-- The naturality of alpha induction is that of the commutation at an identity. -/
theorem algActFunctor_χNat (x : B) {c c' : B} {m m' : (endMonad MB.toTensorAssociator μ η).Alg}
    (h : c ⟶ c') (z : m ⟶ m') :
    (algActFunctor H x).χNat h z = Twist.twistNat (algModule MB μ η) β h (𝟙 x) z :=
  Iso.ext rfl

variable (χ : algPairing (μ := μ) (η := η) H x y) (χ' : algPairing (μ := μ) (η := η) H x' y')
  (hχ : χ.trans = pairTrans (algModule MB μ η) x y)
  (hχ' : χ'.trans = pairTrans (algModule MB μ η) x' y')
  (cχ : ∀ c m, (χ.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x y m).hom)
  (cχ' : ∀ c m, (χ'.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x' y' m).hom)

-- The five squares are compared with the plain ones up to unfolding the module transformations.
set_option maxHeartbeats 400000 in
/-- **Joining successive 1-morphisms as a module modification.** -/
def joinModIso :
    hcompTransformation (algActHom H g) (algActHom H f) ≫ χ' ≅
      χ ≫ algActHom H (MB.tensorHom f g) := by
  obtain ⟨t, κ, n₁, a₁, u₁⟩ := χ
  obtain ⟨t', κ', n₂, a₂, u₂⟩ := χ'
  change t = pairTrans (algModule MB μ η) x y at hχ
  change t' = pairTrans (algModule MB μ η) x' y' at hχ'
  subst hχ hχ'
  replace cχ : ∀ c m, κ c m = pairComparison (algModule MB μ η) H c x y m :=
    fun c m => Iso.ext (eq_of_heq (cχ c m))
  replace cχ' : ∀ c m, κ' c m = pairComparison (algModule MB μ η) H c x' y' m :=
    fun c m => Iso.ext (eq_of_heq (cχ' c m))
  refine ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => joinNat (algModule MB μ η) f g m)
      fun {m m'} z => ?_)
    (isModuleModification_of_legsComm _ fun c m => ?_)
  · simp only [comp_trans]
    exact squareComm_joinNat (algModule MB μ η) f g z
  · let A := algModule MB μ η
    let χ₁ : algPairing (μ := μ) (η := η) H x y := ⟨pairTrans A x y, κ, n₁, a₁, u₁⟩
    let χ₂ : algPairing (μ := μ) (η := η) H x' y' := ⟨pairTrans A x' y', κ', n₂, a₂, u₂⟩
    let P := postTransformation (algActHom (μ := μ) (η := η) H g) (algActFunctor H x)
    let Q := preTransformation (algActFunctor (μ := μ) (η := η) H y') (algActHom H f)
    have e₁ : comparisonSquare P c m = innerTwist A g β c m :=
      (postSquare_eq _ _ c m).trans (congrArg₂ pasteNat (algActFunctor_χNat H x _ _)
        (congrArg (fun t => (A.actBy x).mapSquare (Iso.symm t)) (algActHom_comparison H g c m)))
    have e₂ : comparisonSquare Q c m = outerTwist A β c m f y' :=
      (preSquare_eq _ _ c m).trans
        (congrArg₂ pasteNat (congrArg Iso.symm (algActHom_comparison H f c _)) rfl)
    have h₁ := legsComm_of_eq_squares (legsComm_compSquare P Q c m) rfl
      (congrArg₂ sqVPaste e₁ e₂)
    have hL := ((legsComm_compSquare (P ≫ Q) χ₂ c m).comp
      (legsComm_of_eq_squares (h₁.sqVPaste (LegsComm.refl (comparisonSquare χ₂ c m))) rfl
        (congrArg (sqVPaste _) (congrArg Iso.symm (cχ' c m))))).comp
          (legsComm_joinLaw A f g c m H)
    have hR := LegsComm.inv
      (A.mergeRight c (χ₁.trans.app m) ((algActHom H (MB.tensorHom f g)).trans.app m)).symm
      (Iso.refl _)
      (legsComm_of_eq_squares
        (legsComm_compSquare χ₁ (algActHom (μ := μ) (η := η) H (MB.tensorHom f g)) c m) rfl
        (congrArg₂ sqVPaste (congrArg Iso.symm (cχ c m))
          (congrArg Iso.symm (algActHom_comparison H (MB.tensorHom f g) c m))))
    refine LegsComm.of_eq (hL.comp hR) ?_ ?_
    · exact core_legCancel (A.mergeRight c (P.trans.app m) (Q.trans.app m))
        (A.mergeRight c ((P ≫ Q).trans.app m) (χ₂.trans.app m))
        (A.actHomIso (Iso.refl (𝟙 c)) (joinNat A f g m)).hom
        (A.mergeRight c (χ₁.trans.app m) ((algActHom H (MB.tensorHom f g)).trans.app m))
    · refine (Category.comp_id _).trans ?_
      erw [id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
      exact Category.id_comp _

/-- The component of the modification. -/
theorem joinModIso_app (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (joinModIso H f g χ χ' hχ hχ' cχ cχ').hom.1.as.app m ≍
      (joinNat (algModule MB μ η) f g m).hom := by
  obtain ⟨t, κ, n₁, a₁, u₁⟩ := χ
  obtain ⟨t', κ', n₂, a₂, u₂⟩ := χ'
  change t = pairTrans (algModule MB μ η) x y at hχ
  change t' = pairTrans (algModule MB μ η) x' y' at hχ'
  subst hχ hχ'
  rfl

variable {H} {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}
  {ψ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)}
  {ψ' : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y') ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x' y')}

/-- **Two pairings commute with a pair of 1-morphisms up to joining them.** -/
def joinNatCell (hψ : IsPairing H k hlin x y ψ) (hψ' : IsPairing H k hlin x' y' ψ') :
    (OppEnd.monoidal k (algModule MB μ η)).tensorHom ((alphaPseudo H k hlin).map f)
        ((alphaPseudo H k hlin).map g) ≫ ψ' ≅
      ψ ≫ (alphaPseudo H k hlin).map (MB.tensorHom f g) :=
  InducedBicategory.isoMk (joinModIso H f g ψ.hom ψ'.hom hψ.trans_eq hψ'.trans_eq
    hψ.comparison_eq hψ'.comparison_eq)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The component of the cell. -/
theorem cellApp_joinNatCell (hψ : IsPairing H k hlin x y ψ) (hψ' : IsPairing H k hlin x' y' ψ')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η) (joinNatCell f g hψ hψ').hom m ≍
      (joinNat (algModule MB μ η) f g m).hom :=
  joinModIso_app H f g ψ.hom ψ'.hom hψ.trans_eq hψ'.trans_eq hψ.comparison_eq
    hψ'.comparison_eq m

end FarTopology.Fusion

end
