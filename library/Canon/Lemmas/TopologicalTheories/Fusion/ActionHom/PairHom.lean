/-
Joining two alpha inductions as a module transformation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairEquation
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairNatural
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinModification

/-!
# Joining two alpha inductions as a module transformation

The inverse associativities `x ▷ (y ▷ m) ⟶ (x ⊗ y) ▷ m` with the comparisons of two successive
commutations with one are a module transformation from alpha induction at `y` and at `x` to
alpha induction at `x ⊗ y`: cancel the braiding with `x ⊗ y`.

* `FarTopology.Fusion.squareComm_pairComparison_id`: the comparison is natural in the point and
  the acting object.
* `FarTopology.Fusion.regularPairHom`: the module transformation on the regular module.
* `FarTopology.Fusion.algPairHom`: the module transformation on augmented objects.
* `FarTopology.Fusion.alphaPairHom`, `FarTopology.Fusion.isPairing_alphaPairHom`: it among the
  linear module endofunctors, a join of alpha induction.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

section Module

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  (A : ModuleTwoCategory MC M) {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- **The comparison is natural**, the two objects fixed. -/
theorem squareComm_pairComparison_id {a a' : C} {m m' : M} (x y : C) (γ : a ⟶ a') (z : m ⟶ m') :
    SquareComm
      (pasteNat (pasteNat (Twist.twistNat A β γ (𝟙 x) (A.actHom (𝟙 y) z))
          (A.actNat (idNat (𝟙 x)) (Twist.twistNat A β γ (𝟙 y) z)))
        (assocInvIdNat A x y (A.actHom γ z)))
      (pasteNat (A.actNat (idNat γ) (assocInvIdNat A x y z))
        (Twist.twistNat A β γ (𝟙 (MC.tensorObj x y)) z))
      (pairComparison A H a x y m).hom (pairComparison A H a' x y m').hom := by
  have h := squareComm_pairComparison A H γ (𝟙 x) (𝟙 y) z
  refine squareComm_of_lastLeg (A.actHomIso (MC.tensorIdIso x y) (Iso.refl _)).hom h
    ((LegsComm.refl _).pasteNat (legsComm_assocInvIdNat x y (A.actHom γ z))) ?_
  refine LegsComm.pasteNat (s := (A.actHomIso (Iso.refl γ)
    (A.actHomIso (MC.tensorIdIso x y) (Iso.refl z))).hom) ?_ ?_
  · refine LegsComm.of_eq (actNat_legsComm₂ (B := A) (idNat γ) (Iso.refl _)
      (A.actHomIso (MC.tensorIdIso x y) (Iso.refl z)) (legsComm_assocInvIdNat x y z)) ?_ rfl
    exact A.act.map₂_id _
  · refine LegsComm.of_eq (Twist.twistNat_legsComm A β (𝟙 γ) (MC.tensorIdIso x y).hom (𝟙 z))
      rfl ?_
    exact congrArg A.act.map₂ (Prod.ext rfl (A.act.map₂_id _))

end Module

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh31 : H.ShuffleThreeOne MB.pentagonator) (hsh22 : H.ShuffleTwoTwo MB.pentagonator) (x y : B)

/-- The naturality of alpha induction on the regular module is that of the commutation. -/
theorem regularAct_χNat_twist {c c' m m' : B} (f : c ⟶ c') (z : m ⟶ m') :
    (regularAct x H).χNat f z = Twist.twistNat (regular MB) β f (𝟙 x) z :=
  Iso.ext rfl

/-- **Joining two alpha inductions on the regular module.** -/
def regularPairHom :
    (regularAct y H).comp (regularAct x H) ⟶ regularAct (MB.tensorObj x y) H :=
  cancelTransformation (pairBraid H x y) (isEquivalence_pairBraid_app H x y)
    (pairTrans (regular MB) x y) (fun c m => pairComparison (regular MB) H c x y m)
    (fun {c c' m m'} f z => by
      have e₁ : ((regularAct y H).comp (regularAct x H)).χNat f z =
          pasteNat (Twist.twistNat (regular MB) β f (𝟙 x) ((regular MB).actHom (𝟙 y) z))
            ((regular MB).actNat (idNat (𝟙 x)) (Twist.twistNat (regular MB) β f (𝟙 y) z)) := by
        refine (ModuleTwoFunctor.comp_χNat (regularAct y H) (regularAct x H) f z).trans ?_
        exact congrArg₂ pasteNat (regularAct_χNat_twist H x f _)
          ((congrArg ((regular MB).actBy x).mapSquare (regularAct_χNat_twist H y f z)).trans
            ((regular MB).actBy_mapSquare x _))
      rw [e₁, regularAct_χNat_twist]
      exact squareComm_pairComparison_id (regular MB) H x y f z)
    (braidModuleTrans (MB.tensorObj x y) H) (braidSplitIso H x y)
    (fun c m => pairBraid_pairComparison H c m x y hsh31 hsh22)

variable {e : B} {a : e ⟶ e} {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a}

omit hsh31 hsh22 in
-- The pasting is compared with that of the regular module cell by cell.
set_option maxHeartbeats 1000000 in
/-- **The comparison on augmented objects is that of the regular module.** -/
theorem pairComparison_alg (c x y : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    pairComparison (algModule MB μ η) H c x y m =
      TransMonad.isoMk (pairComparison (regular MB) H c x y m.obj) := by
  have h : (pairPost (algModule MB μ η) H c x y m).hom =
      (pairPost (regular MB) H c x y m.obj).hom := by
    simp only [pairPost, hexagonSplit, hexagonJoined, joinCell, bicategoricalIsoComp,
      BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    rfl
  refine Iso.ext ((postcompEquivalenceOfIso (pairEndUnit (regular MB) x y c m.obj)
    (pairEndCounit (regular MB) x y c m.obj) _).functor.map_injective ?_)
  exact ((congrArg Iso.hom (pairComparison_whiskerRight (algModule MB μ η) H c x y m)).trans
    h).trans (congrArg Iso.hom (pairComparison_whiskerRight (regular MB) H c x y m.obj)).symm

-- The equations are checked against those of the regular module cell by cell.
set_option maxHeartbeats 400000 in
/-- **Joining two alpha inductions on augmented objects.** -/
def algPairHom : algPairing (μ := μ) (η := η) H x y where
  trans := pairTrans (algModule MB μ η) x y
  comparison c m := pairComparison (algModule MB μ η) H c x y m
  comparison_naturality {c c' m m'} f z := by
    have e₁ : ((algActFunctor (μ := μ) (η := η) H y).comp (algActFunctor H x)).χNat f z =
        pasteNat (Twist.twistNat (algModule MB μ η) β f (𝟙 x)
            ((algModule MB μ η).actHom (𝟙 y) z))
          ((algModule MB μ η).actNat (idNat (𝟙 x))
            (Twist.twistNat (algModule MB μ η) β f (𝟙 y) z)) := by
      refine (ModuleTwoFunctor.comp_χNat (algActFunctor H y) (algActFunctor H x) f z).trans ?_
      exact congrArg₂ pasteNat (algActFunctor_χNat H x f _)
        ((congrArg ((algModule MB μ η).actBy x).mapSquare (algActFunctor_χNat H y f z)).trans
          ((algModule MB μ η).actBy_mapSquare x _))
    rw [e₁, algActFunctor_χNat]
    exact squareComm_pairComparison_id (algModule MB μ η) H x y f z
  assoc_axiom c d m := by
    have h := (regularPairHom H hsh31 hsh22 x y).assoc_axiom c d m.obj
    simp only [pairComparison_alg H, bicategoricalComp, BicategoricalCoherence.iso,
      ActionData.actComp, ActionData.actHomIso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
    exact h
  unit_axiom m := by
    have h := (regularPairHom H hsh31 hsh22 x y).unit_axiom m.obj
    simp only [pairComparison_alg H, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom] at h ⊢
    exact h

variable (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k)

/-- **The join of alpha induction at two objects.** -/
def alphaPairHom :
    (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
        (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y) :=
  InducedBicategory.mkHom (algPairHom H hsh31 hsh22 x y)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- It is a join of alpha induction. -/
theorem isPairing_alphaPairHom :
    IsPairing H k hlin x y (alphaPairHom (μ := μ) (η := η) H hsh31 hsh22 x y k hlin) where
  trans_eq := rfl
  comparison_eq _ _ := HEq.rfl

end FarTopology.Fusion

end
