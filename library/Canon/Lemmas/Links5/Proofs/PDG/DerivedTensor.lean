/-
Derived tensor products over the ground field and over an algebra.
-/
import Canon.Lemmas.Links5.Proofs.PDG.TensorFunctor
import Canon.Lemmas.PDG.Box.Functor
import Canon.Published5.PDGDerivedTensorMap
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Derived tensor functors over the ground field and over an algebra

For a p-DG module `P` over `A` the proofs use the functor `V ↦ P ⊗ V` of derived categories, the
tensor product being over the ground field, so that no resolution is needed. It is the derived
tensor functor of the bimodule `P ⊗ B`.

## Main definitions

* `Links5.derivedTensorIso P B`: the derived tensor functor of `P ⊗ B` is `P ⊗ -`.
-/

noncomputable section

open CategoryTheory

namespace Links5

open PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  (P : PDG.Mod A) (B : Alg k p δ)

/-- The derived functor of `V ↦ P ⊗ V` on a module is its value on the module. -/
def derivedTensorFac : derivedQ B ⋙ P.derivedTensor ≅ P.homotopyTensor (B := B) ⋙ derivedQ A :=
  Localization.fac _ P.homotopyTensor_inverts _

instance : (P.derivedTensor (B := B)).IsLeftDerivedFunctor (derivedTensorFac P B).hom
    (quasiIso B) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ _

/-- The derived functor of `V ↦ P ⊗ V` is the derived tensor functor of the bimodule `P ⊗ B`. -/
def derivedTensorIso :
    Published5.PDG.derivedTensor (extendRight P B) ≅ P.derivedTensor (B := B) :=
  Functor.leftDerivedNatIso _ _ (Published5.PDG.derivedTensorCounit (extendRight P B))
    (derivedTensorFac P B).hom (quasiIso B)
    (Functor.isoWhiskerRight (homotopyTensorIso P B) (derivedQ A))

/-- On a module the isomorphism is the one of the tensor products. -/
theorem derivedTensorIso_hom_app (V : HomotopyCategory B) :
    (derivedTensorIso P B).hom.app ((derivedQ B).obj V) ≫ (derivedTensorFac P B).hom.app V =
      (Published5.PDG.derivedTensorCounit (extendRight P B)).app V ≫
        (derivedQ A).map ((homotopyTensorIso P B).hom.app V) :=
  Functor.leftDerivedNatTrans_app _ _ _ _ (quasiIso B) _ _

variable {P} {Q : PDG.Mod A}

/-- The morphism `f ⊗ 1` of bimodules. -/
def extendRightMap (f : P ⟶ Q) : extendRight P B ⟶ extendRight Q B :=
  (PDG.Mod.boxLeft (PDG.Mod.regular (Published5.PDG.opposite B))).map f

variable {f : P ⟶ Q}

/-- It is a quasi-isomorphism if `f` is one. -/
theorem isQuasiIso_extendRightMap (hf : IsQuasiIso f) : IsQuasiIso (extendRightMap B f) :=
  PDG.Mod.isQuasiIso_boxLeft hf

/-- The maps of functors of homotopy categories that `f` and `f ⊗ 1` give agree. -/
theorem homotopyTensorMap_comm (f : P ⟶ Q) (V : PDG.Mod B) :
    (Published5.PDG.homotopyTensorMap (extendRightMap B f)).app ((toHomotopy B).obj V) ≫
        (homotopyTensorIso Q B).hom.app ((toHomotopy B).obj V) =
      (homotopyTensorIso P B).hom.app ((toHomotopy B).obj V) ≫
        (toHomotopy A).map (PDG.Mod.rTensorHom f V) :=
  have h : (Published5.PDG.tensorFunctor.map (extendRightMap B f)).app V ≫ (tensorIso Q V).hom =
      (tensorIso P V).hom ≫ PDG.Mod.rTensorHom f V :=
    extendRight_tensor_hom_ext fun _ _ => rfl
  ((toHomotopy A).map_comp _ _).symm.trans
    ((congrArg (toHomotopy A).map h).trans ((toHomotopy A).map_comp _ _))

/-- The isomorphism of derived functors that a quasi-isomorphism gives in the proofs, on a
module. -/
theorem derivedTensorMapIso_hom_app (hf : IsQuasiIso f) (V : HomotopyCategory B) :
    (PDG.Mod.derivedTensorMapIso hf).hom.app ((derivedQ B).obj V) ≫
        (derivedTensorFac Q B).hom.app V =
      (derivedTensorFac P B).hom.app V ≫ (PDG.Mod.homotopyTensorMap f).app V := by
  have h := Localization.liftNatTrans_app (derivedQ B) (quasiIso B) (P.homotopyTensor ⋙ derivedQ A)
    (Q.homotopyTensor ⋙ derivedQ A) P.derivedTensor Q.derivedTensor (PDG.Mod.homotopyTensorMap f) V
  refine (congrArg (· ≫ (derivedTensorFac Q B).hom.app V) h).trans ?_
  simp only [Category.assoc]
  have h' : (Localization.Lifting.iso (derivedQ B) (quasiIso B) (Q.homotopyTensor ⋙ derivedQ A)
    Q.derivedTensor).inv.app V ≫ (derivedTensorFac Q B).hom.app V = 𝟙 _ :=
      (derivedTensorFac Q B).inv_hom_id_app V
  rw [h', Category.comp_id]
  rfl

/-- The isomorphism of derived functors that a quasi-isomorphism `f` gives in the proofs is the one
that the quasi-isomorphism `f ⊗ 1` of bimodules gives. -/
theorem derivedTensorMapIso_comm (hf : IsQuasiIso f) :
    (Published5.PDG.derivedTensorMapIso (extendRightMap B f) (isQuasiIso_extendRightMap B hf)).1 ≪≫
        derivedTensorIso Q B =
      derivedTensorIso P B ≪≫ PDG.Mod.derivedTensorMapIso hf := by
  refine Iso.ext (Localization.natTrans_ext (derivedQ B) (quasiIso B) fun V => ?_)
  refine (cancel_mono ((derivedTensorFac Q B).hom.app V)).1 ?_
  have h₁ : (Published5.PDG.derivedTensorMap (extendRightMap B f)).app ((derivedQ B).obj V) ≫
      (Published5.PDG.derivedTensorCounit (extendRight Q B)).app V =
        (Published5.PDG.derivedTensorCounit (extendRight P B)).app V ≫
          (derivedQ A).map ((Published5.PDG.homotopyTensorMap (extendRightMap B f)).app V) :=
    Published5.PDG.derivedTensorMap_app _ V
  have h₂ := ((derivedQ A).map_comp _ _).symm.trans
    ((congrArg (derivedQ A).map (homotopyTensorMap_comm B f V.as)).trans
      ((derivedQ A).map_comp _ _))
  change ((Published5.PDG.derivedTensorMap (extendRightMap B f)).app ((derivedQ B).obj V) ≫
      (derivedTensorIso Q B).hom.app ((derivedQ B).obj V)) ≫ (derivedTensorFac Q B).hom.app V =
    ((derivedTensorIso P B).hom.app ((derivedQ B).obj V) ≫
      (PDG.Mod.derivedTensorMapIso hf).hom.app ((derivedQ B).obj V)) ≫
        (derivedTensorFac Q B).hom.app V
  rw [Category.assoc, Category.assoc, derivedTensorIso_hom_app, derivedTensorMapIso_hom_app,
    reassoc_of% h₁, reassoc_of% (derivedTensorIso_hom_app P B V)]
  exact congrArg _ h₂

end Links5
