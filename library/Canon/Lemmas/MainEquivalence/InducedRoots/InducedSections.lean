import Canon.Lemmas.MainEquivalence.InducedRoots.BundleSections
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointSections

/-!
# Sections of the bundles of an induced torsor

A map of torsors along a homomorphism of groups identifies the sections of the bundle of a
representation of the second group with those of its restriction to the first, naturally in both
torsors.

## Main definitions

* `MainEquivalence.inducedEquiv`: the isomorphism of sections on a punctured disc.
* `MainEquivalence.inducedMap`: adjoint sections with values in a part of the Lie algebra.

## Main results

* `MainEquivalence.pullback_inducedMap`: these maps commute with restriction.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} (V : FDComod.{u, u} k H₂)

variable (φ) in
/-- The restricted representation has the same vectors. -/
theorem coact_restrict_refl (v : V) :
    (AlgHom.id k H₁).toLinearMap.lTensor (V.restrict φ.toCoalgHom)
        ((V.restrict φ.toCoalgHom).coact (LinearEquiv.refl k V v)) =
      (LinearEquiv.refl k V).toLinearMap.rTensor H₁
        ((φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor V (V.coact v)) := by
  rw [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearEquiv.refl_toLinearMap,
    LinearMap.rTensor_id]
  rfl

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P' : SchemeTorsor (hopfGroup k H₁) (testScheme (functionsFunctor.obj D))}
  {P : SchemeTorsor (hopfGroup k H₂) (testScheme (functionsFunctor.obj D))}
  (w : TorsorMapAlong φ P' P)

/-- The restriction of bundles along a map of torsors. -/
def restrictBundle : P.associatedBundle V ⟶ P'.associatedBundle (V.restrict φ.toCoalgHom) :=
  inducedHom _ P.proj.left P'.proj.left P.schemeAct P.schemeAct_proj P'.schemeAct P'.schemeAct_proj
    w.hom.left w.left_proj (AlgHom.id k H₁) (φ : H₂ →ₐ[k] H₁) w.changeFactor_comp
    (V' := V.restrict φ.toCoalgHom) (LinearEquiv.refl k V) (coact_restrict_refl φ V)
    Function.injective_id

instance : IsIso (restrictBundle V w) :=
  isIso_inducedHom _ P.proj.left P'.proj.left P.schemeAct P.schemeAct_proj P'.schemeAct
    P'.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H₁) (φ : H₂ →ₐ[k] H₁) w.changeFactor_comp
    (V' := V.restrict φ.toCoalgHom) (LinearEquiv.refl k V) (coact_restrict_refl φ V)
    Function.injective_id P.isTorsorAction P'.isTorsorAction

/-- **Sections of the bundles of an induced torsor**, restricted to the first torsor. -/
def inducedEquiv : BundleSections V D P ≃ₗ[functionsFunctor.obj D]
    BundleSections (V.restrict φ.toCoalgHom) D P' where
  toFun := (restrictBundle V w).app ⊤
  invFun := (inv (restrictBundle V w)).app ⊤
  map_add' := map_add ((restrictBundle V w).app ⊤).hom
  map_smul' _ s := Scheme.Modules.Hom.app_smul (restrictBundle V w) _ s
  left_inv s := app_app_of_comp_eq_id (IsIso.hom_inv_id (restrictBundle V w)) s
  right_inv s := app_app_of_comp_eq_id (IsIso.inv_hom_id (restrictBundle V w)) s

/-- The values of a restricted section are those of the section at the image. -/
theorem val_inducedEquiv (s : BundleSections V D P) :
    (inducedEquiv V w s).val = (totalAlong w).toLinearMap.rTensor V s.val :=
  rfl

variable {f : D ⟶ D'}
  {Q' : SchemeTorsor (hopfGroup k H₁) (testScheme (functionsFunctor.obj D'))}
  {Q : SchemeTorsor (hopfGroup k H₂) (testScheme (functionsFunctor.obj D'))}
  (v : TorsorMapAlong φ Q' Q)
  (m' : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) Q' P')
  (m : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) Q P)
  (h : m'.hom ≫ w.hom = v.hom ≫ m.hom)

include h in
/-- **It commutes with restriction.** -/
theorem pullback_inducedEquiv (s : BundleSections V D P) :
    BundleSections.pullback f m' (inducedEquiv V w s) =
      inducedEquiv V v (BundleSections.pullback f m s) := by
  refine BundleSections.ext ?_
  rw [BundleSections.val_pullback, val_inducedEquiv, val_inducedEquiv, BundleSections.val_pullback]
  refine (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans
    (Eq.trans ?_ (LinearMap.rTensor_comp_apply _ _ _ _))
  rw [← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap, totalMap_comp_totalAlong w v m' m h]

variable [Algebra.FiniteType k H₂]

/-- The adjoint sections of an induced torsor, restricted to the first torsor. -/
def inducedAdjoint : DiscSections D P ≃ₗ[functionsFunctor.obj D]
    BundleSections ((HopfAlgebra.adjointComodule k H₂).restrict φ.toCoalgHom) D P' :=
  BundleSections.ofAdjoint ≪≫ₗ inducedEquiv (HopfAlgebra.adjointComodule k H₂) w

include h in
/-- It commutes with restriction. -/
theorem pullback_inducedAdjoint (s : DiscSections D P) :
    BundleSections.pullback f m' (inducedAdjoint w s) =
      inducedAdjoint v (DiscSections.pullback f m s) :=
  pullback_inducedEquiv _ w v m' m h (BundleSections.ofAdjoint s)

variable {W : FDComod.{u, u} k H₁}
  (ι : W ⟶ (HopfAlgebra.adjointComodule k H₂).restrict φ.toCoalgHom)

/-- The adjoint sections of an induced torsor with values in a part of the Lie algebra. -/
def inducedMap : BundleSections W D P' →ₗ[functionsFunctor.obj D] DiscSections D P :=
  (inducedAdjoint w).symm.toLinearMap ∘ₗ BundleSections.map ι

theorem inducedAdjoint_inducedMap (x : BundleSections W D P') :
    inducedAdjoint w (inducedMap w ι x) = BundleSections.map ι x :=
  (inducedAdjoint w).apply_symm_apply _

include h in
/-- **Sections with values in a part of the Lie algebra commute with restriction.** -/
theorem pullback_inducedMap (x : BundleSections W D P') :
    DiscSections.pullback f m (inducedMap w ι x) =
      inducedMap v ι (BundleSections.pullback f m' x) := by
  refine (inducedAdjoint v).injective ?_
  rw [inducedAdjoint_inducedMap, ← BundleSections.pullback_map, ← inducedAdjoint_inducedMap w,
    pullback_inducedAdjoint w v m' m h]

end MainEquivalence
