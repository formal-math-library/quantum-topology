/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.ClassicalLanglands.SixOperations.Centre
import Canon.Lemmas.LanglandsSatake.Fibre.TensorUnit
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PullbackTensors
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ScalarEndomorphisms
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Natural endomorphisms of inverse images are constants

Let `f` go from an irreducible smooth scheme to a smooth one over an algebraically closed field of
characteristic zero. A natural endomorphism of the inverse image of D-modules along `f` is
multiplication by a constant: it is one on the functions, and this value determines it. The same
holds for tensor products of several such inverse images, as functors of several D-modules.

## Main results

* `SatakeTheory.hasScalarEndomorphisms_modulePullback`
* `SatakeTheory.HasScalarEndomorphisms.tensorPullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsSatake TensorProduct

namespace SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule

/-- A map that an isomorphism takes to a scalar is this scalar. -/
theorem eq_smul_id_of_iso {k B : Type*} [CommRing k] [Category* B] [Preadditive B] [Linear k B]
    {a b : B} (e : a ≅ b) {g : a ⟶ a} {c : k} (h : e.inv ≫ g ≫ e.hom = c • 𝟙 b) : g = c • 𝟙 a := by
  rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, h]
  simp

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The endomorphisms of the functions on an irreducible smooth scheme are the constants. -/
theorem exists_eq_smul_id_functions [IsAlgClosed k] [Smooth Z.hom] [IrreducibleSpace Z.left]
    (f : structureModule Z ⟶ structureModule Z) : ∃ c : k, f = c • 𝟙 (structureModule Z) := by
  obtain ⟨hq, _⟩ := isSimpleDModule_structureModule Z
  have : IsIntegral Z.left := isIntegral_of_smooth (X := Z)
  obtain ⟨U, hzU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem Z (Classical.arbitrary Z.left)
  have : Nonempty U := ⟨⟨_, hzU⟩⟩
  let a : Γ(Z.left, U) := f.val.app (op U) (1 : Γ(Z.left, U))
  have ha (i : Fin n) : c.deriv i a = 0 := by
    let P : (differentialOperatorSheaf Z).obj.obj (op U) := (differentialFrameOn Z hU c).op i
    refine (differentialFrameOn_op_apply Z hU c i a).symm.trans ?_
    refine ((f.val.app (op U)).hom.map_smul P (1 : Γ(Z.left, U))).symm.trans ?_
    refine (congrArg (f.val.app (op U)) ?_).trans (map_zero _)
    exact (differentialFrameOn_op_apply Z hU c i 1).trans (Derivation.map_one_eq_zero _)
  obtain ⟨r, hr⟩ := c.exists_algebraMap_eq_of_deriv_eq_zero ha
  refine ⟨r, by_contra fun hne => ?_⟩
  let g : (⟨_, hq⟩ : DModule Z) ⟶ ⟨_, hq⟩ := ObjectProperty.homMk (f - r • 𝟙 (structureModule Z))
  have : IsIso g := isIso_of_hom_simple fun h => hne (sub_eq_zero.1 (congrArg (fun q => q.hom) h))
  have h₀ : (f - r • 𝟙 (structureModule Z)).val.app (op U) (1 : Γ(Z.left, U)) = 0 := by
    refine sub_eq_zero.2 (hr.symm.trans ?_)
    refine (Algebra.algebraMap_eq_smul_one (A := Γ(Z.left, U)) r).trans ?_
    exact (constantSmul_app r (𝟙 (structureModule Z)) (op U) _).symm
  exact one_ne_zero (α := Γ(Z.left, U)) <|
    (congr(($(IsIso.hom_inv_id g)).hom.val.app (op U) (1 : Γ(Z.left, U)))).symm.trans
      ((congrArg ((inv g).hom.val.app (op U)) h₀).trans (map_zero _))

section Natural

variable [Smooth X.hom] [X.left.IsSeparated]
  {T T' : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)} {f : Z.left → X.left}

/-- **Natural maps between functors that are tensor products on stalks** vanish if they do for the
functions. -/
theorem natTrans_eq_zero_of_functions (hT : ∀ z, IsTensorAt T (f z) z)
    (hT' : ∀ z, IsTensorAt T' (f z) z)
    (δ : (isQuasicoherentDModule X).ι ⋙ T ⟶ (isQuasicoherentDModule X).ι ⋙ T')
    (h₀ : δ.app (DModule.structureSheaf X) = 0) : δ = 0 := by
  refine NatTrans.ext (funext fun M => SheafOfModules.hom_ext_stalkAb fun z => ?_)
  refine ConcreteCategory.hom_ext _ _ fun t => ?_
  have h0 (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (t : dStalk M z) :
      stalkLinearMap (0 : M ⟶ N) z t = 0 := by
    obtain ⟨U, hU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf t
    exact (stalkLinearMap_germ _ hU m).trans (map_zero _)
  exact (stalkLinearMap_app_eq_zero (hT z) (hT' z) δ
    (fun t => (congrArg (fun g => stalkLinearMap g z t) h₀).trans (h0 _ _ t)) M t).trans
      (h0 _ _ t).symm

/-- The same for composites. -/
theorem natTrans_comp_eq_zero_of_functions {B : Type*} [Category* B]
    {S : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ B}
    {S' : B ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hS : ∀ z, IsTensorAt (S ⋙ S') (f z) z)
    (δ : ((isQuasicoherentDModule X).ι ⋙ S) ⋙ S' ⟶ ((isQuasicoherentDModule X).ι ⋙ S) ⋙ S')
    (h₀ : δ.app (DModule.structureSheaf X) = 0) : δ = 0 :=
  natTrans_eq_zero_of_functions hS hS δ h₀

end Natural

variable [Smooth X.hom] [X.left.IsSeparated] [Smooth Y.hom] [Y.left.IsSeparated] [Smooth Z.hom]

/-- **Natural endomorphisms of inverse images are constants.** -/
theorem hasScalarEndomorphisms_modulePullback [IsAlgClosed k] [IrreducibleSpace Z.left]
    (f : Z ⟶ X) : HasScalarEndomorphisms k ((isQuasicoherentDModule X).ι ⋙ modulePullback f) := by
  intro r
  let e : (modulePullback f).obj (structureModule X) ≅ structureModule Z :=
    transferPullbackEvalIso f
  obtain ⟨c, hc⟩ := exists_eq_smul_id_functions
    (e.inv ≫ r.app (DModule.structureSheaf X) ≫ e.hom)
  refine ⟨c, sub_eq_zero.1 (natTrans_eq_zero_of_functions (isTensorAt_modulePullback f)
    (isTensorAt_modulePullback f) (r - c • 𝟙 ((isQuasicoherentDModule X).ι ⋙ modulePullback f))
    (sub_eq_zero.2 ?_))⟩
  exact eq_smul_id_of_iso e hc

/-- **Tensor products with inverse images keep the endomorphisms.** -/
theorem HasScalarEndomorphisms.tensorPullback {A : Type*} [Category* A]
    {T : A ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z)} (h : HasScalarEndomorphisms k T)
    (f : Z ⟶ X) : HasScalarEndomorphisms k
      (T.prod ((isQuasicoherentDModule X).ι ⋙ modulePullback f) ⋙ tensorModules Z) :=
  h.prod_comp (DModule.structureSheaf X) (tensorFunctorUnit ≪≫
    (tensorFunctor Z).flip.mapIso (transferPullbackEvalIso f).symm) fun P δ hδ =>
      natTrans_comp_eq_zero_of_functions (isTensorAt_tensorPullback f P) δ hδ

end SatakeTheory
