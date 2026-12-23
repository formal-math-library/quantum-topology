/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.PairSections

/-!
# Sections of the tensor product of D-modules over the base

Let `K` be a complex of D-modules in degree zero.  Near a point of an affine open set `U` the
sections of degree zero of the tensor product over the field of `K` and `L` come from tensors of
sections over `U`, up to the functions invertible at the point.  The pairs of operators act on these
tensors through the factors.

## Main statements

* `SatakeTheory.SixOperations.externalAction_pairSections`
* `SatakeTheory.SixOperations.exists_basicOpen_pairSections`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct HomologicalComplex
open AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakeTheory.SixOperations

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The operators act on the sections, a vector space. -/
@[implicit_reducible]
def operatorsLinearSections (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) : Module (differentialOperatorsOn X U) ((linearSections X U).obj M) :=
  (M.val.obj (op U)).isModule

attribute [local instance] operatorsLinearSections

/-- The constants act as operators. -/
theorem isScalarTower_operatorsLinearSections
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    IsScalarTower k (differentialOperatorsOn X U) ((linearSections X U).obj M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] isScalarTower_operatorsLinearSections

/-- The action of a function on the sections. -/
def functionAction (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    Γ(X.left, U) →* Module.End k ((linearSections X U).obj M) :=
  ((Algebra.lsmul k k ((linearSections X U).obj M)).toRingHom.comp (mulOn X U)).toMonoidHom

/-- The functions invertible at a point of `U`. -/
def invertibleAt (U : X.left.Opens) (x : X.left) : Submonoid Γ(X.left, U) where
  carrier := {f | x ∈ U → x ∈ X.left.basicOpen f}
  one_mem' hx := by rwa [X.left.basicOpen_of_isUnit isUnit_one]
  mul_mem' hf hg hx := by rw [X.left.basicOpen_mul]; exact ⟨hf hx, hg hx⟩

section Sections

variable {U V : X.left.Opens}

/-- Functions act on restrictions by their restrictions. -/
theorem restrict_functionAction (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (h : V ≤ U)
    (f : Γ(X.left, U)) :
    ((linearRestrict h).app M).hom ∘ₗ functionAction M U f =
      functionAction M V (restrictSections X h f) ∘ₗ ((linearRestrict h).app M).hom :=
  LinearMap.ext fun m => (M.val.map_smul (homOfLE h).op (mulOn X U f) m).trans
    (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op V) =>
      r • (M.val.map (homOfLE h).op m : M.val.obj (op V))) (restrictOperators_mulOn h f))

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
  (hU : IsAffineOpen U) {x : X.left} {g : Γ(X.left, U)} (hg : x ∈ X.left.basicOpen g)
include hM hU hg

/-- Sections over a basic open set come from `U`, up to functions invertible at a point of it. -/
theorem exists_linearRestrict_eq (y : (linearSections X (X.left.basicOpen g)).obj M) :
    ∃ (s : invertibleAt U x) (m : (linearSections X U).obj M),
      ((linearRestrict (X.left.basicOpen_le g)).app M).hom m =
        functionAction M _ (restrictSections X (X.left.basicOpen_le g) s.1) y := by
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g y
  refine ⟨⟨g, fun _ => hg⟩ ^ j, t, ht.trans ?_⟩
  exact congrArg (fun f => functionAction M _ f y) (map_pow (restrictSections X _) g j).symm

/-- Sections vanishing on a basic open set are killed by a function invertible at a point of it. -/
theorem exists_functionAction_eq_zero (m : (linearSections X U).obj M)
    (hm : ((linearRestrict (X.left.basicOpen_le g)).app M).hom m = 0) :
    ∃ s : invertibleAt U x, functionAction M U s.1 m = 0 := by
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero hM hU g m hm
  refine ⟨⟨g, fun _ => hg⟩ ^ j, ?_⟩
  exact hj

end Sections

section Pairs

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
  {U V : X.left.Opens}

/-- Tensors of sections in degree zero. -/
abbrev SectionsPair (U : X.left.Opens) : Type u :=
  (linearSections X U).obj (K.X 0) ⊗[k] (linearSections X U).obj (L.X 0)

/-- Tensors of sections as sections of the tensor product. -/
def pairSections (U : X.left.Opens) : SectionsPair K L U →ₗ[k] (externalSections K L U).X 0 :=
  tensorZero (linearComplex K U) (linearComplex L U)

/-- Maps of the factors, on tensors of sections. -/
theorem externalHom_pairSections (σ τ : linearSections X U ⟶ linearSections X V)
    (z : SectionsPair K L U) :
    (externalHom K L σ τ).f 0 (pairSections K L U z) =
      pairSections K L V (TensorProduct.map (σ.app (K.X 0)).hom (τ.app (L.X 0)).hom z) :=
  tensorHom_tensorZero ((NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app L) z

/-- Pairs of operators act through the factors. -/
theorem externalAction_pairSections (E : BiOperators X U) (z : SectionsPair K L U) :
    externalAction K L U 0 E (pairSections K L U z) = pairSections K L U
      (DifferentialFrame.externalEnd k (differentialOperatorsOn X U) (differentialOperatorsOn X U)
        ((linearSections X U).obj (K.X 0)) ((linearSections X U).obj (L.X 0)) E z) := by
  induction E using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add E E' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul P Q =>
    rw [externalAction_tmul]
    exact externalHom_pairSections K L _ _ z

/-- A function on both factors acts through the factors. -/
theorem pairSections_functionAction (h : V ≤ U) (f : Γ(X.left, U)) (t : SectionsPair K L V) :
    externalAction K L V 0 (restrictBiOperators X h (mulOn X U f ⊗ₜ[k] mulOn X U f))
      (pairSections K L V t) = pairSections K L V (TensorProduct.map
        (functionAction (K.X 0) V (restrictSections X h f))
        (functionAction (L.X 0) V (restrictSections X h f)) t) := by
  rw [restrictBiOperators_tmul, restrictOperators_mulOn, externalAction_pairSections]
  rfl

/-- Near a point the sections of the tensor product come from tensors of sections over `U`, up to
the functions invertible at the point, acting on both factors. -/
theorem exists_basicOpen_pairSections (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))
    (hM : isQuasicoherentDModule X (K.X 0)) (hN : isQuasicoherentDModule X (L.X 0))
    (hU : IsAffineOpen U) {x : X.left} (hV : V ≤ U) (hxV : x ∈ V) :
    ∃ (W : X.left.Opens) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧
      (∀ p : (externalSections K L W).X 0, ∃ (s : invertibleAt U x) (v : SectionsPair K L U),
        (externalRestrict K L hW).f 0 (pairSections K L U v) = externalAction K L W 0
          (restrictBiOperators X hW (mulOn X U s.1 ⊗ₜ[k] mulOn X U s.1)) p) ∧
      ∀ v : SectionsPair K L U, (externalRestrict K L hW).f 0 (pairSections K L U v) = 0 →
        ∃ s : invertibleAt U x, TensorProduct.map (functionAction (K.X 0) U s.1)
          (functionAction (L.X 0) U s.1) v = 0 := by
  obtain ⟨g, hgV, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ (hV hxV)
  have hbij := bijective_tensorZero (C := linearComplex K (X.left.basicOpen g))
    (C' := linearComplex L (X.left.basicOpen g)) fun p hp =>
      (linearSections X _).map_isZero (hK p hp)
  refine ⟨X.left.basicOpen g, X.left.basicOpen_le g, hgV, hxg, fun p => ?_, fun v hv => ?_⟩
  · obtain ⟨t, rfl⟩ := hbij.2 p
    obtain ⟨s, z, hz⟩ := exists_tensorMap_eq (S := invertibleAt U x)
      (a := (functionAction (K.X 0) U).comp (invertibleAt U x).subtype)
      (a' := ((functionAction (K.X 0) _).comp
        (restrictSections X (X.left.basicOpen_le g)).toMonoidHom).comp (invertibleAt U x).subtype)
      (b := (functionAction (L.X 0) U).comp (invertibleAt U x).subtype)
      (b' := ((functionAction (L.X 0) _).comp
        (restrictSections X (X.left.basicOpen_le g)).toMonoidHom).comp (invertibleAt U x).subtype)
      (fun s => restrict_functionAction (K.X 0) _ s.1)
      (fun s => restrict_functionAction (L.X 0) _ s.1)
      (exists_linearRestrict_eq hM hU hxg) (exists_linearRestrict_eq hN hU hxg) t
    exact ⟨s, z, (externalHom_pairSections K L _ _ z).trans
      ((congrArg (pairSections K L _) hz).trans (pairSections_functionAction K L _ s.1 t).symm)⟩
  · refine exists_tensorMap_eq_zero (S := invertibleAt U x)
      (a := (functionAction (K.X 0) U).comp (invertibleAt U x).subtype)
      (b := (functionAction (L.X 0) U).comp (invertibleAt U x).subtype)
      (exists_functionAction_eq_zero hM hU hxg) (exists_functionAction_eq_zero hN hU hxg)
      (hbij.1 ?_)
    exact (externalHom_pairSections K L _ _ v).symm.trans (hv.trans (map_zero _).symm)

end Pairs

end SatakeTheory.SixOperations
