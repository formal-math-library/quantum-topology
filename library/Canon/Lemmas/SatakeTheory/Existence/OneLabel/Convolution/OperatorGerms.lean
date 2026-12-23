/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsBimodule
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Operators
import Canon.Lemmas.LanglandsSatake.Convolution.GeneratingSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# Germs of differential operators in tensor products

On an affine open with coordinates a differential operator is a sum of multiples of the monomials
in the derivations. So the elements of a tensor product with the stalk of the differential operators
are sums of tensors with the germs of these monomials, on every small affine open with coordinates.
If such a sum vanishes after the operators act on a function, so does the sum of the multiples by
the values.

## Main results

* `SatakeTheory.exists_mem_range_sumTmul`
* `SatakeTheory.sum_germ_smul_eq_zero`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsSatake TensorProduct

namespace SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The stalk of a D-module. -/
@[reducible]
def dStalk (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) : Type u :=
  ↑(TopCat.Presheaf.stalk M.val.presheaf x)

/-- The germ of a section of a D-module. -/
@[reducible]
def dGerm (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens} {x : X.left}
    (hx : x ∈ U) (m : DSections M U) : dStalk M x :=
  TopCat.Presheaf.germ M.val.presheaf U x hx m

section Operators

variable [CharZero k] {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The monomials in the derivations of the coordinates act on functions as such. -/
theorem opMonomial_functions (m : Fin n →₀ ℕ) (a : Γ(X.left, U)) :
    ((differentialFrameOn X hU c).opMonomial m).1 ⟨U, le_rfl⟩ a = c.derivMonomial m a := by
  let ev : differentialOperatorsOn X U →* Module.End k Γ(X.left, U) :=
    { toFun := fun P => P.1 ⟨U, le_rfl⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h : ev.comp (DifferentialFrame.monomialHom (differentialFrameOn X hU c).op
      (differentialFrameOn X hU c).op_commute) =
        (c.derivEval : MvPolynomial (Fin n) k →* _).comp (MvPolynomial.monomialOneHom k (Fin n)) :=
    Finsupp.mulHom_ext' fun i => MonoidHom.ext_mnat <| LinearMap.ext fun a => by
      refine (congrArg (fun P => ev P a) ((DifferentialFrame.monomialHom_single _ _ i 1).trans
        (pow_one _))).trans ((differentialFrameOn_op_apply X hU c i a).trans ?_)
      exact (LinearMap.congr_fun (c.derivMonomial_single i) a).symm
  exact LinearMap.congr_fun (DFunLike.congr_fun h (Multiplicative.ofAdd m)) a

/-- Operators on an affine open with coordinates are sums of multiples of the monomials. -/
theorem exists_eq_sum_opMonomial (P : differentialOperatorsOn X U) :
    ∃ (S : Finset (Fin n →₀ ℕ)) (a : (Fin n →₀ ℕ) → Γ(X.left, U)),
      P = ∑ m ∈ S, mulOn X U (a m) * (differentialFrameOn X hU c).opMonomial m := by
  obtain ⟨p, rfl⟩ := (differentialFrameOn X hU c).nf.surjective P
  refine ⟨p.support, fun m => p.coeff m, ?_⟩
  conv_lhs => rw [p.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => ((differentialFrameOn X hU c).nf_monomial m _).trans
    (congrArg (· * _) (coe_differentialFrameOn_coeff X hU c _))

/-- The germ of an operator in the stalk of the D-module of operators. -/
def operatorDGerm (V : X.left.Opens) {x : X.left} (hx : x ∈ V) : differentialOperatorsOn X V →+
    dStalk (SheafOfModules.unit (differentialOperatorSheaf X)) x :=
  (TopCat.Presheaf.germ (SheafOfModules.unit (differentialOperatorSheaf X)).val.presheaf V x hx).hom

omit [CharZero k] in
/-- Germs of multiples of operators by functions. -/
theorem operatorDGerm_mul {V : X.left.Opens} {x : X.left} (hx : x ∈ V) (a : Γ(X.left, V))
    (P : differentialOperatorsOn X V) : operatorDGerm V hx (mulOn X V a * P) =
      X.left.presheaf.germ V x hx a • operatorDGerm V hx P :=
  germ_functionSMul (SheafOfModules.unit (differentialOperatorSheaf X)) hx a P

omit [CharZero k] in
/-- Operators and their restrictions have the same germs. -/
theorem operatorDGerm_restrict {U V : X.left.Opens} {x : X.left} (h : U ≤ V) (hx : x ∈ U)
    (P : differentialOperatorsOn X V) :
    operatorDGerm U hx (restrictOperators X h P) = operatorDGerm V (h hx) P :=
  TopCat.Presheaf.germ_res_apply (SheafOfModules.unit (differentialOperatorSheaf X)).val.presheaf
    (homOfLE h) x hx P

omit [CharZero k] in
/-- The germ of the operator one is that of the global operator one. -/
theorem operatorDGerm_one_eq {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    operatorDGerm (X := X) ⊤ (x := x) trivial 1 = operatorDGerm U hx 1 :=
  (operatorDGerm_restrict le_top hx 1).symm.trans
    (congrArg (operatorDGerm U hx) (map_one (restrictOperators X (le_top : U ≤ ⊤))))

/-- The sums of tensors with given second factors. -/
def sumTmul {R Q N I : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] [AddCommGroup N]
    [Module R N] (g : I → N) : (I →₀ Q) →+ Q ⊗[R] N :=
  Finsupp.liftAddHom fun i => ((TensorProduct.mk R Q N).flip (g i)).toAddMonoidHom

/-- Linear maps of the second factors on sums of tensors. -/
theorem lTensor_sumTmul {R Q N N' I : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N') (f : I → N)
    (p : I →₀ Q) : g.lTensor Q (sumTmul f p) = sumTmul (fun i => g (f i)) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | single i q =>
    refine (congrArg (g.lTensor Q) (Finsupp.liftAddHom_apply_single _ _ _)).trans
      (Eq.trans ?_ (Finsupp.liftAddHom_apply_single _ _ _).symm)
    exact LinearMap.lTensor_tmul _ _ _ _

/-- The elements of the tensor product with the stalk of the differential operators. -/
theorem exists_mem_range_sumTmul {x : X.left} {Q : Type u} [AddCommGroup Q]
    [Module (X.left.presheaf.stalk x) Q]
    (w : Q ⊗[X.left.presheaf.stalk x]
      dStalk (SheafOfModules.unit (differentialOperatorSheaf X)) x) :
    ∃ V : X.left.Opens, x ∈ V ∧ ∀ {U : X.left.Opens} (hU : IsAffineOpen U) (hx : x ∈ U), U ≤ V →
      ∀ {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n)),
        w ∈ (sumTmul fun m => operatorDGerm U hx
          ((differentialFrameOn X hU c).opMonomial m)).range := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨⊤, trivial, fun _ _ _ _ _ => zero_mem _⟩
  | add w w' h h' =>
    obtain ⟨V, hV, h⟩ := h
    obtain ⟨V', hV', h'⟩ := h'
    exact ⟨V ⊓ V', ⟨hV, hV'⟩, fun {U} hU hx hUV {n} c =>
      add_mem (h hU hx (hUV.trans inf_le_left) c) (h' hU hx (hUV.trans inf_le_right) c)⟩
  | tmul p s =>
    obtain ⟨V, hV, P, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      (SheafOfModules.unit (differentialOperatorSheaf X)).val.presheaf s
    refine ⟨V, hV, fun {U} hU hx hUV {n} c => ?_⟩
    obtain ⟨S, a, ha⟩ := exists_eq_sum_opMonomial hU c (restrictOperators X hUV P)
    have h := (operatorDGerm_restrict hUV hx P).symm.trans (congrArg (operatorDGerm U hx) ha)
    rw [map_sum] at h
    refine (congrArg (p ⊗ₜ[X.left.presheaf.stalk x] ·) h).symm ▸ ?_
    rw [TensorProduct.tmul_sum]
    refine sum_mem fun m _ => ?_
    rw [operatorDGerm_mul, ← TensorProduct.smul_tmul]
    exact ⟨Finsupp.single m _, Finsupp.liftAddHom_apply_single _ _ _⟩

end Operators

section Function

variable {x : X.left} {Q : Type u} [AddCommGroup Q] [Module (X.left.presheaf.stalk x) Q]

/-- Sums of tensors with germs of functions vanish with the sums of multiples. -/
theorem sum_germ_smul_eq_zero {I : Type*} {U : X.left.Opens} (hx : x ∈ U)
    (a : I → Γ(X.left, U)) (q : I →₀ Q)
    (h : sumTmul (R := X.left.presheaf.stalk x)
      (fun i => dGerm (structureModule X) hx (a i)) q = 0) :
    ∑ i ∈ q.support, X.left.presheaf.germ U x hx (a i) • q i = 0 := by
  let r : Q ⊗[X.left.presheaf.stalk x] dStalk (structureModule X) x ≃ₗ[X.left.presheaf.stalk x] Q :=
    (TensorProduct.congr (LinearEquiv.refl _ _) (stalkStructureEquiv X x).symm).trans
      (TensorProduct.rid _ _)
  have hr (p : Q) (b : Γ(X.left, U)) : r (p ⊗ₜ dGerm (structureModule X) hx b) =
      X.left.presheaf.germ U x hx b • p := by
    have : (stalkStructureEquiv X x).symm (dGerm (structureModule X) hx b) =
        X.left.presheaf.germ U x hx b :=
      (LinearEquiv.symm_apply_eq _).2 (stalkCoeff_smul_stalkOne X x hx b).symm
    simp only [r, LinearEquiv.trans_apply, TensorProduct.congr_tmul, this, LinearEquiv.refl_apply,
      TensorProduct.rid_tmul]
  have h' := congrArg r h
  rw [map_zero] at h'
  rw [← h']
  refine Eq.trans ?_ (map_sum r _ _).symm
  exact Finset.sum_congr rfl fun i _ => (hr _ _).symm

end Function

end SatakeTheory
