import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.Frobenius.ModuleCatObject
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# An algebra that is not Frobenius

The rational algebra with two generators whose products vanish.  Each element killed by the
generators is a multiple of one element if there is a Frobenius structure, but the generators are
linearly independent.

* `TensorCat.SquareZeroAlgebra.obj`, `TensorCat.SquareZeroAlgebra.mon`: the algebra.
* `TensorCat.SquareZeroAlgebra.not_frobenius`: it carries no Frobenius structure.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped TensorProduct

namespace TensorCat.SquareZeroAlgebra

/-- Rational polynomials in two variables up to first order. -/
abbrev Alg : Type := TrivSqZeroExt ℚ (ℚ × ℚ)

instance finite_alg : Module.Finite ℚ Alg := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ × ℚ))

/-- Their vector space. -/
abbrev obj : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ Alg

/-- Their multiplication. -/
@[instance_reducible]
noncomputable def mon : MonObj obj where
  one := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra ℚ Alg).one
  mul := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra ℚ Alg).mul
  one_mul := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra ℚ Alg).one_mul
  mul_one := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra ℚ Alg).mul_one
  mul_assoc := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra ℚ Alg).mul_assoc

/-- There is no Frobenius structure with this multiplication. -/
theorem not_frobenius : ¬ ∃ h : FrobeniusObj obj, h.toMonObj = mon := by
  rintro ⟨h, hm⟩
  let Δ' : Alg →ₗ[ℚ] Alg ⊗[ℚ] Alg := (Δ[obj]).hom.hom
  let ε' : Alg →ₗ[ℚ] ℚ := (ε[obj]).hom.hom
  let p : Alg →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ (ℚ × ℚ)).toLinearMap
  have h1 : ∀ x : Alg, Δ' x = (LinearMap.mul' ℚ Alg).lTensor Alg
      (TensorProduct.assoc ℚ Alg Alg Alg (Δ' 1 ⊗ₜ x)) := fun x => by
    have e := congrArg (fun f => f.hom.hom ((1 : Alg) ⊗ₜ[ℚ] x)) (FrobeniusObj.mul_comul obj)
    have hmul : μ[obj] = mon.mul := by rw [← hm]
    rw [hmul] at e
    change Δ' (1 * x) = _ at e
    rw [_root_.one_mul] at e
    exact e
  have h2 : ∀ x : Alg, ε'.lTensor Alg (Δ' x) = x ⊗ₜ 1 := fun x =>
    congrArg (fun f => f.hom.hom x) (ComonObj.comul_counit obj)
  have h3 : ∀ (m : ℚ × ℚ) (t : Alg ⊗[ℚ] Alg), ε'.lTensor Alg ((LinearMap.mul' ℚ Alg).lTensor Alg
      (TensorProduct.assoc ℚ Alg Alg Alg (t ⊗ₜ TrivSqZeroExt.inr m))) =
      ε' (TrivSqZeroExt.inr m) • p.lTensor Alg t := fun m t => by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
    | tmul a b =>
      have : b * TrivSqZeroExt.inr m = p b • (TrivSqZeroExt.inr m : Alg) := by
        ext <;> simp [p]
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, this,
        map_smul]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        ← TensorProduct.tmul_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h4 : ∀ m : ℚ × ℚ, (TrivSqZeroExt.inr m : Alg) = ε' (TrivSqZeroExt.inr m) •
      TensorProduct.rid ℚ Alg (p.lTensor Alg (Δ' 1)) := fun m => by
    have e := congrArg (TensorProduct.rid ℚ Alg) ((h2 (TrivSqZeroExt.inr m)).symm.trans
      ((congrArg _ (h1 _)).trans (h3 m _)))
    simpa using e
  generalize TensorProduct.rid ℚ Alg (p.lTensor Alg (Δ' 1)) = c at h4
  have a₁ := congrArg (fun z => z.snd.1) (h4 (1, 0))
  have a₂ := congrArg (fun z => z.snd.2) (h4 (1, 0))
  have b₂ := congrArg (fun z => z.snd.2) (h4 (0, 1))
  simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at a₁ a₂ b₂
  rcases mul_eq_zero.1 a₂.symm with h | h
  · simp [h] at a₁
  · simp [h] at b₂

attribute [local instance] mon

/-- The exchange of the two variables. -/
noncomputable def swap : obj ⟶ obj :=
  FGModuleCat.ofHom (TrivSqZeroExt.map (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap).toLinearMap

/-- It is multiplicative. -/
instance isMonHom_swap : IsMonHom swap where
  one_hom := by
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change TrivSqZeroExt.map (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (algebraMap ℚ Alg 1) =
      algebraMap ℚ Alg 1
    simp
  mul_hom := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    exact map_mul (TrivSqZeroExt.map (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap) a b

/-- It is not the identity. -/
theorem swap_ne : swap ≠ 𝟙 obj := fun h => by
  have e : TrivSqZeroExt.map (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
      (TrivSqZeroExt.inr (1, 0) : Alg) = TrivSqZeroExt.inr (1, 0) :=
    congrArg (fun f : obj ⟶ obj => f.hom.hom (TrivSqZeroExt.inr (1, 0) : Alg)) h
  have := congrArg (fun z => z.snd.1) e
  simp at this

/-- The algebra is commutative. -/
instance isCommMonObj_obj : IsCommMonObj obj where
  mul_comm := FGModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)

end TensorCat.SquareZeroAlgebra
