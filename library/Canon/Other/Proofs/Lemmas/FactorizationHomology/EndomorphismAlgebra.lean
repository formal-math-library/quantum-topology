import Canon.Other.Proofs.Lemmas.FactorizationHomology.TrivialCoefficients
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Endomorphism algebras and the cocone tensored with a module

Tensoring the cocone of modules with a fixed module `V` on the right gives a cocone whose
distinguished object is `V`. The endomorphisms of `V` are an algebra object with their composition
and with the opposite one, which differ for `V = ℤ × ℤ/2`.

## Main definitions

* `Canon.TrivialCoefficients.rightCocone`: the cocone of modules tensored with a fixed module;
* `Canon.TrivialCoefficients.endOpAlgebra`: the endomorphisms, of a product the left factor applied
  first;
* `Canon.TrivialCoefficients.endAlgebra`: the endomorphisms with their composition.

## Main results

* `Canon.TrivialCoefficients.isEmpty_endOp_iso_end`: for `ℤ × ℤ/2` the two algebras differ.
-/

open CategoryTheory Limits MonoidalCategory MonObj
open scoped TensorProduct

noncomputable section

namespace Canon.TrivialCoefficients

universe u

attribute [local instance] balancing

variable {k : Type u} [CommRing k] {S : Type} [TopologicalSpace S] {o : SurfaceOrientation S}
  (V : ModuleCat.{u} k)

instance preservesColimits_tensorRight : PreservesColimitsOfSize.{u, u} (tensorRight V) :=
  haveI := (ihom.adjunction V).leftAdjoint_preservesColimits
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

/-- The cocone of modules tensored with a fixed module on the right. -/
def rightCocone (o : SurfaceOrientation S) :
    DiscCocone k (ModuleCat.{u} k) (ModuleCat.{u} k) o :=
  (tensorCocone (k := k) o).postcomp (tensorRight V)

/-- The vector `1` of the distinguished object. -/
abbrev distinguishedVector (o : SurfaceOrientation S) : (tensorCocone (k := k) o).distinguished :=
  PiTensorProduct.tprod k fun i => i.elim0

variable (o) in
/-- The distinguished object of the shifted cocone is `V`. -/
def distinguishedEquiv : (rightCocone V o).distinguished ≃ₗ[k] V :=
  (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0)) (LinearEquiv.refl k V)).trans
    (TensorProduct.lid k V)

theorem distinguishedEquiv_tmul (v : V) :
    distinguishedEquiv o V (distinguishedVector o ⊗ₜ[k] v) = v := by
  refine (congrArg (TensorProduct.lid k V) (TensorProduct.congr_tmul _ _ _ _)).trans ?_
  simp [PiTensorProduct.isEmptyEquiv_apply_tprod]

theorem distinguishedEquiv_symm (v : V) :
    (distinguishedEquiv o V).symm v = distinguishedVector o ⊗ₜ[k] v :=
  (LinearEquiv.symm_apply_eq _).2 (distinguishedEquiv_tmul V v).symm

/-- The endomorphisms with their composition, as an algebra object. -/
@[instance_reducible]
def endMon (R : Type u) [Ring R] [Algebra k R] : Mon (ModuleCat.{u} k) where
  X := ModuleCat.of k R
  mon := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k R)

/-- The endomorphisms of `V`, of a product the left factor applied first. -/
abbrev endOpAlgebra : Mon (ModuleCat.{u} k) := endMon (Module.End k V)ᵐᵒᵖ

/-- The endomorphisms of `V` with their composition. -/
abbrev endAlgebra : Mon (ModuleCat.{u} k) := endMon (Module.End k V)

theorem endMon_one (R : Type u) [Ring R] [Algebra k R] (r : k) :
    η[(endMon (k := k) R).X].hom r = algebraMap k R r :=
  rfl

theorem endMon_mul (R : Type u) [Ring R] [Algebra k R] (x y : R) :
    μ[(endMon (k := k) R).X].hom (x ⊗ₜ[k] y) = x * y :=
  LinearMap.mul'_apply

/-- The module `ℤ × ℤ/2`, whose endomorphisms are not isomorphic to the opposite algebra. -/
abbrev triangularModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ZMod 2)

/-- No additive automorphism of the endomorphisms of `ℤ × ℤ/2` reverses composition: those with
values in the torsion have a left identity and no right identity. -/
theorem not_reversesComposition
    (φ : Module.End ℤ (ℤ × ZMod 2) ≃+ Module.End ℤ (ℤ × ZMod 2)) :
    ¬ ∀ f g, φ (g * f) = φ f * φ g := fun hmul => by
  let t : Module.End ℤ (ℤ × ZMod 2) := (LinearMap.inr ℤ ℤ (ZMod 2)) ∘ₗ LinearMap.snd ℤ ℤ (ZMod 2)
  let s : Module.End ℤ (ℤ × ZMod 2) := (LinearMap.inr ℤ ℤ (ZMod 2)) ∘ₗ
    ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.fst ℤ ℤ (ZMod 2))
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have ht : t + t = 0 := LinearMap.ext fun x => by simp [t, h2]
  have hs : s + s = 0 := LinearMap.ext fun x => by simp [s, h2]
  have hfst : ∀ f : Module.End ℤ (ℤ × ZMod 2), f + f = 0 → ∀ x, (f x).1 = 0 := fun f hf x => by
    have := congrArg Prod.fst (LinearMap.congr_fun hf x)
    simp at this
    omega
  have hleft : ∀ f : Module.End ℤ (ℤ × ZMod 2), f + f = 0 → t * f = f := fun f hf =>
    LinearMap.ext fun x => Prod.ext (hfst f hf x).symm rfl
  have hu : φ t + φ t = 0 := by rw [← map_add, ht, map_zero]
  have hψs : φ.symm s + φ.symm s = 0 := by rw [← map_add, hs, map_zero]
  have h := hmul (φ.symm s) t
  rw [hleft _ hψs, AddEquiv.apply_symm_apply] at h
  have h1 : (s (φ t (1, 0))).2 = 0 := by
    simp [s, hfst _ hu]
  have h3 := (congrArg Prod.snd (LinearMap.congr_fun h (1, 0))).trans h1
  simp [s] at h3

/-- The endomorphisms of `ℤ × ℤ/2` are not isomorphic to the opposite algebra. -/
theorem isEmpty_endOp_iso_end :
    IsEmpty (endOpAlgebra triangularModule ≅ endAlgebra triangularModule) := by
  refine ⟨fun e => ?_⟩
  refine not_reversesComposition
    { toFun := fun f => e.hom.hom.hom (MulOpposite.op f)
      invFun := fun f => (e.inv.hom.hom f : (Module.End ℤ (ℤ × ZMod 2))ᵐᵒᵖ).unop
      left_inv := fun f =>
        congrArg (fun t => MulOpposite.unop (t.hom.hom (MulOpposite.op f))) e.hom_inv_id
      right_inv := fun f => congrArg (fun t => t.hom.hom f) e.inv_hom_id
      map_add' := fun f g => map_add e.hom.hom.hom (MulOpposite.op f) (MulOpposite.op g) }
    fun f g => ?_
  have h := congrArg (fun t => t.hom
    ((MulOpposite.op f : (Module.End ℤ (ℤ × ZMod 2))ᵐᵒᵖ) ⊗ₜ[ℤ] MulOpposite.op g))
    (IsMonHom.mul_hom e.hom.hom)
  exact (congrArg (fun z => e.hom.hom.hom z) (endMon_mul (k := ℤ) _ _ _)).symm.trans
    (h.trans (endMon_mul (k := ℤ) _ _ _))

end Canon.TrivialCoefficients

end
