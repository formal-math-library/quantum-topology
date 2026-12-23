import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.Comodule.TensorExact
import Canon.Lemmas.SatakeTheory.Package.CategoryTheory.FibreFunctor.Representations
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Endomorphisms of a fibre functor read on representations

Let `(S, β)` identify a category with the representations of `Spec B` over the forgetful functor.
An endomorphism of the fibre functor gives a natural endomorphism of every representation; when it
moves the weights by `a` in a cocharacter it has degree `a`, and when it commutes on products with
the first factor of the endomorphism of a vector `e` it commutes with `e ⊗ 1`.

## Main results

* `SatakeTheory.conjEnd_natural`, `SatakeTheory.lie_torusLie_of_shift`
* `SatakeTheory.conjEnd_commute_rTensor`
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.FibreFunctor
  SatakePackage.CategoryTheory.FibreFunctor HopfAlgebra

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type w} [Field k] {B : Type w} [CommRing B] [HopfAlgebra k B]
  {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k) {S : FDComod k B ⥤ C}
  (β : S ⋙ F ≅ FDComod.forgetModule)

/-- The endomorphism of a representation that corresponds to one of the fibre functor. -/
def conjEnd (η : F ⟶ F) (V : FDComod k B) : Module.End k V :=
  (overEquiv F β V).conj (η.app (S.obj V)).hom

variable {F} in
/-- It depends on the value at the representation only. -/
theorem conjEnd_apply_congr {η η' : F ⟶ F} {V : FDComod k B}
    (h : η.app (S.obj V) = η'.app (S.obj V)) (v : V) : conjEnd F β η V v = conjEnd F β η' V v := by
  rw [conjEnd, conjEnd, h]

/-- It is `η` read through `β`. -/
theorem conjEnd_overEquiv (η : F ⟶ F) (V : FDComod k B) (x : F.obj (S.obj V)) :
    conjEnd F β η V (overEquiv F β V x) = overEquiv F β V ((η.app (S.obj V)).hom x) := by
  simp [conjEnd, LinearEquiv.conj_apply]

/-- It is natural in the representation. -/
theorem conjEnd_natural (η : F ⟶ F) {V W : FDComod k B} (f : V ⟶ W) :
    FDComod.Hom.toLinearMap f ∘ₗ conjEnd F β η V =
      conjEnd F β η W ∘ₗ FDComod.Hom.toLinearMap f := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, conjEnd_overEquiv, ← overEquiv_naturality,
    ← overEquiv_naturality, conjEnd_overEquiv]
  exact congrArg _
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality (S.map f))) x).symm

/-- An endomorphism that moves the weight spaces by `a` in the values of `l` has degree `a` for
the vector of `l`. -/
theorem lie_torusLie_of_shift {X : Type w} [AddCommGroup X] [CharZero k]
    (φ : B →ₐc[k] AddMonoidAlgebra k X) (l : X →+ k) (a : k) (V : FDComod k B)
    (T : Module.End k V) (h : ∀ χ, ∀ v ∈ FDComod.weightSpace φ V χ,
      T v ∈ ⨆ (χ' : X) (_ : l χ' = l χ + a), FDComod.weightSpace φ V χ') :
    PointDerivation.differential V (torusLie φ l) * T -
        T * PointDerivation.differential V (torusLie φ l) = a • T := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ V χ := by
    rw [FDComod.iSup_weightSpace]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mem χ x hx =>
    have hT : ∀ (χ' : X), ∀ y ∈ FDComod.weightSpace φ V χ',
        PointDerivation.differential V (torusLie φ l) y = l χ' • y :=
      fun χ' y hy => V.lieAction_torusLie_of_mem hy l
    have key : PointDerivation.differential V (torusLie φ l) (T x) = (l χ + a) • T x := by
      have hle : (⨆ (χ' : X) (_ : l χ' = l χ + a), FDComod.weightSpace φ V χ') ≤
          (PointDerivation.differential V (torusLie φ l)).eigenspace (l χ + a) :=
        iSup₂_le fun χ' hχ' y hy => Module.End.mem_eigenspace_iff.2 (hχ' ▸ hT χ' y hy)
      exact Module.End.mem_eigenspace_iff.1 (hle (h χ x hx))
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, key, hT χ x hx, map_smul,
      LinearMap.smul_apply, add_smul, add_sub_cancel_left]

variable [MonoidalCategory C] [F.Monoidal] [S.Monoidal] [β.hom.IsMonoidal]

/-- **An endomorphism that commutes on products with the first factor of the endomorphism of a
vector commutes with that vector on the first factor.** -/
theorem conjEnd_commute_rTensor (η c : F ⟶ F) (e : PointDerivation k B)
    (hc : ∀ (V : FDComod k B) (x : F.obj (S.obj V)),
      overEquiv F β V ((c.app (S.obj V)).hom x) =
        PointDerivation.differential V e (overEquiv F β V x))
    (h : ∀ X Y : C, (μ F X Y ≫ η.app (X ⊗ Y) ≫ δ F X Y) ≫ (c.app X ▷ F.obj Y) =
      (c.app X ▷ F.obj Y) ≫ μ F X Y ≫ η.app (X ⊗ Y) ≫ δ F X Y)
    (V W : FDComod k B) :
    conjEnd F β η (V.tensorObj W) ∘ₗ
        LinearMap.rTensor W.carrier (PointDerivation.differential V e) =
      LinearMap.rTensor W.carrier (PointDerivation.differential V e) ∘ₗ
        conjEnd F β η (V.tensorObj W) := by
  let A := S.obj V
  let A' := S.obj W
  let o := overEquiv F β (V ⊗ W)
  let m : F.obj (A ⊗ A') →ₗ[k] F.obj (S.obj (V ⊗ W)) := (F.map (μ S V W)).hom
  have hη : ∀ z, (η.app (S.obj (V ⊗ W))).hom (m z) = m ((η.app (A ⊗ A')).hom z) := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality (μ S V W))) z
  have hom : ∀ (w : F.obj A ⊗[k] F.obj A'), o (m ((μ F A A').hom w)) =
      TensorProduct.map (overEquiv F β V).toLinearMap (overEquiv F β W).toLinearMap w := fun w => by
    induction w with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul a b => exact overEquiv_tensorImage F β V W a b
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hr : ∀ (w : F.obj A ⊗[k] F.obj A'),
      TensorProduct.map (overEquiv F β V).toLinearMap (overEquiv F β W).toLinearMap
          (LinearMap.rTensor (F.obj A') (c.app A).hom w) =
        LinearMap.rTensor W.carrier (PointDerivation.differential V e)
          (TensorProduct.map (overEquiv F β V).toLinearMap (overEquiv F β W).toLinearMap w) :=
    fun w => by
    induction w with
    | zero => simp only [map_zero]
    | tmul a b => exact congrArg (· ⊗ₜ[k] _) (hc V a)
    | add x y hx hy => simp only [map_add, hx, hy]
  refine TensorProduct.ext' fun y y' => ?_
  obtain ⟨a, rfl⟩ := (overEquiv F β V).surjective y
  obtain ⟨b, rfl⟩ := (overEquiv F β W).surjective y'
  set w := (δ F A A').hom ((η.app (A ⊗ A')).hom ((μ F A A').hom (a ⊗ₜ[k] b))) with hw
  have hsplit : ∀ z, (μ F A A').hom ((δ F A A').hom z) = z := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.δ_μ F A A')) z
  have hval : (η.app (A ⊗ A')).hom ((μ F A A').hom ((c.app A).hom a ⊗ₜ[k] b)) =
      (μ F A A').hom (LinearMap.rTensor (F.obj A') (c.app A).hom w) := by
    refine (hsplit _).symm.trans (congrArg (μ F A A').hom ?_)
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h A A')) (a ⊗ₜ[k] b)).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, ← hc,
    ← overEquiv_tensorImage F β V W ((c.app A).hom a) b, ← overEquiv_tensorImage F β V W a b]
  change conjEnd F β η (V ⊗ W) (o (m ((μ F A A').hom _))) = LinearMap.rTensor W.carrier _
    (conjEnd F β η (V ⊗ W) (o (m ((μ F A A').hom _))))
  rw [conjEnd_overEquiv, conjEnd_overEquiv, hη, hη]
  change o (m ((η.app (A ⊗ A')).hom ((μ F A A').hom ((c.app A).hom a ⊗ₜ[k] b)))) =
    LinearMap.rTensor W.carrier _
      (o (m ((η.app (A ⊗ A')).hom ((μ F A A').hom (a ⊗ₜ[k] b)))))
  rw [hval, hom, hr, ← hom, hw, hsplit]

end SatakePackage.SatakeTheory

end
