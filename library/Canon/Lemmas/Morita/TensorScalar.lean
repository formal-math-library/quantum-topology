/-
Tensoring with a bimodule commutes with the action of the modules over the base ring.
-/
import Canon.Lemmas.Morita.TensorHom
import Canon.Morita.Bicategory
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensoring with a bimodule is linear over the category of `k`-modules

A `k`-module `V` acts on bimodules by `N ↦ N ⊗ V`.  For an `(S, R)`-bimodule `M` the functor
`M ⊗_R (-)` commutes with this action up to the isomorphisms
`η V : M ⊗_R (N ⊗ V) ≅ (M ⊗_R N) ⊗ V`, which are natural, trivial for `V = k` and compatible with
tensor products of `k`-modules.

* `Morita.BimoduleCat.tensorScalar`: the bimodule `N ⊗ V`.
* `Morita.BimoduleCat.scalarIso`: the isomorphism `η V`.
* `Morita.BimoduleCat.scalarIso_naturality`, `Morita.BimoduleCat.scalarIso_rid`,
  `Morita.BimoduleCat.scalarIso_assoc`: its three properties.
-/

noncomputable section

universe u

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace Morita.BimoduleCat

open Bimodule

variable {k : Type u} [CommRing k] {S R T : Type u} [Ring S] [Algebra k S] [Ring R] [Algebra k R]
  [Ring T] [Algebra k T]

/-- Endomorphisms of a module act on its tensor product with another module, as an algebra
homomorphism. -/
def endTensor (X V : Type u) [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V] :
    Module.End k X →ₐ[k] Module.End k (X ⊗[k] V) :=
  AlgHom.ofLinearMap (LinearMap.rTensorHom V) (LinearMap.rTensor_id V X)
    fun f g => LinearMap.rTensor_comp V f g

/-- The bimodule `N ⊗ V` of a bimodule `N` and a `k`-module `V`, the two algebras acting on `N`. -/
abbrev tensorScalar (N : BimoduleCat k R T) (V : Type u) [AddCommGroup V] [Module k V] :
    BimoduleCat k R T :=
  of (X := N.carrier ⊗[k] V)
    { lsmul := (endTensor N.carrier V).comp N.str.lsmul
      rsmul := (endTensor N.carrier V).comp N.str.rsmul
      lsmul_rsmul := fun a b z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul x v =>
          show N.str.lsmul a (N.str.rsmul b x) ⊗ₜ[k] v = N.str.rsmul b (N.str.lsmul a x) ⊗ₜ[k] v
          rw [N.str.lsmul_rsmul]
        | add z w hz hw => simp only [map_add, hz, hw] }

/-- The map `f ⊗ g : N ⊗ V → N' ⊗ W` of bimodules. -/
def tensorScalarMap {N N' : BimoduleCat k R T} (f : N ⟶ N') {V W : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (g : V →ₗ[k] W) :
    tensorScalar N V ⟶ tensorScalar N' W :=
  Hom.mk' (TensorProduct.map f.toLinearMap g) ⟨fun a z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x v =>
        show f (N.str.lsmul a x) ⊗ₜ[k] g v = N'.str.lsmul a (f x) ⊗ₜ[k] g v
        rw [Hom.map_lsmul]
      | add z w hz hw => simp only [map_add, hz, hw],
    fun b z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x v =>
        show f (N.str.rsmul b x) ⊗ₜ[k] g v = N'.str.rsmul b (f x) ⊗ₜ[k] g v
        rw [Hom.map_rsmul]
      | add z w hz hw => simp only [map_add, hz, hw]⟩

variable (M : BimoduleCat k S R) (N : BimoduleCat k R T) (V : Type u) [AddCommGroup V]
  [Module k V]

/-- The linear map `M ⊗_R (N ⊗ V) → (M ⊗_R N) ⊗ V`. -/
def scalarHom :
    Tensor M.str (tensorScalar N V).str →ₗ[k] Tensor M.str N.str ⊗[k] V :=
  Tensor.lift ((LinearMap.rTensorHom V).comp (tmul M.str N.str)) fun r m z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x v =>
      show tmul M.str N.str (M.str.rsmul (op r) m) x ⊗ₜ[k] v =
        tmul M.str N.str m (N.str.lsmul r x) ⊗ₜ[k] v
      rw [tmul_rsmul]
    | add z w hz hw => simp only [map_add, hz, hw]

/-- The linear map `(M ⊗_R N) ⊗ V → M ⊗_R (N ⊗ V)`. -/
def scalarInv :
    Tensor M.str N.str ⊗[k] V →ₗ[k] Tensor M.str (tensorScalar N V).str :=
  TensorProduct.lift
    (Tensor.lift
      (LinearMap.mk₂ k (fun m x => tmul M.str (tensorScalar N V).str m ∘ₗ
          TensorProduct.mk k N.carrier V x)
        (fun m m' x => by ext v; simp) (fun c m x => by ext v; simp)
        (fun m x x' => by ext v; simp) (fun c m x => by ext v; simp))
      fun r m x => LinearMap.ext fun v => tmul_rsmul (s := M.str)
        (t := (tensorScalar N V).str) r m (x ⊗ₜ[k] v))

/-- The isomorphism `η V : M ⊗_R (N ⊗ V) ≅ (M ⊗_R N) ⊗ V`. -/
def scalarIso : tensorObj M (tensorScalar N V) ≅ tensorScalar (tensorObj M N) V :=
  isoMk (LinearEquiv.ofLinearMap (scalarHom M N V) (scalarInv M N V)
      (TensorProduct.ext (Tensor.ext (LinearMap.ext₂ fun m x => LinearMap.ext fun v => rfl)))
      (Tensor.ext (LinearMap.ext fun m => TensorProduct.ext' fun x v => rfl)))
    (Tensor.isHom_of_tmul
      (fun a m z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul x v => rfl
        | add z w hz hw => simp only [map_add, hz, hw])
      fun b m z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul x v => rfl
        | add z w hz hw => simp only [map_add, hz, hw])

/-- The isomorphism `η V` sends `m ⊗ (x ⊗ v)` to `(m ⊗ x) ⊗ v`. -/
theorem scalarIso_tmul (m : M.carrier) (x : N.carrier) (v : V) :
    (scalarIso M N V).hom (tmul M.str (tensorScalar N V).str m (x ⊗ₜ[k] v)) =
      tmul M.str N.str m x ⊗ₜ[k] v :=
  rfl

/-- The isomorphisms `η V` are natural in the bimodule and in the `k`-module. -/
theorem scalarIso_naturality {N' : BimoduleCat k R T} (f : N ⟶ N') {W : Type u} [AddCommGroup W]
    [Module k W] (g : V →ₗ[k] W) :
    whiskerLeft M (tensorScalarMap f g) ≫ (scalarIso M N' W).hom =
      (scalarIso M N V).hom ≫ tensorScalarMap (whiskerLeft M f) g :=
  Hom.ext (Tensor.ext (LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl))

/-- The isomorphism `N ⊗ k ≅ N` of bimodules. -/
def scalarRid : tensorScalar N k ≅ N :=
  isoMk (TensorProduct.rid k N.carrier)
    ⟨fun a z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x c => exact (map_smul (N.str.lsmul a) c x).symm
      | add z w hz hw => simp only [map_add, hz, hw],
    fun b z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x c => exact (map_smul (N.str.rsmul b) c x).symm
      | add z w hz hw => simp only [map_add, hz, hw]⟩

/-- For `V = k` the isomorphism `η V` is the identity, `N ⊗ k` being identified with `N`. -/
theorem scalarIso_rid :
    (scalarIso M N k).hom ≫ (scalarRid (tensorObj M N)).hom =
      whiskerLeft M (scalarRid N).hom :=
  Hom.ext (Tensor.ext (LinearMap.ext fun m => TensorProduct.ext' fun x c =>
    ((tmul M.str N.str m).map_smul c x).symm))

/-- For a tensor product of `k`-modules the isomorphism `η (V ⊗ W)` is `η W` followed by `η V`,
the two ways of bracketing being identified. -/
theorem scalarIso_assoc (W : Type u) [AddCommGroup W] [Module k W] (m : M.carrier) (x : N.carrier)
    (v : V) (w : W) :
    tensorScalarMap (scalarIso M N V).hom (LinearMap.id : W →ₗ[k] W)
        ((scalarIso M (tensorScalar N V) W).hom
          (tmul M.str (tensorScalar (tensorScalar N V) W).str m ((x ⊗ₜ[k] v) ⊗ₜ[k] w))) =
      (TensorProduct.assoc k (Tensor M.str N.str) V W).symm ((scalarIso M N (V ⊗[k] W)).hom
        (tmul M.str (tensorScalar N (V ⊗[k] W)).str m (x ⊗ₜ[k] (v ⊗ₜ[k] w)))) :=
  rfl

end Morita.BimoduleCat

end
