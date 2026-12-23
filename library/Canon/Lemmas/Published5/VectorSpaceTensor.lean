/-
The tensor product of vector spaces as a functor of several variables.
-/
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrOperad.Multilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Tensor products of several vector spaces

* `Published5.VectorSpaces.tensorFunctor K ι`: the tensor product of vector spaces indexed by `ι`.
* `Published5.VectorSpaces.isCocontinuousMultilinear_tensorFunctor`: it is cocontinuous and linear
  in each variable.
* `Published5.VectorSpaces.IsTensor φ`: the target of the multilinear map `φ` is a tensor product.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory PiTensorProduct PrTensor
open scoped TensorProduct

noncomputable section

namespace Published5.VectorSpaces

variable (K : Type w) [Field K]

/-- The tensor product of vector spaces indexed by `ι`. -/
def tensorFunctor (ι : Type) : (ι → ModuleCat.{w} K) ⥤ ModuleCat.{w} K where
  obj V := ModuleCat.of K (⨂[K] i, V i)
  map f := ModuleCat.ofHom (PiTensorProduct.map fun i => (f i).hom)
  map_id _ := ModuleCat.hom_ext PiTensorProduct.map_id
  map_comp _ _ := ModuleCat.hom_ext (PiTensorProduct.map_comp _ _)

variable {ι : Type} [DecidableEq ι]

/-- In one variable the tensor product is the tensor product with the other vector spaces. -/
def singleTensorIso (V : ι → ModuleCat.{w} K) (i : ι) :
    single V i ⋙ tensorFunctor K ι ≅ (curriedTensor (ModuleCat.{w} K)).obj
      ((tensorFunctor K ({i}ᶜ : Set ι)).obj fun j => V j) :=
  let e := eqToIso (singleComponent_self V i)
  let e' (j : ({i}ᶜ : Set ι)) := eqToIso (singleComponent_of_ne V (Ne.symm j.2))
  let E (X : ModuleCat.{w} K) :=
    (tensorFunctor K ({i}ᶜ : Set ι)).mapIso (Pi.isoMk fun j => (e' j).app X) ⊗ᵢ e.app X
  let S (X : ModuleCat.{w} K) :=
    equivPiTensorComplSingletonTensor K (fun j => (single V i).obj X j) i
  NatIso.ofComponents (fun X => (S X).toModuleIso ≪≫ E X) fun {X Y} f => by
    refine ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
    have key (Z : ModuleCat.{w} K) (y : ∀ j, (single V i).obj Z j) :
        (E Z).hom (S Z (tprod K y)) =
          tprod K (fun j : ({i}ᶜ : Set ι) => (e' j).hom.app Z (y j)) ⊗ₜ[K] e.hom.app Z (y i) := by
      rw [equivPiTensorComplSingletonTensor_tprod]
      exact congrArg (· ⊗ₜ[K] _) (PiTensorProduct.map_tprod _ _)
    change (E Y).hom (S Y (PiTensorProduct.map (fun j => ((single V i).map f j).hom) (tprod K x))) =
      (_ ◁ f) ((E X).hom (S X (tprod K x)))
    rw [PiTensorProduct.map_tprod, key, key]
    exact congrArg₂ (· ⊗ₜ[K] ·)
      (congrArg _ (funext fun j => ConcreteCategory.congr_hom ((e' j).hom.naturality f) (x j)))
      (ConcreteCategory.congr_hom (e.hom.naturality f) (x i))

/-- The tensor product of vector spaces is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_tensorFunctor :
    IsCocontinuousMultilinear K (tensorFunctor K ι) :=
  isCocontinuousMultilinear_of_forall_iso K _ fun i V =>
    have h := additive_linear_preservesColimits_curriedTensor_obj K
      ((tensorFunctor K ({i}ᶜ : Set ι)).obj fun j => V j)
    ⟨_, h.1, h.2.1, h.2.2, ⟨(singleTensorIso K V i).symm⟩⟩

variable {K}

/-- The multilinear map `φ` makes its target a tensor product: its values on tuples of basis vectors
form a basis. -/
def IsTensor {ι : Type} {V : ι → ModuleCat.{w} K} {T : ModuleCat.{w} K}
    (φ : MultilinearMap K (fun i => V i) T) : Prop :=
  ∀ (κ : ι → Type w) (b : ∀ i, Module.Basis (κ i) K (V i)),
    ∃ B : Module.Basis (∀ i, κ i) K T, ∀ σ, B σ = φ fun i => b i (σ i)

/-- Linear maps from a tensor product with the same values on pure tensors are equal. -/
theorem IsTensor.hom_ext {ι : Type} {V : ι → ModuleCat.{w} K} {T W : ModuleCat.{w} K}
    {φ : MultilinearMap K (fun i => V i) T} (hφ : IsTensor φ) {f g : T ⟶ W}
    (h : ∀ x, f (φ x) = g (φ x)) : f = g := by
  obtain ⟨B, hB⟩ := hφ _ fun i => Module.Basis.ofVectorSpace K (V i)
  exact ModuleCat.hom_ext (B.ext fun σ => by rw [hB]; exact h _)

/-- Two tensor products of the same vector spaces are isomorphic. -/
theorem IsTensor.exists_iso {ι : Type} [Finite ι] {V : ι → ModuleCat.{w} K} {T W : ModuleCat.{w} K}
    {φ : MultilinearMap K (fun i => V i) T} {ψ : MultilinearMap K (fun i => V i) W}
    (hφ : IsTensor φ) (hψ : IsTensor ψ) : ∃ e : T ≅ W, ∀ x, e.hom (φ x) = ψ x := by
  let b i := Module.Basis.ofVectorSpace K (V i)
  obtain ⟨B, hB⟩ := hφ _ b
  obtain ⟨B', hB'⟩ := hψ _ b
  refine ⟨(B.equiv B' (Equiv.refl _)).toModuleIso, fun x => ?_⟩
  have h : (B.equiv B' (Equiv.refl _)).toLinearMap.compMultilinearMap φ = ψ := by
    refine Module.Basis.ext_multilinear b fun σ => ?_
    refine (congrArg (B.equiv B' (Equiv.refl _)) (hB σ).symm).trans ?_
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, hB']
  exact DFunLike.congr_fun h x

end Published5.VectorSpaces
