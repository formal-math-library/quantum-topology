import Canon.StringNet.StateSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The state space of a cell decomposition: generators, components and dimension

The state space `StringNet.stateSpace` is spanned by the tensor products of vertex colours in
the summands of the labellings. This file names these vectors, the projections to the summands
and the linear maps out of a summand given by multilinear maps, and computes the dimension of a
summand.

## Main definitions

* `StringNet.labelTprod`: the tensor product of the vertex colours of the faces, as a vector of
  the summand of a labelling.
* `StringNet.labelLift`: the linear map out of the summand of a labelling given by a multilinear
  function of the vertex colours.
* `StringNet.labelProj`: the projection of the state space to the summand of a labelling.
* `StringNet.stateSpace_hom_ext`: linear maps out of the state space that agree on the tensor
  products of vertex colours are equal.
* `StringNet.stateSpaceMap`: the map of state spaces given by maps of the summands, with
  `StringNet.stateSpaceMap_bijective`.
* `StringNet.finrank_labelSpace`: the dimension of the summand of a labelling.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct DirectSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The tensor product of the vertex colours `ψ f` of the faces, for the labelling `l`, as a
multilinear function with values in the summand of `l`. -/
noncomputable def labelTprod (l : E → SimpleClass C) :
    MultilinearMap k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
      (labelSpace k C M o base l) :=
  PiTensorProduct.tprod k

variable {k M o base}

/-- The linear map out of the summand of a labelling given by a multilinear function of the
vertex colours of the faces. -/
noncomputable def labelLift {W : Type*} [AddCommGroup W] [Module k W] {l : E → SimpleClass C}
    (m : MultilinearMap k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) W) :
    labelSpace k C M o base l →ₗ[k] W :=
  PiTensorProduct.lift m

/-- The value of the lifted map on a tensor product of vertex colours. -/
@[simp]
theorem labelLift_labelTprod {W : Type*} [AddCommGroup W] [Module k W] {l : E → SimpleClass C}
    (m : MultilinearMap k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) W)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    labelLift m (labelTprod k M o base l ψ) = m ψ :=
  PiTensorProduct.lift.tprod ψ

/-- Two linear maps out of the summand of a labelling that agree on the tensor products of
vertex colours are equal. -/
theorem labelSpace_hom_ext {W : Type*} [AddCommGroup W] [Module k W] {l : E → SimpleClass C}
    {φ φ' : labelSpace k C M o base l →ₗ[k] W}
    (h : ∀ ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f,
      φ (labelTprod k M o base l ψ) = φ' (labelTprod k M o base l ψ)) : φ = φ' :=
  PiTensorProduct.ext (MultilinearMap.ext h)

/-- Two linear maps out of the state space that agree on the tensor products of vertex colours
in the summands of all labellings are equal. -/
theorem stateSpace_hom_ext {W : Type*} [AddCommGroup W] [Module k W]
    {φ φ' : labelSumSpace k C M o base →ₗ[k] W}
    (h : ∀ (l : E → SimpleClass C)
      (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      φ (labelIncl k C M o base l (labelTprod k M o base l ψ)) =
        φ' (labelIncl k C M o base l (labelTprod k M o base l ψ))) : φ = φ' := by
  classical
  exact DirectSum.linearMap_ext k fun l => labelSpace_hom_ext (h l)

variable (k C M o base) in
/-- The projection of the state space to the summand of the labelling `l`. -/
noncomputable def labelProj (l : E → SimpleClass C) :
    labelSumSpace k C M o base →ₗ[k] labelSpace k C M o base l :=
  DirectSum.component k (E → SimpleClass C) (fun l => labelSpace k C M o base l) l

/-- The projection to the summand of a labelling is a left inverse of the inclusion. -/
@[simp]
theorem labelProj_labelIncl_self (l : E → SimpleClass C) (x : labelSpace k C M o base l) :
    labelProj k C M o base l (labelIncl k C M o base l x) = x := by
  classical
  exact DirectSum.component.lof_self k l x

/-- The projection to the summand of a labelling vanishes on the other summands. -/
theorem labelProj_labelIncl_of_ne {l l' : E → SimpleClass C} (h : l' ≠ l)
    (x : labelSpace k C M o base l') :
    labelProj k C M o base l (labelIncl k C M o base l' x) = 0 := by
  classical
  exact (DirectSum.component.of k l l' x).trans (dif_neg h)

/-- Two vectors of the state space with the same projections to all summands are equal. -/
theorem stateSpace_ext {x y : labelSumSpace k C M o base}
    (h : ∀ l, labelProj k C M o base l x = labelProj k C M o base l y) : x = y :=
  DirectSum.ext_component k h

/-- The inclusion of the summand of a labelling is injective. -/
theorem labelIncl_injective (l : E → SimpleClass C) :
    Function.Injective (labelIncl k C M o base l) := fun x y h => by
  rw [← labelProj_labelIncl_self l x, ← labelProj_labelIncl_self l y, h]

/-- Two linear maps out of the state space that agree on the summands of all labellings are
equal. -/
theorem stateSpace_hom_ext' {W : Type*} [AddCommGroup W] [Module k W]
    {φ φ' : labelSumSpace k C M o base →ₗ[k] W}
    (h : ∀ l : E → SimpleClass C,
      φ ∘ₗ labelIncl k C M o base l = φ' ∘ₗ labelIncl k C M o base l) : φ = φ' := by
  classical
  exact DirectSum.linearMap_ext k h

section Map

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {base' : F' → D'}

/-- The linear map between the state spaces of two cell decompositions given by a map `σ` of
the labellings and, for every labelling `l`, a linear map from the summand of `l` to the summand
of `σ l`. -/
noncomputable def stateSpaceMap (σ : (E → SimpleClass C) → (E' → SimpleClass C))
    (e : ∀ l, labelSpace k C M o base l →ₗ[k] labelSpace k C M' o' base' (σ l)) :
    labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base' :=
  open Classical in
  DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M' o' base') fun l =>
    labelIncl k C M' o' base' (σ l) ∘ₗ e l

/-- The map of state spaces given by maps of the summands, on the summand of a labelling. -/
@[simp]
theorem stateSpaceMap_labelIncl (σ : (E → SimpleClass C) → (E' → SimpleClass C))
    (e : ∀ l, labelSpace k C M o base l →ₗ[k] labelSpace k C M' o' base' (σ l))
    (l : E → SimpleClass C) (x : labelSpace k C M o base l) :
    stateSpaceMap σ e (labelIncl k C M o base l x) = labelIncl k C M' o' base' (σ l) (e l x) := by
  classical
  exact DirectSum.toModule_lof k l x

/-- The map of state spaces given by a bijection of the labellings and linear equivalences of
the summands is bijective. -/
theorem stateSpaceMap_bijective (σ : (E → SimpleClass C) ≃ (E' → SimpleClass C))
    (e : ∀ l, labelSpace k C M o base l ≃ₗ[k] labelSpace k C M' o' base' (σ l)) :
    Function.Bijective (stateSpaceMap σ fun l => (e l).toLinearMap) := by
  constructor
  · have key : ∀ l,
        labelProj k C M' o' base' (σ l) ∘ₗ stateSpaceMap σ (fun l => (e l).toLinearMap) =
          (e l).toLinearMap ∘ₗ labelProj k C M o base l := by
      intro l
      refine stateSpace_hom_ext' fun l₁ => LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, stateSpaceMap_labelIncl, LinearEquiv.coe_coe]
      by_cases h : l₁ = l
      · subst h
        rw [labelProj_labelIncl_self, labelProj_labelIncl_self]
      · rw [labelProj_labelIncl_of_ne h, labelProj_labelIncl_of_ne fun h' => h (σ.injective h'),
          map_zero]
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine stateSpace_ext fun l => ?_
    have h := LinearMap.congr_fun (key l) x
    rw [LinearMap.comp_apply, hx, map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [map_zero]
    exact (e l).map_eq_zero_iff.1 h.symm
  · rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ
      (LinearMap.range (stateSpaceMap σ fun l => (e l).toLinearMap)), LinearMap.ker_eq_top]
    refine stateSpace_hom_ext' fun l' => LinearMap.ext fun y => ?_
    obtain ⟨l, rfl⟩ := σ.surjective l'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨labelIncl k C M o base l ((e l).symm y), by
      rw [stateSpaceMap_labelIncl, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]⟩

end Map

/-- The summand of a labelling is finite-dimensional when the morphism spaces are. -/
instance [∀ X Y : C, Module.Finite k (X ⟶ Y)] (l : E → SimpleClass C) :
    Module.Finite k (labelSpace k C M o base l) :=
  haveI : Finite F := Finite.of_surjective _ M.face_surjective
  inferInstanceAs (Module.Finite k
    (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)))

/-- The dimension of the summand of a labelling: the product over the faces of the dimensions
of the spaces of vertex colours. -/
theorem finrank_labelSpace [Fintype F] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (l : E → SimpleClass C) :
    Module.finrank k (labelSpace k C M o base l) =
      ∏ f, Module.finrank k (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) := by
  classical
  refine (Module.finrank_eq_card_basis (Basis.piTensorProduct fun f =>
    Module.finBasis k (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))).trans ?_
  simp

end StringNet
