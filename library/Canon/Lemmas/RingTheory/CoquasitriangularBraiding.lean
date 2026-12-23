import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Bilinear forms on a bialgebra and maps between tensor products of comodules

For a bialgebra `H` over `k`, a linear form `r` on `H ⊗ H` and left coactions `ρX`, `ρY` on
modules `X`, `Y`, the map `braidMap r ρX ρY : X ⊗ Y → Y ⊗ X` sends `x ⊗ y` to
`∑ r (y₋₁ ⊗ x₋₁) • y₀ ⊗ x₀`. This file shows, on the level of linear maps, that

* it is natural in comodule morphisms (`braidMap_natural`);
* it is colinear exactly when `r` intertwines the product with the opposite product
  (`tensorCoaction_comp_braidMap`, `intertwine_of_colinear`);
* each hexagon holds exactly when `r` is multiplicative in the corresponding argument
  (`braidMap_tensorCoaction_right`, `mulLeft_of_hexagon`, `braidMap_tensorCoaction_left`,
  `mulRight_of_hexagon`);
* it is inverted by the map of a convolution inverse (`braidMap_comp_braidMap`);
* over free modules, every map that is natural with respect to the matrix coefficient morphisms
  `X → H`, `Y → H` is of this form (`eq_braidMap_of_natural`).
-/

noncomputable section

open scoped TensorProduct
open TensorProduct Coalgebra

namespace ComoduleBraiding

variable {k H X Y Z X' Y' : Type*} [CommRing k] [Ring H] [Bialgebra k H]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']

/-- The contraction `(a ⊗ x) ⊗ (b ⊗ y) ↦ r (b ⊗ a) • y ⊗ x`. -/
def pairFlip (r : H ⊗[k] H →ₗ[k] k) : (H ⊗[k] X) ⊗[k] (H ⊗[k] Y) →ₗ[k] Y ⊗[k] X :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ
    map (r ∘ₗ (TensorProduct.comm k H H).toLinearMap) (TensorProduct.comm k X Y).toLinearMap ∘ₗ
      (tensorTensorTensorComm k H X H Y).toLinearMap

/-- The multiplication `(a ⊗ x) ⊗ (b ⊗ y) ↦ a * b ⊗ (x ⊗ y)`. -/
def mulTensor : (H ⊗[k] X) ⊗[k] (H ⊗[k] Y) →ₗ[k] H ⊗[k] (X ⊗[k] Y) :=
  (LinearMap.mul' k H).rTensor (X ⊗[k] Y) ∘ₗ
    (tensorTensorTensorComm k H X H Y).toLinearMap

/-- On simple tensors the pairing flip applies the form to the bialgebra parts and swaps the others.
-/
@[simp] theorem pairFlip_tmul (r : H ⊗[k] H →ₗ[k] k) (a b : H) (x : X) (y : Y) :
    pairFlip r ((a ⊗ₜ[k] x) ⊗ₜ[k] (b ⊗ₜ[k] y)) = r (b ⊗ₜ a) • (y ⊗ₜ[k] x) := by
  simp [pairFlip]

/-- On simple tensors `mulTensor` multiplies the bialgebra parts. -/
@[simp] theorem mulTensor_tmul (a b : H) (x : X) (y : Y) :
    mulTensor ((a ⊗ₜ[k] x) ⊗ₜ[k] (b ⊗ₜ[k] y)) = (a * b) ⊗ₜ[k] (x ⊗ₜ[k] y) := by
  simp [mulTensor]

/-- The map `x ⊗ y ↦ ∑ r (y₋₁ ⊗ x₋₁) • y₀ ⊗ x₀` of a form `r` and two coactions. -/
def braidMap (r : H ⊗[k] H →ₗ[k] k) (ρX : X →ₗ[k] H ⊗[k] X) (ρY : Y →ₗ[k] H ⊗[k] Y) :
    X ⊗[k] Y →ₗ[k] Y ⊗[k] X :=
  pairFlip r ∘ₗ map ρX ρY

/-- The coaction on a tensor product of two comodules. -/
def tensorCoaction (ρX : X →ₗ[k] H ⊗[k] X) (ρY : Y →ₗ[k] H ⊗[k] Y) :
    X ⊗[k] Y →ₗ[k] H ⊗[k] (X ⊗[k] Y) :=
  mulTensor ∘ₗ map ρX ρY

/-- The braiding map on a simple tensor is the pairing flip of the two coactions. -/
@[simp] theorem braidMap_tmul (r : H ⊗[k] H →ₗ[k] k) (ρX : X →ₗ[k] H ⊗[k] X)
    (ρY : Y →ₗ[k] H ⊗[k] Y) (x : X) (y : Y) :
    braidMap r ρX ρY (x ⊗ₜ y) = pairFlip r (ρX x ⊗ₜ ρY y) := rfl

/-- The tensor coaction on a simple tensor multiplies the two coactions. -/
@[simp] theorem tensorCoaction_tmul (ρX : X →ₗ[k] H ⊗[k] X) (ρY : Y →ₗ[k] H ⊗[k] Y)
    (x : X) (y : Y) : tensorCoaction ρX ρY (x ⊗ₜ y) = mulTensor (ρX x ⊗ₜ ρY y) := rfl

/-- The pairing flip is natural in the two modules. -/
theorem pairFlip_natural (r : H ⊗[k] H →ₗ[k] k) (f : X →ₗ[k] X') (g : Y →ₗ[k] Y')
    (u : H ⊗[k] X) (v : H ⊗[k] Y) :
    map g f (pairFlip r (u ⊗ₜ v)) = pairFlip r (f.lTensor H u ⊗ₜ g.lTensor H v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul b y => simp

/-- The map `mulTensor` is natural in the two modules. -/
theorem mulTensor_natural (f : X →ₗ[k] X') (g : Y →ₗ[k] Y') (u : H ⊗[k] X) (v : H ⊗[k] Y) :
    (map f g).lTensor H (mulTensor (u ⊗ₜ v)) = mulTensor (f.lTensor H u ⊗ₜ g.lTensor H v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul b y => simp

/-- `braidMap` is natural in morphisms of comodules. -/
theorem braidMap_natural (r : H ⊗[k] H →ₗ[k] k) {ρX : X →ₗ[k] H ⊗[k] X}
    {ρY : Y →ₗ[k] H ⊗[k] Y} {ρX' : X' →ₗ[k] H ⊗[k] X'} {ρY' : Y' →ₗ[k] H ⊗[k] Y'}
    {f : X →ₗ[k] X'} {g : Y →ₗ[k] Y'} (hf : ρX' ∘ₗ f = f.lTensor H ∘ₗ ρX)
    (hg : ρY' ∘ₗ g = g.lTensor H ∘ₗ ρY) :
    braidMap r ρX' ρY' ∘ₗ map f g = map g f ∘ₗ braidMap r ρX ρY := by
  refine TensorProduct.ext' fun x y => ?_
  have h₁ : ρX' (f x) = f.lTensor H (ρX x) := LinearMap.congr_fun hf x
  have h₂ : ρY' (g y) = g.lTensor H (ρY y) := LinearMap.congr_fun hg y
  simp [pairFlip_natural, h₁, h₂]

section Coaction

variable {ρX : X →ₗ[k] H ⊗[k] X} {ρY : Y →ₗ[k] H ⊗[k] Y} {ρZ : Z →ₗ[k] H ⊗[k] Z}

/-- Coassociativity of a coaction, applied to an element. -/
theorem coaction_coassoc_apply
    (hX : (TensorProduct.assoc k H H X).toLinearMap ∘ₗ comul.rTensor X ∘ₗ ρX =
      ρX.lTensor H ∘ₗ ρX) (x : X) :
    ρX.lTensor H (ρX x) = TensorProduct.assoc k H H X (comul.rTensor X (ρX x)) :=
  (LinearMap.congr_fun hX x).symm

/-- A form intertwining the product with the opposite product gives a colinear map. -/
theorem tensorCoaction_comp_braidMap (r : H ⊗[k] H →ₗ[k] k)
    (hX : (TensorProduct.assoc k H H X).toLinearMap ∘ₗ comul.rTensor X ∘ₗ ρX =
      ρX.lTensor H ∘ₗ ρX)
    (hY : (TensorProduct.assoc k H H Y).toLinearMap ∘ₗ comul.rTensor Y ∘ₗ ρY =
      ρY.lTensor H ∘ₗ ρY)
    (hr : ∀ h g : H,
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k g).index,
        r ((ℛ k h).left i ⊗ₜ (ℛ k g).left j) • ((ℛ k h).right i * (ℛ k g).right j) =
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k g).index,
        r ((ℛ k h).right i ⊗ₜ (ℛ k g).right j) • ((ℛ k g).left j * (ℛ k h).left i)) :
    tensorCoaction ρY ρX ∘ₗ braidMap r ρX ρY =
      (braidMap r ρX ρY).lTensor H ∘ₗ tensorCoaction ρX ρY := by
  have key : ∀ (u : H ⊗[k] X) (v : H ⊗[k] Y),
      mulTensor (pairFlip r (TensorProduct.assoc k H H X (comul.rTensor X u) ⊗ₜ
        TensorProduct.assoc k H H Y (comul.rTensor Y v))) =
      (pairFlip r).lTensor H (mulTensor (TensorProduct.assoc k H H X (comul.rTensor X u) ⊗ₜ
        TensorProduct.assoc k H H Y (comul.rTensor Y v))) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, add_tmul, h₁, h₂]
    | tmul a x =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [map_add, tmul_add, h₁, h₂]
      | tmul b y =>
        have h := congrArg (fun w : H => w ⊗ₜ[k] (y ⊗ₜ[k] x)) (hr b a)
        simp only [sum_tmul, ← smul_tmul'] at h
        simp only [LinearMap.rTensor_tmul, ← (ℛ k a).eq, ← (ℛ k b).eq, sum_tmul, map_sum,
          tmul_sum, TensorProduct.assoc_tmul, pairFlip_tmul, mulTensor_tmul, map_smul,
          LinearMap.lTensor_tmul, tmul_smul]
        exact h
  refine TensorProduct.ext' fun x y => ?_
  have e : tensorCoaction ρY ρX (pairFlip r (ρX x ⊗ₜ ρY y)) =
      mulTensor (pairFlip r (ρX.lTensor H (ρX x) ⊗ₜ ρY.lTensor H (ρY y))) := by
    rw [← pairFlip_natural]; rfl
  simp only [LinearMap.comp_apply, braidMap_tmul, tensorCoaction_tmul]
  rw [e, braidMap, LinearMap.lTensor_comp, LinearMap.comp_apply, mulTensor_natural,
    coaction_coassoc_apply hX, coaction_coassoc_apply hY, key]

/-- The hexagon in the right factor from multiplicativity in the left argument. -/
theorem braidMap_tensorCoaction_right (r : H ⊗[k] H →ₗ[k] k)
    (hX : (TensorProduct.assoc k H H X).toLinearMap ∘ₗ comul.rTensor X ∘ₗ ρX =
      ρX.lTensor H ∘ₗ ρX)
    (hr : ∀ g h l : H, r ((g * h) ⊗ₜ l) =
      ∑ i ∈ (ℛ k l).index, r (g ⊗ₜ (ℛ k l).left i) * r (h ⊗ₜ (ℛ k l).right i))
    (x : X) (y : Y) (z : Z) :
    TensorProduct.assoc k Y Z X (braidMap r ρX (tensorCoaction ρY ρZ) (x ⊗ₜ (y ⊗ₜ z))) =
      (braidMap r ρX ρZ).lTensor Y
        (TensorProduct.assoc k Y X Z (braidMap r ρX ρY (x ⊗ₜ y) ⊗ₜ z)) := by
  have key : ∀ (u : H ⊗[k] X) (v : H ⊗[k] Y) (w : H ⊗[k] Z),
      TensorProduct.assoc k Y Z X (pairFlip r (u ⊗ₜ mulTensor (v ⊗ₜ w))) =
      pairFlip r ((pairFlip r ∘ₗ (TensorProduct.mk k (H ⊗[k] X) (H ⊗[k] Z)).flip w).lTensor H
        (TensorProduct.assoc k H H X (comul.rTensor X u)) ⊗ₜ v) := by
    intro u v w
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
    | tmul a x =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [add_tmul, tmul_add, map_add, h₁, h₂]
      | tmul b y =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ h₁ h₂ =>
          simp only [tmul_add, map_add, h₁, h₂, LinearMap.comp_add, LinearMap.lTensor_add,
            LinearMap.add_apply, add_tmul]
        | tmul c z =>
          simp [← (ℛ k a).eq, sum_tmul, ← smul_tmul', tmul_smul, smul_smul, hr b c a, Finset.sum_smul, mul_comm]
  have move : ∀ t : Y ⊗[k] X,
      (braidMap r ρX ρZ).lTensor Y (TensorProduct.assoc k Y X Z (t ⊗ₜ z)) =
      ((pairFlip r ∘ₗ (TensorProduct.mk k (H ⊗[k] X) (H ⊗[k] Z)).flip (ρZ z)) ∘ₗ ρX).lTensor Y
        t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
    | tmul y x => simp
  simp only [braidMap_tmul, tensorCoaction_tmul]
  rw [move, LinearMap.lTensor_def, pairFlip_natural, LinearMap.lTensor_id, LinearMap.id_apply,
    LinearMap.lTensor_comp, LinearMap.comp_apply, coaction_coassoc_apply hX, key]

/-- The hexagon in the left factor from multiplicativity in the right argument. -/
theorem braidMap_tensorCoaction_left (r : H ⊗[k] H →ₗ[k] k)
    (hZ : (TensorProduct.assoc k H H Z).toLinearMap ∘ₗ comul.rTensor Z ∘ₗ ρZ =
      ρZ.lTensor H ∘ₗ ρZ)
    (hr : ∀ h l g : H, r (h ⊗ₜ (l * g)) =
      ∑ i ∈ (ℛ k h).index, r ((ℛ k h).left i ⊗ₜ g) * r ((ℛ k h).right i ⊗ₜ l))
    (x : X) (y : Y) (z : Z) :
    (TensorProduct.assoc k Z X Y).symm
        (braidMap r (tensorCoaction ρX ρY) ρZ ((x ⊗ₜ y) ⊗ₜ z)) =
      (braidMap r ρX ρZ).rTensor Y
        ((TensorProduct.assoc k X Z Y).symm (x ⊗ₜ braidMap r ρY ρZ (y ⊗ₜ z))) := by
  have key : ∀ (u : H ⊗[k] X) (v : H ⊗[k] Y) (w : H ⊗[k] Z),
      (TensorProduct.assoc k Z X Y).symm (pairFlip r (mulTensor (u ⊗ₜ v) ⊗ₜ w)) =
      pairFlip r (v ⊗ₜ (pairFlip r ∘ₗ TensorProduct.mk k (H ⊗[k] X) (H ⊗[k] Z) u).lTensor H
        (TensorProduct.assoc k H H Z (comul.rTensor Z w))) := by
    intro u v w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul c z =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [add_tmul, tmul_add, map_add, h₁, h₂]
      | tmul b y =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ h₁ h₂ =>
          simp only [add_tmul, map_add, h₁, h₂, LinearMap.comp_add, LinearMap.lTensor_add,
            LinearMap.add_apply, tmul_add]
        | tmul a x =>
          simp [← (ℛ k c).eq, sum_tmul, tmul_sum, tmul_smul, smul_smul, hr c a b,
            Finset.sum_smul, mul_comm]
  have move : ∀ t : Z ⊗[k] Y,
      (braidMap r ρX ρZ).rTensor Y ((TensorProduct.assoc k X Z Y).symm (x ⊗ₜ t)) =
      ((pairFlip r ∘ₗ TensorProduct.mk k (H ⊗[k] X) (H ⊗[k] Z) (ρX x)) ∘ₗ ρZ).rTensor Y t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul z y => simp
  simp only [braidMap_tmul, tensorCoaction_tmul]
  rw [move, LinearMap.rTensor_def, pairFlip_natural, LinearMap.lTensor_id, LinearMap.id_apply,
    LinearMap.lTensor_comp, LinearMap.comp_apply, coaction_coassoc_apply hZ, key]

/-- The map of a convolution inverse inverts `braidMap`. -/
theorem braidMap_comp_braidMap (r s : H ⊗[k] H →ₗ[k] k)
    (hX : (TensorProduct.assoc k H H X).toLinearMap ∘ₗ comul.rTensor X ∘ₗ ρX =
      ρX.lTensor H ∘ₗ ρX)
    (hY : (TensorProduct.assoc k H H Y).toLinearMap ∘ₗ comul.rTensor Y ∘ₗ ρY =
      ρY.lTensor H ∘ₗ ρY)
    (hεX : counit.rTensor X ∘ₗ ρX = TensorProduct.mk k k X 1)
    (hεY : counit.rTensor Y ∘ₗ ρY = TensorProduct.mk k k Y 1)
    (hrs : ∀ a b : H, ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        r ((ℛ k b).left j ⊗ₜ (ℛ k a).left i) * s ((ℛ k a).right i ⊗ₜ (ℛ k b).right j) =
      counit a * counit b) :
    braidMap s ρY ρX ∘ₗ braidMap r ρX ρY = LinearMap.id := by
  have key : ∀ (u : H ⊗[k] X) (v : H ⊗[k] Y),
      pairFlip s (pairFlip r (TensorProduct.assoc k H H X (comul.rTensor X u) ⊗ₜ
        TensorProduct.assoc k H H Y (comul.rTensor Y v))) =
      (TensorProduct.lid k X (counit.rTensor X u)) ⊗ₜ[k]
        (TensorProduct.lid k Y (counit.rTensor Y v)) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, add_tmul, h₁, h₂]
    | tmul a x =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [map_add, tmul_add, h₁, h₂]
      | tmul b y =>
        simp only [LinearMap.rTensor_tmul, ← (ℛ k a).eq, ← (ℛ k b).eq, sum_tmul, map_sum,
          tmul_sum, TensorProduct.assoc_tmul, pairFlip_tmul, map_smul, TensorProduct.lid_tmul,
          ← smul_tmul', tmul_smul, smul_smul, ← Finset.sum_smul]
        rw [Finset.sum_comm, hrs, mul_comm]
  refine TensorProduct.ext' fun x y => ?_
  have h₁ : counit.rTensor X (ρX x) = 1 ⊗ₜ x := LinearMap.congr_fun hεX x
  have h₂ : counit.rTensor Y (ρY y) = 1 ⊗ₜ y := LinearMap.congr_fun hεY y
  simp only [LinearMap.comp_apply, braidMap_tmul, LinearMap.id_apply]
  rw [braidMap, LinearMap.comp_apply, pairFlip_natural, coaction_coassoc_apply hX,
    coaction_coassoc_apply hY, key, h₁, h₂]
  simp

end Coaction

section MatrixCoefficient

/-- The matrix coefficient morphism `x ↦ ∑ f x₀ • x₋₁` of a functional `f`. -/
def matCoeff (ρX : X →ₗ[k] H ⊗[k] X) (f : X →ₗ[k] k) : X →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ ρX

variable {ρX : X →ₗ[k] H ⊗[k] X}

/-- A matrix coefficient morphism is a morphism to the regular comodule. -/
theorem comul_comp_matCoeff (f : X →ₗ[k] k)
    (hX : (TensorProduct.assoc k H H X).toLinearMap ∘ₗ comul.rTensor X ∘ₗ ρX =
      ρX.lTensor H ∘ₗ ρX) :
    comul ∘ₗ matCoeff ρX f = (matCoeff ρX f).lTensor H ∘ₗ ρX := by
  have key : ∀ u : H ⊗[k] X, comul (TensorProduct.rid k H (f.lTensor H u)) =
      ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H).lTensor H
        (TensorProduct.assoc k H H X (comul.rTensor X u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a x => simp [← (ℛ k a).eq, sum_tmul, Finset.smul_sum, tmul_smul]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    show matCoeff ρX f = ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H) ∘ₗ ρX from rfl,
    LinearMap.lTensor_comp _ ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H) ρX,
    LinearMap.comp_apply (f := LinearMap.lTensor H _), coaction_coassoc_apply hX x]
  exact key (ρX x)

/-- The counit sends a matrix coefficient back to its functional. -/
theorem counit_comp_matCoeff (f : X →ₗ[k] k)
    (hεX : counit.rTensor X ∘ₗ ρX = TensorProduct.mk k k X 1) :
    counit ∘ₗ matCoeff ρX f = f := by
  have key : ∀ u : H ⊗[k] X, counit (TensorProduct.rid k H (f.lTensor H u)) =
      f (TensorProduct.lid k X (counit.rTensor X u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a x => simp [mul_comm]
  refine LinearMap.ext fun x => (key (ρX x)).trans ?_
  have h : counit.rTensor X (ρX x) = 1 ⊗ₜ x := LinearMap.congr_fun hεX x
  simp [h]

variable {ρY : Y →ₗ[k] H ⊗[k] Y}

/-- Functionals applied to `braidMap` evaluate the form on matrix coefficients. -/
theorem functional_braidMap (r : H ⊗[k] H →ₗ[k] k) (f : X →ₗ[k] k) (g : Y →ₗ[k] k)
    (x : X) (y : Y) :
    LinearMap.mul' k k (map g f (braidMap r ρX ρY (x ⊗ₜ y))) =
      r (matCoeff ρY g y ⊗ₜ matCoeff ρX f x) := by
  have key : ∀ (u : H ⊗[k] X) (v : H ⊗[k] Y),
      LinearMap.mul' k k (map g f (pairFlip r (u ⊗ₜ v))) =
      r (TensorProduct.rid k H (g.lTensor H v) ⊗ₜ TensorProduct.rid k H (f.lTensor H u)) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, add_tmul, tmul_add, h₁, h₂]
    | tmul a x =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [map_add, tmul_add, add_tmul, h₁, h₂]
      | tmul b y =>
        simp [← smul_tmul', tmul_smul]
        ring
  exact key (ρX x) (ρY y)

/-- Products of functionals separate the points of a tensor product of free modules. -/
theorem eq_of_functionals [Module.Free k X] [Module.Free k Y] {t t' : Y ⊗[k] X}
    (h : ∀ (g : Y →ₗ[k] k) (f : X →ₗ[k] k),
      LinearMap.mul' k k (map g f t) = LinearMap.mul' k k (map g f t')) : t = t' := by
  let bY := Module.Free.chooseBasis k Y
  let bX := Module.Free.chooseBasis k X
  refine (bY.tensorProduct bX).ext_elem fun ⟨i, j⟩ => ?_
  have key : ∀ u : Y ⊗[k] X, (bY.tensorProduct bX).repr u (i, j) =
      LinearMap.mul' k k (map (bY.coord i) (bX.coord j) u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]
    | tmul y x => simp [Module.Basis.coord_apply, mul_comm]
  rw [key, key, h]

/-- A map natural with respect to matrix coefficient morphisms is a `braidMap`. -/
theorem eq_braidMap_of_natural [Module.Free k X] [Module.Free k Y]
    (hεX : counit.rTensor X ∘ₗ ρX = TensorProduct.mk k k X 1)
    (hεY : counit.rTensor Y ∘ₗ ρY = TensorProduct.mk k k Y 1)
    (T : X ⊗[k] Y →ₗ[k] Y ⊗[k] X) (TH : H ⊗[k] H →ₗ[k] H ⊗[k] H)
    (hT : ∀ (f : X →ₗ[k] k) (g : Y →ₗ[k] k),
      map (matCoeff ρY g) (matCoeff ρX f) ∘ₗ T = TH ∘ₗ map (matCoeff ρX f) (matCoeff ρY g)) :
    T = braidMap (LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ TH ∘ₗ
      (TensorProduct.comm k H H).toLinearMap) ρX ρY := by
  refine TensorProduct.ext' fun x y => eq_of_functionals fun g f => ?_
  have h : map (matCoeff ρY g) (matCoeff ρX f) (T (x ⊗ₜ y)) =
      TH (matCoeff ρX f x ⊗ₜ matCoeff ρY g y) := LinearMap.congr_fun (hT f g) (x ⊗ₜ y)
  rw [functional_braidMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  rw [← h, TensorProduct.map_map, counit_comp_matCoeff f hεX, counit_comp_matCoeff g hεY]

end MatrixCoefficient

section Regular

/-- The counit is the unit of the matrix coefficient construction on the regular comodule. -/
@[simp] theorem matCoeff_comul_counit (a : H) :
    matCoeff (comul (R := k) (A := H)) counit a = a := by
  simp [matCoeff]

/-- The matrix coefficient of `counit ⊗ counit` on `H ⊗ H` is the product. -/
theorem matCoeff_tensorCoaction_counit (a b : H) :
    matCoeff (tensorCoaction (comul (R := k) (A := H)) comul)
      (LinearMap.mul' k k ∘ₗ map counit counit) (a ⊗ₜ b) = a * b := by
  have key : ∀ u v : H ⊗[k] H,
      TensorProduct.rid k H ((LinearMap.mul' k k ∘ₗ map counit counit).lTensor H
        (mulTensor (u ⊗ₜ v))) =
      TensorProduct.rid k H (counit.lTensor H u) * TensorProduct.rid k H (counit.lTensor H v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, add_tmul, add_mul, h₁, h₂]
    | tmul a a' =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [map_add, tmul_add, mul_add, h₁, h₂]
      | tmul b b' => simp [smul_smul, mul_comm]
  simpa [matCoeff] using key (comul a) (comul b)

/-- A colinear map on the regular comodule makes the form intertwine the product with the opposite
product. -/
theorem intertwine_of_colinear (r : H ⊗[k] H →ₗ[k] k)
    (h : tensorCoaction comul comul ∘ₗ braidMap r comul comul =
      (braidMap r (comul (R := k) (A := H)) comul).lTensor H ∘ₗ tensorCoaction comul comul)
    (a b : H) :
    ∑ i ∈ (ℛ k b).index, ∑ j ∈ (ℛ k a).index,
        r ((ℛ k b).left i ⊗ₜ (ℛ k a).left j) • ((ℛ k b).right i * (ℛ k a).right j) =
      ∑ i ∈ (ℛ k b).index, ∑ j ∈ (ℛ k a).index,
        r ((ℛ k b).right i ⊗ₜ (ℛ k a).right j) • ((ℛ k a).left j * (ℛ k b).left i) := by
  have h' := congrArg (fun t => TensorProduct.rid k H
    ((LinearMap.mul' k k ∘ₗ map counit counit).lTensor H t))
    (LinearMap.congr_fun h (a ⊗ₜ b))
  have hl : ∀ t : H ⊗[k] H,
      TensorProduct.rid k H ((LinearMap.mul' k k ∘ₗ map counit counit).lTensor H
        (tensorCoaction (comul (R := k) (A := H)) comul t)) = LinearMap.mul' k H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c d => exact matCoeff_tensorCoaction_counit c d
  have hr : ∀ c d : H, LinearMap.mul' k k (map counit counit
      (pairFlip r (comul (R := k) c ⊗ₜ comul (R := k) d))) = r (d ⊗ₜ c) := by
    intro c d
    rw [← braidMap_tmul r comul comul c d, functional_braidMap, matCoeff_comul_counit,
      matCoeff_comul_counit]
  simp only [LinearMap.comp_apply, hl] at h'
  simp only [tensorCoaction_tmul, braidMap_tmul] at h'
  simpa [← (ℛ k a).eq, ← (ℛ k b).eq, sum_tmul, tmul_sum, map_sum, hr] using h'

/-- The equation satisfied by convolution inverses on `H ⊗ H`, written with representations. -/
theorem convMul_eq_one_iff (r t : H ⊗[k] H →ₗ[k] k) :
    WithConv.toConv r * WithConv.toConv t = 1 ↔ ∀ a b : H,
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        r ((ℛ k a).left i ⊗ₜ (ℛ k b).left j) * t ((ℛ k a).right i ⊗ₜ (ℛ k b).right j) =
      counit a * counit b := by
  have key : ∀ a b : H, (WithConv.toConv r * WithConv.toConv t) (a ⊗ₜ b) =
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        r ((ℛ k a).left i ⊗ₜ (ℛ k b).left j) * t ((ℛ k a).right i ⊗ₜ (ℛ k b).right j) := by
    intro a b
    simp [← (ℛ k a).eq, ← (ℛ k b).eq, sum_tmul, tmul_sum, map_sum,
      Finset.sum_comm (s := (ℛ k b).index)]
  constructor
  · intro h a b
    rw [← key, h]
    simp [mul_comm]
  · intro h
    refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
    change (WithConv.toConv r * WithConv.toConv t) (a ⊗ₜ b) = _
    rw [key, h]
    simp [mul_comm]

/-- If two maps of forms compose to the identity on the regular comodule, then the forms are
inverse for convolution. -/
theorem sum_eq_of_braidMap_comp_braidMap (r s : H ⊗[k] H →ₗ[k] k)
    (h : braidMap s comul comul ∘ₗ braidMap r (comul (R := k) (A := H)) comul = LinearMap.id)
    (a b : H) :
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        r ((ℛ k b).left j ⊗ₜ (ℛ k a).left i) * s ((ℛ k a).right i ⊗ₜ (ℛ k b).right j) =
      counit a * counit b := by
  have hr : ∀ c d : H, LinearMap.mul' k k (map counit counit
      (pairFlip s (comul (R := k) c ⊗ₜ comul (R := k) d))) = s (d ⊗ₜ c) := by
    intro c d
    rw [← braidMap_tmul s comul comul c d, functional_braidMap, matCoeff_comul_counit,
      matCoeff_comul_counit]
  have h' := congrArg (fun t => LinearMap.mul' k k (map counit counit t))
    (LinearMap.congr_fun h (a ⊗ₜ b))
  simpa [← (ℛ k a).eq, ← (ℛ k b).eq, sum_tmul, tmul_sum, map_sum, hr,
    Finset.sum_comm (s := (ℛ k b).index)] using h'

/-- A hexagon on the regular comodule makes the form multiplicative in the left argument. -/
theorem mulLeft_of_hexagon (r : H ⊗[k] H →ₗ[k] k) (a b c : H)
    (h : TensorProduct.assoc k H H H (braidMap r (comul (R := k) (A := H))
        (tensorCoaction comul comul) (a ⊗ₜ (b ⊗ₜ c))) =
      (braidMap r (comul (R := k) (A := H)) comul).lTensor H
        (TensorProduct.assoc k H H H
          (braidMap r (comul (R := k) (A := H)) comul (a ⊗ₜ b) ⊗ₜ c))) :
    r ((b * c) ⊗ₜ a) =
      ∑ i ∈ (ℛ k a).index, r (b ⊗ₜ (ℛ k a).left i) * r (c ⊗ₜ (ℛ k a).right i) := by
  let εε : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ map counit counit
  let f : H →ₗ[k] k := r ∘ₗ TensorProduct.mk k H H c
  have e₁ : ∀ t : (H ⊗[k] H) ⊗[k] H,
      LinearMap.mul' k k (map counit εε (TensorProduct.assoc k H H H t)) =
      LinearMap.mul' k k (map εε counit t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul w d =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
      | tmul d₁ d₂ => simp [εε, mul_assoc]
  have e₂ : ∀ t : H ⊗[k] H,
      LinearMap.mul' k k (map counit εε ((braidMap r (comul (R := k) (A := H)) comul).lTensor H
        (TensorProduct.assoc k H H H (t ⊗ₜ c)))) = LinearMap.mul' k k (map counit f t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
    | tmul d₁ d₂ =>
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, map_tmul,
        LinearMap.mul'_apply]
      rw [show εε (braidMap r (comul (R := k) (A := H)) comul (d₂ ⊗ₜ c)) = f d₂ by
        simp only [εε, f, LinearMap.comp_apply, functional_braidMap, matCoeff_comul_counit,
          TensorProduct.mk_apply]]
  have h' := congrArg (fun t => LinearMap.mul' k k (map counit εε t)) h
  simp only [e₁, e₂, functional_braidMap, matCoeff_comul_counit] at h'
  rw [matCoeff_tensorCoaction_counit] at h'
  rw [h', matCoeff]
  simp [f, ← (ℛ k a).eq, map_sum, tmul_sum, mul_comm]

/-- A hexagon on the regular comodule makes the form multiplicative in the right argument. -/
theorem mulRight_of_hexagon (r : H ⊗[k] H →ₗ[k] k) (a b c : H)
    (h : (TensorProduct.assoc k H H H).symm (braidMap r (tensorCoaction comul comul)
        (comul (R := k) (A := H)) ((a ⊗ₜ b) ⊗ₜ c)) =
      (braidMap r (comul (R := k) (A := H)) comul).rTensor H
        ((TensorProduct.assoc k H H H).symm
          (a ⊗ₜ braidMap r (comul (R := k) (A := H)) comul (b ⊗ₜ c)))) :
    r (c ⊗ₜ (a * b)) =
      ∑ i ∈ (ℛ k c).index, r ((ℛ k c).left i ⊗ₜ b) * r ((ℛ k c).right i ⊗ₜ a) := by
  let εε : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ map counit counit
  let g : H →ₗ[k] k := r ∘ₗ (TensorProduct.mk k H H).flip a
  have e₁ : ∀ t : H ⊗[k] (H ⊗[k] H),
      LinearMap.mul' k k (map εε counit ((TensorProduct.assoc k H H H).symm t)) =
      LinearMap.mul' k k (map counit εε t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul d w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
      | tmul d₁ d₂ => simp [εε, mul_assoc]
  have e₂ : ∀ t : H ⊗[k] H,
      LinearMap.mul' k k (map εε counit ((braidMap r (comul (R := k) (A := H)) comul).rTensor H
        ((TensorProduct.assoc k H H H).symm (a ⊗ₜ t)))) =
      LinearMap.mul' k k (map g counit t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul d₁ d₂ =>
      simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, map_tmul,
        LinearMap.mul'_apply]
      rw [show εε (braidMap r (comul (R := k) (A := H)) comul (a ⊗ₜ d₁)) = g d₁ by
        simp only [εε, g, LinearMap.comp_apply, functional_braidMap, matCoeff_comul_counit,
          LinearMap.flip_apply, TensorProduct.mk_apply]]
  have h' := congrArg (fun t => LinearMap.mul' k k (map εε counit t)) h
  simp only [e₁, e₂, functional_braidMap, matCoeff_comul_counit] at h'
  rw [matCoeff_tensorCoaction_counit] at h'
  rw [h', matCoeff]
  simp [g, ← (ℛ k c).eq, map_sum, sum_tmul, ← smul_tmul', mul_comm]

end Regular

end ComoduleBraiding
