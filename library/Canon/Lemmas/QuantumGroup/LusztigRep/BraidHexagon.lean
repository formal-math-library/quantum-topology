/-
The hexagon identities and the values on extremal vectors of the braiding of `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Canon.Lemmas.QuantumGroup.RepFd.LatticeHexagon

/-!
# The braiding of `Rep_q(G)`: hexagon identities and extremal vectors

Let `k` be a commutative ring with a unit `q`, and `L` a field containing `k` in which `q` is not
a root of unity.  For finitely generated projective objects `V`, `W` of `Rep_q(G)` the braiding
`LusztigRep.braidMap : V ⊗ W → W ⊗ V` is the restriction of the braiding of the generic fibres.
This file proves

* the two hexagon identities `LusztigRep.braidMap_tensorObj_left` and
  `LusztigRep.braidMap_tensorObj_right`, from the hexagon identities over `L`;
* the values of the braiding on `v ⊗ w` when `v` is killed by every `E_i`
  (`LusztigRep.braidMap_tmul_of_forall_E_eq_zero`) or `w` is killed by every `F_i`
  (`LusztigRep.braidMap_tmul_of_forall_F_eq_zero`): for `v` of degree `x` and `w` of degree
  `y` it is `χ (x, y) • w ⊗ v`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} (hqL : (qL : L) = algebraMap k L q)
  (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)
  {χ : Λ → Λ → kˣ} {χL : Λ → Λ → Lˣ}
  (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y))
  [FaithfulSMul k L]

section hexagon

variable (X Y Z : LusztigRep G k q) [Module.Finite k X.V] [Module.Projective k X.V]
  [Module.Finite k Y.V] [Module.Projective k Y.V] [Module.Finite k Z.V] [Module.Projective k Z.V]

set_option maxHeartbeats 1600000 in
-- The identification of the carrier of `tensorObj X Y` with `X.V ⊗[k] Y.V` is costly to unfold.
/-- The braiding of `X ⊗ Y` and `Z` extends to the braiding of the tensor product of the generic
fibres of `X` and `Y` with the generic fibre of `Z`. -/
theorem latticeTensor_braidMap_tensorObj_left [DecidableEq I] [DecidableEq Λ]
    (t : (tensorObj X Y).V ⊗[k] Z.V) :
    latticeTensor L (TensorProduct.mk k L Z.V 1)
        (latticeTensor L (TensorProduct.mk k L X.V 1) (TensorProduct.mk k L Y.V 1))
        (braidMap hqL hq hχ (tensorObj X Y) Z t) =
      Uq.braidOp χL (Uq.tensorRep (X.fractionRep hqL hq) (Y.fractionRep hqL hq))
        (Z.fractionRep hqL hq) (isInternal_tensorGrading_fractionWeight X Y L)
        (Z.isInternal_fractionWeight L)
        (latticeTensor L
          (latticeTensor L (TensorProduct.mk k L X.V 1) (TensorProduct.mk k L Y.V 1))
          (TensorProduct.mk k L Z.V 1) t) :=
  Uq.latticeTensor_braidOp_of_map_left hq ((tensorObj X Y).isInternal_fractionWeight L)
    (Z.isInternal_fractionWeight L) (isInternal_tensorGrading_fractionWeight X Y L)
    (latticeLift L (TensorProduct.mk k L X.V 1) (TensorProduct.mk k L Y.V 1))
    (fun m => latticeLift_one_tmul L _ _ m)
    (fun i => RestrictedUq.latticeLift_comp_fractionRep G.isFiniteType X.ρ Y.ρ hqL
      (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) (Uq.E L qL G.latticeDatum i))
    (fun _ _ hv => latticeLift_mem_tensorGrading X Y L hv)
    (latticeTensor_braidMap hqL hq hχ (tensorObj X Y) Z) t

set_option maxHeartbeats 1600000 in
-- The identification of the carrier of `tensorObj Y Z` with `Y.V ⊗[k] Z.V` is costly to unfold.
/-- The braiding of `X` and `Y ⊗ Z` extends to the braiding of the generic fibre of `X` with the
tensor product of the generic fibres of `Y` and `Z`. -/
theorem latticeTensor_braidMap_tensorObj_right [DecidableEq I] [DecidableEq Λ]
    (t : X.V ⊗[k] (tensorObj Y Z).V) :
    latticeTensor L
        (latticeTensor L (TensorProduct.mk k L Y.V 1) (TensorProduct.mk k L Z.V 1))
        (TensorProduct.mk k L X.V 1)
        (braidMap hqL hq hχ X (tensorObj Y Z) t) =
      Uq.braidOp χL (X.fractionRep hqL hq)
        (Uq.tensorRep (Y.fractionRep hqL hq) (Z.fractionRep hqL hq))
        (X.isInternal_fractionWeight L) (isInternal_tensorGrading_fractionWeight Y Z L)
        (latticeTensor L (TensorProduct.mk k L X.V 1)
          (latticeTensor L (TensorProduct.mk k L Y.V 1) (TensorProduct.mk k L Z.V 1)) t) :=
  Uq.latticeTensor_braidOp_of_map_right hq ((tensorObj Y Z).isInternal_fractionWeight L)
    (X.isInternal_fractionWeight L) (isInternal_tensorGrading_fractionWeight Y Z L)
    (latticeLift L (TensorProduct.mk k L Y.V 1) (TensorProduct.mk k L Z.V 1))
    (fun m => latticeLift_one_tmul L _ _ m)
    (fun i => RestrictedUq.latticeLift_comp_fractionRep G.isFiniteType Y.ρ Z.ρ hqL
      (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) (Uq.F L qL G.latticeDatum i))
    (fun _ _ hv => latticeLift_mem_tensorGrading Y Z L hv)
    (latticeTensor_braidMap hqL hq hχ X (tensorObj Y Z)) t

variable (hχL : Uq.IsBraidingForm G qL χL)

include hχL in
/-- **The hexagon identity for the braiding, tensor product in the first factor**: up to the
associativity isomorphisms, `c_(X ⊗ Y,Z) = (c_(X,Z) ⊗ 1) (1 ⊗ c_(Y,Z))`. -/
theorem braidMap_tensorObj_left (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    (TensorProduct.assoc k Z.V X.V Y.V).symm (braidMap hqL hq hχ (tensorObj X Y) Z t) =
      TensorProduct.map (braidMap hqL hq hχ X Z) LinearMap.id
        ((TensorProduct.assoc k X.V Z.V Y.V).symm
          (TensorProduct.map LinearMap.id (braidMap hqL hq hχ Y Z)
            (TensorProduct.assoc k X.V Y.V Z.V t))) := by
  classical
  exact Uq.lattice_braid_tensor_left hq hχL
    (X.isWeightRep_fractionRep hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)))
    (Y.isWeightRep_fractionRep hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)))
    (Z.isWeightRep_fractionRep hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)))
    (isInternal_tensorGrading_fractionWeight X Y L)
    (fun _ _ _ hx _ hy => Submodule.tmul_mem_tensorGrading hx hy)
    (latticeTensor_braidMap hqL hq hχ X Z) (latticeTensor_braidMap hqL hq hχ Y Z)
    (latticeTensor_braidMap_tensorObj_left hqL hq hχ X Y Z)
    (latticeTensor_latticeTensor_mk_injective (k := k) (L := L) (X := Z.V) (V := X.V)
      (W := Y.V)) t

include hχL in
/-- **The hexagon identity for the braiding, tensor product in the second factor**: up to the
associativity isomorphisms, `c_(X,Y ⊗ Z) = (1 ⊗ c_(X,Z)) (c_(X,Y) ⊗ 1)`. -/
theorem braidMap_tensorObj_right (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    TensorProduct.assoc k Y.V Z.V X.V
        (braidMap hqL hq hχ X (tensorObj Y Z) (TensorProduct.assoc k X.V Y.V Z.V t)) =
      TensorProduct.map LinearMap.id (braidMap hqL hq hχ X Z)
        (TensorProduct.assoc k Y.V X.V Z.V
          (TensorProduct.map (braidMap hqL hq hχ X Y) LinearMap.id t)) := by
  classical
  exact Uq.lattice_braid_tensor_right hq hχL
    (X.isWeightRep_fractionRep hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)))
    (Y.isWeightRep_fractionRep hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)))
    (Z.isWeightRep_fractionRep hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)))
    (isInternal_tensorGrading_fractionWeight Y Z L)
    (fun _ _ _ hy _ hz => Submodule.tmul_mem_tensorGrading hy hz)
    (latticeTensor_braidMap hqL hq hχ X Y) (latticeTensor_braidMap hqL hq hχ X Z)
    (latticeTensor_braidMap_tensorObj_right hqL hq hχ X Y Z)
    (latticeTensor_mk_latticeTensor_injective (k := k) (L := L) (X := Y.V) (V := Z.V)
      (W := X.V)) t

end hexagon

section pins

variable (V W : LusztigRep G k q) [Module.Finite k V.V] [Module.Projective k V.V]
  [Module.Finite k W.V] [Module.Projective k W.V]

/-- **The braiding on a highest weight vector in the first factor**: if the vector `v` of
degree `x` is killed by every `E_i`, and `w` has degree `y`, then the braiding sends `v ⊗ w` to
`χ (x, y) • w ⊗ v`. -/
theorem braidMap_tmul_of_forall_E_eq_zero {x y : Λ} {v : V.V} (hv : v ∈ V.weight x)
    (hE : ∀ i, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) {w : W.V}
    (hw : w ∈ W.weight y) :
    braidMap hqL hq hχ V W (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) := by
  classical
  refine latticeTensor_mk_injective k L W.V V.V ?_
  have hE' : ∀ i, V.fractionRep hqL hq (Uq.E L qL G.latticeDatum i) ((1 : L) ⊗ₜ[k] v) = 0 := by
    intro i
    rw [RestrictedUq.fractionRep_E, LinearMap.baseChange_tmul, hE i, TensorProduct.tmul_zero]
  have h := Uq.braidOp_tmul_of_forall_E_eq_zero (χ := χL) (σ := W.fractionRep hqL hq) hq
    (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
    (Submodule.tmul_mem_baseChange_of_mem (1 : L) hv) hE'
    (Submodule.tmul_mem_baseChange_of_mem (1 : L) hw)
  rw [latticeTensor_braidMap, latticeTensor_tmul, map_smul, latticeTensor_tmul]
  simp only [TensorProduct.mk_apply]
  rw [h, hχ, algebraMap_smul]

/-- **The braiding on a lowest weight vector in the second factor**: if the vector `w` of
degree `y` is killed by every `F_i`, and `v` has degree `x`, then the braiding sends `v ⊗ w` to
`χ (x, y) • w ⊗ v`. -/
theorem braidMap_tmul_of_forall_F_eq_zero {x y : Λ} {v : V.V} (hv : v ∈ V.weight x) {w : W.V}
    (hw : w ∈ W.weight y) (hF : ∀ i, W.ρ (RestrictedUq.F G.latticeDatum k q i 1) w = 0) :
    braidMap hqL hq hχ V W (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) := by
  classical
  refine latticeTensor_mk_injective k L W.V V.V ?_
  have hF' : ∀ i, W.fractionRep hqL hq (Uq.F L qL G.latticeDatum i) ((1 : L) ⊗ₜ[k] w) = 0 := by
    intro i
    rw [RestrictedUq.fractionRep_F, LinearMap.baseChange_tmul, hF i, TensorProduct.tmul_zero]
  have h := Uq.braidOp_tmul_of_forall_F_eq_zero (χ := χL) (ρ := V.fractionRep hqL hq) hq
    (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
    (Submodule.tmul_mem_baseChange_of_mem (1 : L) hv)
    (Submodule.tmul_mem_baseChange_of_mem (1 : L) hw) hF'
  rw [latticeTensor_braidMap, latticeTensor_tmul, map_smul, latticeTensor_tmul]
  simp only [TensorProduct.mk_apply]
  rw [h, hχ, algebraMap_smul]

end pins

end LusztigRep

end QuantumGroup
