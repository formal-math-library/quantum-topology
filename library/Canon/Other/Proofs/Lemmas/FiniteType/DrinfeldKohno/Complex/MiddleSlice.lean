import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexPlaces
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Contracting a tensor power outside a middle block

Of `p + n + b` factors the first `p` and the last `b` are contracted with functionals and the `n`
in the middle are mapped to another module. This carries operators at middle places to operators at
places of the smaller power, and so the braid operators whose block starts in the middle to the
braid operators of the smaller power.

## Main definitions

* `Canon.FiniteType.KZ.midPlace`: the places of the middle block.
* `Canon.FiniteType.KZ.middleSlice`: the contraction.
* `Canon.FiniteType.KZ.middleInsert`: a middle tensor between a first and a last one.

## Main results

* `Canon.FiniteType.KZ.middleSlice_comp_assocBraidFrom`
* `Canon.FiniteType.KZ.middleInsert_placeEnd_mid`, with its companions for the outer blocks.
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

variable {Y V : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V] {p n b : ℕ}

/-- A pure tensor splits into its first and last factors. -/
theorem mulEquiv_symm_tprod {k l : ℕ} (v : Fin (k + l) → Y) :
    (TensorPower.mulEquiv (R := ℂ) (M := Y) (n := k) (m := l)).symm (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (v ∘ Fin.castAdd l) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (v ∘ Fin.natAdd k) := by
  rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  exact congrArg _ (Fin.append_castAdd_natAdd (f := v)).symm

/-- An operator at a place of the first factor, on the joined tensor. -/
theorem mulEquiv_rTensor_placeEnd {k l : ℕ} (a : Fin k) (A : Module.End ℂ Y) :
    TensorPower.mulEquiv.toLinearMap ∘ₗ (placeEnd Y a A).rTensor (⨂[ℂ] _ : Fin l, Y) =
      placeEnd Y (Fin.castAdd l a) A ∘ₗ TensorPower.mulEquiv.toLinearMap :=
  TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun v =>
    PiTensorProduct.ext (MultilinearMap.ext fun w => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, placeEnd_tprod,
        ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, Fin.append_left]
      congr 1
      funext c
      induction c using Fin.addCases with
      | left c => simp [update_apply]
      | right c =>
        rw [Fin.append_right, update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Fin.append_right])))

/-- An operator at a place of the second factor, on the joined tensor. -/
theorem mulEquiv_lTensor_placeEnd {k l : ℕ} (a : Fin l) (A : Module.End ℂ Y) :
    TensorPower.mulEquiv.toLinearMap ∘ₗ (placeEnd Y a A).lTensor (⨂[ℂ] _ : Fin k, Y) =
      placeEnd Y (Fin.natAdd k a) A ∘ₗ TensorPower.mulEquiv.toLinearMap :=
  TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun v =>
    PiTensorProduct.ext (MultilinearMap.ext fun w => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul, placeEnd_tprod,
        ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, Fin.append_right]
      congr 1
      funext c
      induction c using Fin.addCases with
      | left c =>
        rw [Fin.append_left, update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left]
      | right c => simp [update_apply])))

variable (p b) in
/-- The `j`-th place of the middle block. -/
def midPlace (j : Fin n) : Fin (p + n + b) := Fin.castAdd b (Fin.natAdd p j)

/-- The middle places are distinct. -/
theorem midPlace_injective : Injective (midPlace p b (n := n)) :=
  (Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)

/-- The middle places lie outside the last block. -/
theorem natAdd_ne_midPlace (a : Fin b) (j : Fin n) : Fin.natAdd (p + n) a ≠ midPlace p b j :=
  Fin.ne_of_val_ne (by simp [midPlace]; omega)

/-- The middle places lie outside the first block. -/
theorem castAdd_ne_midPlace (a : Fin p) (j : Fin n) :
    Fin.castAdd b (Fin.castAdd n a) ≠ midPlace p b j :=
  Fin.ne_of_val_ne (by simp [midPlace]; omega)

/-- The contraction of the first `p` and the last `b` factors, the middle ones mapped by `f`. -/
def middleSlice (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin p, Y)) (f : Y →ₗ[ℂ] V)
    (ψ : Module.Dual ℂ (⨂[ℂ] _ : Fin b, Y)) :
    (⨂[ℂ] _ : Fin (p + n + b), Y) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, V :=
  (TensorProduct.rid ℂ _).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.lid ℂ _).toLinearMap ∘ₗ
      TensorProduct.map φ (PiTensorProduct.map fun _ => f) ∘ₗ TensorPower.mulEquiv.symm.toLinearMap)
      ψ ∘ₗ TensorPower.mulEquiv.symm.toLinearMap

variable {φ : Module.Dual ℂ (⨂[ℂ] _ : Fin p, Y)} {f : Y →ₗ[ℂ] V}
  {ψ : Module.Dual ℂ (⨂[ℂ] _ : Fin b, Y)}

/-- The contraction of a pure tensor. -/
theorem middleSlice_tprod (v : Fin (p + n + b) → Y) :
    middleSlice φ f ψ (PiTensorProduct.tprod ℂ v) =
      (φ (PiTensorProduct.tprod ℂ (v ∘ Fin.castAdd b ∘ Fin.castAdd n)) *
        ψ (PiTensorProduct.tprod ℂ (v ∘ Fin.natAdd (p + n)))) •
        PiTensorProduct.tprod ℂ fun j => f (v (midPlace p b j)) := by
  simp only [middleSlice, LinearMap.comp_apply, LinearEquiv.coe_coe, mulEquiv_symm_tprod,
    TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul,
    PiTensorProduct.map_tprod, smul_smul]
  rw [mul_comm]
  rfl

/-- A middle tensor between a first one and a fixed last one. -/
def middleInsert (ι : V →ₗ[ℂ] Y) (c : ⨂[ℂ] _ : Fin b, Y) :
    (⨂[ℂ] _ : Fin p, Y) ⊗[ℂ] (⨂[ℂ] _ : Fin n, V) →ₗ[ℂ] ⨂[ℂ] _ : Fin (p + n + b), Y :=
  TensorPower.mulEquiv.toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _).flip c ∘ₗ
    TensorPower.mulEquiv.toLinearMap ∘ₗ (PiTensorProduct.map fun _ => ι).lTensor _

/-- An inserted tensor is linear in the last one. -/
theorem middleInsert_apply (ι : V →ₗ[ℂ] Y) (c : ⨂[ℂ] _ : Fin b, Y)
    (z : (⨂[ℂ] _ : Fin p, Y) ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    middleInsert ι c z = TensorPower.mulEquiv
      (TensorPower.mulEquiv ((PiTensorProduct.map fun _ => ι).lTensor _ z) ⊗ₜ c) := rfl

/-- Contracting an inserted tensor returns the middle one. -/
theorem middleSlice_middleInsert {ι : V →ₗ[ℂ] Y} (h : ∀ x, f (ι x) = x) (c : ⨂[ℂ] _ : Fin b, Y)
    (x : ⨂[ℂ] _ : Fin p, Y) (u : ⨂[ℂ] _ : Fin n, V) :
    middleSlice φ f ψ (middleInsert ι c (x ⊗ₜ u)) = (φ x * ψ c) • u := by
  have e : PiTensorProduct.map (fun _ : Fin n => f) (PiTensorProduct.map (fun _ => ι) u) = u := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      show (fun _ : Fin n => f ∘ₗ ι) = fun _ => LinearMap.id from funext fun _ => LinearMap.ext h,
      PiTensorProduct.map_id, LinearMap.id_apply]
  simp only [middleSlice, middleInsert, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, TensorProduct.rid_tmul,
    TensorProduct.lid_tmul, e, smul_smul, mul_comm]

/-- An operator at a first place, on an inserted tensor. -/
theorem middleInsert_placeEnd_left (ι : V →ₗ[ℂ] Y) (c : ⨂[ℂ] _ : Fin b, Y) (a : Fin p)
    (A : Module.End ℂ Y) (x : ⨂[ℂ] _ : Fin p, Y) (u : ⨂[ℂ] _ : Fin n, V) :
    middleInsert ι c (placeEnd Y a A x ⊗ₜ u) =
      placeEnd Y (Fin.castAdd b (Fin.castAdd n a)) A (middleInsert ι c (x ⊗ₜ u)) := by
  have h₁ := LinearMap.congr_fun (mulEquiv_rTensor_placeEnd (l := n) a A)
    (x ⊗ₜ PiTensorProduct.map (fun _ => ι) u)
  have h₂ := LinearMap.congr_fun (mulEquiv_rTensor_placeEnd (l := b) (Fin.castAdd n a) A)
    (TensorPower.mulEquiv (x ⊗ₜ PiTensorProduct.map (fun _ => ι) u) ⊗ₜ c)
  simp only [middleInsert, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- An operator at a middle place, on an inserted tensor. -/
theorem middleInsert_placeEnd_mid {ι : V →ₗ[ℂ] Y} {A : Module.End ℂ Y} {A' : Module.End ℂ V}
    (h : ι ∘ₗ A' = A ∘ₗ ι) (c : ⨂[ℂ] _ : Fin b, Y) (j : Fin n) (x : ⨂[ℂ] _ : Fin p, Y)
    (u : ⨂[ℂ] _ : Fin n, V) :
    middleInsert ι c (x ⊗ₜ placeEnd V j A' u) =
      placeEnd Y (midPlace p b j) A (middleInsert ι c (x ⊗ₜ u)) := by
  have h₀ : PiTensorProduct.map (fun _ => ι) (placeEnd V j A' u) =
      placeEnd Y j A (PiTensorProduct.map (fun _ => ι) u) := by
    refine LinearMap.congr_fun (f := PiTensorProduct.map (fun _ => ι) ∘ₗ placeEnd V j A')
      (g := placeEnd Y j A ∘ₗ PiTensorProduct.map (fun _ => ι))
      (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)) u
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, placeEnd_tprod,
      PiTensorProduct.map_tprod]
    congr 1
    funext a
    rcases eq_or_ne a j with rfl | ha
    · simpa using LinearMap.congr_fun h (v a)
    · rw [update_of_ne ha, update_of_ne ha]
  have h₁ := LinearMap.congr_fun (mulEquiv_lTensor_placeEnd (k := p) j A)
    (x ⊗ₜ PiTensorProduct.map (fun _ => ι) u)
  have h₂ := LinearMap.congr_fun (mulEquiv_rTensor_placeEnd (l := b) (Fin.natAdd p j) A)
    (TensorPower.mulEquiv (x ⊗ₜ PiTensorProduct.map (fun _ => ι) u) ⊗ₜ c)
  simp only [middleInsert, midPlace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply] at h₁ h₂ ⊢
  rw [h₀, h₁, h₂]

/-- An operator at a last place, on an inserted tensor. -/
theorem middleInsert_placeEnd_right (ι : V →ₗ[ℂ] Y) (c : ⨂[ℂ] _ : Fin b, Y) (a : Fin b)
    (A : Module.End ℂ Y) (z : (⨂[ℂ] _ : Fin p, Y) ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    middleInsert ι (placeEnd Y a A c) z =
      placeEnd Y (Fin.natAdd (p + n) a) A (middleInsert ι c z) := by
  have h := LinearMap.congr_fun (mulEquiv_lTensor_placeEnd (k := p + n) a A)
    (TensorPower.mulEquiv ((PiTensorProduct.map fun _ => ι).lTensor _ z) ⊗ₜ c)
  simp only [middleInsert, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply] at h ⊢
  exact h

/-- The contraction carries an operator at a middle place to one at a place. -/
theorem middleSlice_comp_placeEnd {A : Module.End ℂ Y} {A' : Module.End ℂ V}
    (h : f ∘ₗ A = A' ∘ₗ f) (j : Fin n) :
    middleSlice φ f ψ ∘ₗ placeEnd Y (midPlace p b j) A =
      placeEnd V j A' ∘ₗ middleSlice φ f ψ :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, placeEnd_tprod,
      middleSlice_tprod, map_smul]
    congr 2
    · congr 2
      exact update_comp_eq_of_forall_ne _ _ fun a => castAdd_ne_midPlace a j
    · exact congrArg _ (congrArg _
        (update_comp_eq_of_forall_ne _ _ fun a => natAdd_ne_midPlace a j))
    · funext a
      rcases eq_or_ne a j with rfl | ha
      · simpa using LinearMap.congr_fun h (v (midPlace p b a))
      · rw [update_of_ne (midPlace_injective.ne ha), update_of_ne ha])

/-- The contraction carries an exchange in the middle to the exchange. -/
theorem middleSlice_comp_exchange (i : Fin (n - 1)) {i' : Fin (p + n + b - 1)}
    (h : (i' : ℕ) = p + i) :
    middleSlice φ f ψ ∘ₗ exchange Y i' = exchange V i ∘ₗ middleSlice φ f ψ := by
  have hl : BraidGroup.left i' = midPlace p b (BraidGroup.left i) :=
    Fin.ext (by simp [BraidGroup.left, midPlace, h])
  have hr : BraidGroup.right i' = midPlace p b (BraidGroup.right i) :=
    Fin.ext (by simp [BraidGroup.right, midPlace, h]; omega)
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, exchange_tprod,
    middleSlice_tprod, map_smul, placeSwap, hl, hr]
  congr 2
  · congr 2
    funext a
    simp [Equiv.swap_apply_of_ne_of_ne (castAdd_ne_midPlace a _) (castAdd_ne_midPlace a _)]
  · congr 2
    funext a
    simp [Equiv.swap_apply_of_ne_of_ne (natAdd_ne_midPlace a _) (natAdd_ne_midPlace a _)]
  · funext a
    simp [midPlace_injective.swap_apply]

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [LieRingModule g Y] [LieModule ℂ g Y]
  [LieRingModule g V] [LieModule ℂ g V]

/-- The contraction carries the action at a middle place to that at a place. -/
theorem middleSlice_comp_placeLie (hf : ∀ (x : g) y, f ⁅x, y⁆ = ⁅x, f y⁆) (j : Fin n) (x : g) :
    middleSlice φ f ψ ∘ₗ placeLie g Y (midPlace p b j) x =
      placeLie g V j x ∘ₗ middleSlice φ f ψ :=
  middleSlice_comp_placeEnd (LinearMap.ext fun y => by simp [hf]) j

variable [FiniteDimensional ℂ Y] [FiniteDimensional ℂ V] {t : g ⊗[ℂ] g} {ℏ : ℂ}

/-- The contraction carries the braid operator whose block starts with the middle places to the
braid operator of the middle places. -/
theorem middleSlice_comp_assocBraidFrom (hf : ∀ (x : g) y, f ⁅x, y⁆ = ⁅x, f y⁆)
    (hℏ : ℏ ∈ braidDomain Y (p + n + b) t) (hℏ' : ℏ ∈ braidDomain V n t) (i : Fin (n - 1))
    {i' : Fin (p + n + b - 1)} (h : (i' : ℕ) = p + i) :
    middleSlice φ f ψ ∘ₗ assocBraidFrom Y t (middlePlaces (p + n + b) p i') i' ℏ =
      assocBraid V t i ℏ ∘ₗ middleSlice φ f ψ := by
  have hl : BraidGroup.left i' = midPlace p b (BraidGroup.left i) :=
    Fin.ext (by simp [BraidGroup.left, midPlace, h])
  have hr : BraidGroup.right i' = midPlace p b (BraidGroup.right i) :=
    Fin.ext (by simp [BraidGroup.right, midPlace, h]; omega)
  have hS : middlePlaces (p + n + b) p i' =
      (Finset.Iio (BraidGroup.left i)).map ⟨midPlace p b, midPlace_injective⟩ := by
    ext a
    simp only [middlePlaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_Iio, Embedding.coeFn_mk, h]
    refine ⟨fun ha => ⟨⟨a - p, by omega⟩, ?_, Fin.ext ?_⟩, ?_⟩
    · simp [Fin.lt_def, BraidGroup.left]; omega
    · simp [midPlace]; omega
    · rintro ⟨c, hc, rfl⟩
      simp [Fin.lt_def, BraidGroup.left, midPlace] at hc ⊢
      omega
  refine comp_assocBraidFrom hℏ hℏ' ?_ (by simp) (middleSlice_comp_exchange i h) ?_ ?_
  · simp [middlePlaces, BraidGroup.left]
  · rw [hl, hr]
    exact comp_chord t (middleSlice_comp_placeLie hf _) (middleSlice_comp_placeLie hf _)
      (midPlace_injective.ne (left_ne_right i)) (left_ne_right i)
  · refine LinearMap.ext fun w => ?_
    simp only [hS, hl, blockSum, Finset.sum_singleton, Finset.sum_map, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sum, Embedding.coeFn_mk]
    exact Finset.sum_congr rfl fun a ha => LinearMap.congr_fun
      (comp_chord t (middleSlice_comp_placeLie hf _) (middleSlice_comp_placeLie hf _)
        (midPlace_injective.ne (Finset.mem_Iio.1 ha).ne) (Finset.mem_Iio.1 ha).ne) w

end Canon.FiniteType.KZ

end
