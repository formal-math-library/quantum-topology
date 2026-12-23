import Canon.Lemmas.RootSystem.Walls.Maps

/-!
# The maps of the linkage relation and the affine Weyl group

The linkage relation at `ℓ` of a Cartan datum uses the maps `v ↦ w v + ∑ c_i α_i` of the weight
lattice with `w` in the Weyl group and `ℓ ∣ c_i d_i` for all `i`
(`QuantumGroup.CartanDatum.linkageMaps`). The affine Weyl group at `ℓ` consists of the maps
`v ↦ w v + ℓ γ` with `γ` in the root lattice (`QuantumGroup.CartanDatum.affineWeylGroup`). Its
elements are maps of the linkage relation. For a datum of finite type the converse holds exactly
when `ℓ ∣ c d_i` implies `ℓ ∣ c`, for all integers `c` and all `i`; so it holds when `ℓ` is prime
to all `d_i`, in particular in the simply laced types.

## Main results

* `SharedLemmasB.coe_mem_linkageMaps`: an element of the affine Weyl group is a linkage map.
* `SharedLemmasB.image_affineWeylGroup_eq_linkageMaps_iff`: when there are no other linkage maps.
-/

namespace SharedLemmasB

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I) {ℓ : ℕ}

/-- The elements of the affine Weyl group at `ℓ` are maps of the linkage relation at `ℓ`. -/
theorem coe_mem_linkageMaps {w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hw : w ∈ C.affineWeylGroup ℓ) :
    ⇑w ∈ C.linkageMaps ℓ := by
  classical
  obtain ⟨v, hv, c, h⟩ := C.exists_forall_apply_eq_of_mem_affineWeylGroup ℓ hw
  refine ⟨v, hv, (ℓ : ℤ) • c, fun i => ?_, fun x => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact dvd_mul_right _ _
  · rw [h, toWeight_smul]

/-- The elements of the Weyl group are elements of the affine Weyl group. -/
theorem toAffineEquiv_mem_affineWeylGroup {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) :
    w.toAffineEquiv ∈ C.affineWeylGroup ℓ := by
  classical
  refine C.weylGroup_induction (p := fun w => w.toAffineEquiv ∈ C.affineWeylGroup ℓ)
    (one_mem _) (fun i w _ h => ?_) hw
  have hi : (C.simpleReflectionEquiv i).toAffineEquiv ∈ C.affineWeylGroup ℓ := by
    refine Subgroup.subset_closure ⟨Pi.single i 1, C.single_mem_roots i, 0, fun x => ?_⟩
    rw [zero_mul, sub_zero, corootPairing_single_left, toWeight_single]
    rfl
  exact mul_mem hi h

/-- The translation by `ℓ` times an element of the root lattice is in the affine Weyl group. -/
theorem constVAdd_mem_affineWeylGroup (c : I → ℤ) :
    AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.toWeight c) ∈ C.affineWeylGroup ℓ := by
  classical
  have hroot (i : I) (n : ℤ) :
      AffineEquiv.constVAdd ℤ (I → ℤ) ((n * ℓ) • C.simpleRoot i) ∈ C.affineWeylGroup ℓ := by
    have hi : (C.simpleReflectionEquiv i).toAffineEquiv ∈ C.affineWeylGroup ℓ :=
      toAffineEquiv_mem_affineWeylGroup C (C.simpleReflectionEquiv_mem i)
    refine (Subgroup.mul_mem_cancel_right _ hi).1 (Subgroup.subset_closure
      ⟨Pi.single i 1, C.single_mem_roots i, n, fun x => ?_⟩)
    rw [corootPairing_single_left, toWeight_single]
    change (n * ℓ) • C.simpleRoot i + C.simpleReflection i x = _
    rw [simpleReflection]
    module
  suffices h : ∀ s : Finset I, AffineEquiv.constVAdd ℤ (I → ℤ)
      ((ℓ : ℤ) • ∑ i ∈ s, c i • C.simpleRoot i) ∈ C.affineWeylGroup ℓ from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, smul_zero, AffineEquiv.constVAdd_zero]
    exact one_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, smul_add, AffineEquiv.constVAdd_add, smul_smul, mul_comm]
    exact mul_mem (hroot i _) ih

/-- For a datum of finite type the affine Weyl group at `ℓ` contains all maps of the linkage
relation at `ℓ` exactly when, for every `i`, the multiples of `d_i` that `ℓ` divides are multiples
of `ℓ d_i`. -/
theorem image_affineWeylGroup_eq_linkageMaps_iff (hC : C.IsFiniteType) :
    (fun w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ) => ⇑w) '' C.affineWeylGroup ℓ = C.linkageMaps ℓ ↔
      ∀ i, ∀ c : ℤ, (ℓ : ℤ) ∣ c * C.d i → (ℓ : ℤ) ∣ c := by
  classical
  constructor
  · intro h i c hc
    have hmem : (fun v : I → ℤ => v + C.toWeight (Pi.single i c)) ∈ C.linkageMaps ℓ := by
      refine ⟨1, one_mem _, Pi.single i c, fun j => ?_, fun v => rfl⟩
      rcases eq_or_ne j i with rfl | hj
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, zero_mul]
        exact dvd_zero _
    rw [← h] at hmem
    obtain ⟨w, hw, hwv⟩ := hmem
    obtain ⟨v, -, b, hb⟩ := C.exists_forall_apply_eq_of_mem_affineWeylGroup ℓ hw
    have h0 := (congrFun hwv 0).symm.trans (hb 0)
    rw [map_zero, zero_add, zero_add, ← toWeight_smul] at h0
    have h1 := congrFun (hC.toWeight_injective h0) i
    rw [Pi.single_eq_same] at h1
    exact ⟨b i, h1⟩
  · intro h
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun w hw => coe_mem_linkageMaps C hw) ?_
    rintro g ⟨w, hw, c, hc, hg⟩
    choose b hb using fun i => h i (c i) (hc i)
    have hcb : c = (ℓ : ℤ) • b := funext hb
    refine ⟨AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.toWeight b) * w.toAffineEquiv,
      mul_mem (constVAdd_mem_affineWeylGroup C b) (toAffineEquiv_mem_affineWeylGroup C hw),
      funext fun v => ?_⟩
    rw [hg, hcb, toWeight_smul, add_comm]
    rfl

/-- For a datum of finite type and `ℓ` prime to all `d_i` the maps of the linkage relation at `ℓ`
are the elements of the affine Weyl group at `ℓ`. -/
theorem image_affineWeylGroup_eq_linkageMaps (hC : C.IsFiniteType)
    (h : ∀ i, IsCoprime (ℓ : ℤ) (C.d i)) :
    (fun w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ) => ⇑w) '' C.affineWeylGroup ℓ = C.linkageMaps ℓ :=
  (image_affineWeylGroup_eq_linkageMaps_iff C hC).2 fun i _ hc => (h i).dvd_of_dvd_mul_right hc

end SharedLemmasB
