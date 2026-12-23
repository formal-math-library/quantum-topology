import Canon.Lemmas.StableMappingClass.RationalLoop.RankTheorem

/-!
# Connectivity of tensor products

If `M` has no homology below degree `m` and `N` none in degree zero, then `M ⊗ N` has none in
degrees at most `m`.

## Main results

* `StableMappingClass.RationalLoop.homol_tensor_eq_zero`,
  `StableMappingClass.RationalLoop.homol_tensor_left_eq_zero`: the vanishing.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

/-- A constant object tensored with one without homology in degree zero has none there. -/
theorem homol_const_tensor_zero_eq_zero {N : SMod} (hN : ∀ c : homol N 0, c = 0)
    (W : ModuleCat.{0} ℚ) (x : homol ((SimplicialObject.const _).obj W ⊗ N) 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := zeroClass_surjective x
  let Φ : W ⊗[ℚ] N.obj (op ⦋0⦌) →ₗ[ℚ] homol ((SimplicialObject.const _).obj W ⊗ N) 0 :=
    zeroClass (M := (SimplicialObject.const _).obj W ⊗ N)
  suffices h : Φ = 0 from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun v t => ?_
  obtain ⟨w, hw⟩ := exists_eq_boundary t (hN _)
  rw [d_one_zero] at hw
  let w₁ : N.obj (op ⦋1⦌) := w
  have hw' : (N.δ 0).hom w₁ - (N.δ 1).hom w₁ = t := hw
  rw [← hw', TensorProduct.tmul_sub, map_sub, LinearMap.zero_apply, sub_eq_zero]
  exact zeroClass_boundary (M := (SimplicialObject.const _).obj W ⊗ N)
    (show W ⊗[ℚ] N.obj (op ⦋1⦌) from v ⊗ₜ w₁)

/-- Without homology below degree `m` on the left and in degree zero on the right, a tensor product
has none up to degree `m`. -/
theorem homol_tensor_eq_zero (d : ℕ) : ∀ {M N : SMod}, (∀ i < d, ∀ c : homol M i, c = 0) →
    (∀ c : homol N 0, c = 0) → ∀ x : homol (M ⊗ N) d, x = 0 := by
  induction d with
  | zero =>
    intro M N _ hN x
    have h : homolMap ((zeroSES M).tensor N).proj 0 x = 0 :=
      homol_const_tensor_zero_eq_zero hN _ _
    obtain ⟨a, ha⟩ := ((zeroSES M).tensor N).exists_incl_eq x h
    rw [← ha, show a = 0 from homol_tensor_zero_eq_zero homol_ker_toZero_eq_zero N a, map_zero]
    rfl
  | succ d ih =>
    intro M N hM hN x
    have h0 : ∀ c : homol M 0, c = 0 := hM 0 (Nat.succ_pos d)
    refine loopSES_tensor_δ_injective h0 N d (Eq.trans ?_ (map_zero _).symm)
    refine ih (M := loopObj M) (fun i hi c => ?_) hN _
    obtain ⟨y, rfl⟩ := (loopSES_δ_bijective h0 i).2 c
    rw [hM (i + 1) (by omega) y]
    exact map_zero _

/-- Without homology up to degree `d` on the left, a tensor product has none in degree `d`. -/
theorem homol_tensor_left_eq_zero (d : ℕ) : ∀ {M N : SMod}, (∀ i ≤ d, ∀ c : homol M i, c = 0) →
    ∀ x : homol (M ⊗ N) d, x = 0 := by
  induction d with
  | zero => exact fun h x => homol_tensor_zero_eq_zero (h 0 le_rfl) _ x
  | succ d ih =>
    intro M N h x
    have h0 : ∀ c : homol M 0, c = 0 := h 0 (Nat.zero_le _)
    refine loopSES_tensor_δ_injective h0 N d (Eq.trans ?_ (map_zero _).symm)
    refine ih (M := loopObj M) (fun i hi c => ?_) _
    obtain ⟨y, rfl⟩ := (loopSES_δ_bijective h0 i).2 c
    rw [h (i + 1) (by omega) y]
    exact map_zero _

end StableMappingClass.RationalLoop
