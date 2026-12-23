import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Representations over a point of a central Hopf subalgebra

Let `Z` be a Hopf subalgebra of a Hopf algebra `U` that acts by a character `x` in an algebra `B`
over `U`.  If the product of `B` with a faithful representation of the fibre of `U` at the unit is a
multiple of `B`, then the fibre of `U` at `x` is embedded in `B`.

## Main results

* `StatementNotions.GenusOne.mem_span_of_apply_eq_zero`: this statement.
-/

open Coalgebra HopfAlgebra TensorProduct

namespace StatementNotions.GenusOne

variable {k U B : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring B] [Algebra k B]

/-- The linear map `p ⊗ q ↦ φ q • r (S p)`, where `S` is the antipode. -/
private def antipodePairing (r : U →ₐ[k] B) (φ : U →ₗ[k] k) : U ⊗[k] U →ₗ[k] B :=
  lift (LinearMap.mk₂ k (fun p q => φ q • r (antipode k p))
    (fun p p' q => by simp) (fun c p q => by simp [smul_comm (φ q) c])
    (fun p q q' => by simp [add_smul]) fun c p q => by simp [mul_smul])

private theorem antipodePairing_tmul (r : U →ₐ[k] B) (φ : U →ₗ[k] k) (p q : U) :
    antipodePairing r φ (p ⊗ₜ q) = φ q • r (antipode k p) :=
  rfl

/-- The pairing with the comultiplication vanishes on the ideal of the fibre at the unit. -/
private theorem antipodePairing_comul {Z : Subalgebra k U}
    (hΔ : ∀ z ∈ Z, comul (R := k) z ∈
      LinearMap.range (TensorProduct.map Z.val.toLinearMap Z.val.toLinearMap))
    (hSZ : ∀ z ∈ Z, antipode k z ∈ Z) {r : U →ₐ[k] B} {x : Z →ₐ[k] k}
    (hr : ∀ z : Z, r z = algebraMap k B (x z)) {c : U}
    (hc : c ∈ Ideal.span {z | z ∈ Z ∧ counit (R := k) z = 0}) :
    ∀ φ : U →ₗ[k] k, (∀ (a : U) (w : Z), x w = 0 → φ (a * w) = 0) →
      antipodePairing r φ (comul c) = 0 := by
  induction hc using Submodule.span_induction with
  | mem z hz =>
    intro φ hφ
    obtain ⟨t, ht⟩ := hΔ z hz.1
    let S : Z →ₗ[k] Z :=
      { toFun := fun z => ⟨antipode k (z : U), hSZ z z.2⟩
        map_add' := fun p q => Subtype.ext (by simp)
        map_smul' := fun c p => Subtype.ext (by simp) }
    let m : Z ⊗[k] Z →ₗ[k] Z := LinearMap.mul' k Z ∘ₗ TensorProduct.map S .id
    have h1 : antipodePairing r φ ∘ₗ TensorProduct.map Z.val.toLinearMap Z.val.toLinearMap =
        (LinearMap.toSpanSingleton k B (φ 1 • 1)) ∘ₗ x.toLinearMap ∘ₗ m := by
      refine TensorProduct.ext' fun p q => ?_
      have h2 : φ q = x q * φ 1 := by
        have h3 := hφ 1 (q - algebraMap k Z (x q)) (by simp)
        simp only [one_mul, AddSubgroupClass.coe_sub, map_sub, sub_eq_zero] at h3
        rw [h3, show ((algebraMap k Z (x q) : Z) : U) = x q • (1 : U) from
          Algebra.algebraMap_eq_smul_one _, map_smul, smul_eq_mul]
      have h4 : r (antipode k (p : U)) = algebraMap k B (x (S p)) := hr (S p)
      simp only [m, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Subalgebra.val_apply, antipodePairing_tmul, LinearMap.mul'_apply, map_mul, LinearMap.id_coe,
        id_eq, LinearMap.toSpanSingleton_apply]
      rw [h4, h2, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
      congr 1
      ring
    have h5 : m t = 0 := by
      refine Subtype.ext ?_
      have h6 : Z.val.toLinearMap ∘ₗ m = LinearMap.mul' k U ∘ₗ (antipode k).rTensor U ∘ₗ
          TensorProduct.map Z.val.toLinearMap Z.val.toLinearMap := TensorProduct.ext' fun p q => rfl
      have h7 := LinearMap.congr_fun h6 t
      simp only [LinearMap.comp_apply] at h7
      rwa [ht, mul_antipode_rTensor_comul_apply, hz.2, map_zero] at h7
    rw [← ht]
    exact (LinearMap.congr_fun h1 t).trans (by simp [h5])
  | zero => simp
  | add a b _ _ ha hb => intro φ hφ; simp [ha φ hφ, hb φ hφ]
  | smul a c _ hc =>
    intro φ hφ
    rw [smul_eq_mul, Bialgebra.comul_mul]
    induction comul (R := k) a with
    | zero => simp
    | add y y' hy hy' => rw [add_mul, map_add, hy, hy', add_zero]
    | tmul p q =>
      have h1 : antipodePairing r φ ∘ₗ LinearMap.mulLeft k (p ⊗ₜ[k] q) =
          LinearMap.mulRight k (r (antipode k p)) ∘ₗ
            antipodePairing r (φ ∘ₗ LinearMap.mulLeft k q) := by
        refine TensorProduct.ext' fun p' q' => ?_
        simp [antipodePairing_tmul, antipode_mul_antidistrib]
      refine (LinearMap.congr_fun h1 (comul c)).trans ?_
      rw [LinearMap.comp_apply, hc _ (fun a w hw => by simpa [mul_assoc] using hφ (q * a) w hw),
        map_zero]

/-- The pairing with the comultiplication inverts the comultiplication. -/
private theorem mul_antipodePairing_comul (r : U →ₐ[k] B) (φ : U →ₗ[k] k) (u : U) :
    LinearMap.mul' k B (TensorProduct.map r.toLinearMap (antipodePairing r φ ∘ₗ comul) (comul u)) =
      φ u • 1 := by
  let K : U ⊗[k] U →ₗ[k] B := lift (LinearMap.mk₂ k (fun p q => φ q • r p)
    (fun p p' q => by simp) (fun c p q => by simp [smul_comm (φ q) c])
    (fun p q q' => by simp [add_smul]) fun c p q => by simp [mul_smul])
  have h1 : LinearMap.mul' k B ∘ₗ TensorProduct.map r.toLinearMap (antipodePairing r φ) ∘ₗ
      (TensorProduct.assoc k U U U).toLinearMap =
        K ∘ₗ (LinearMap.mul' k U ∘ₗ (antipode k).lTensor U).rTensor U := by
    refine TensorProduct.ext_threefold fun p q s => ?_
    simp [K, antipodePairing_tmul]
  have h2 : TensorProduct.map r.toLinearMap (antipodePairing r φ ∘ₗ comul) =
      TensorProduct.map r.toLinearMap (antipodePairing r φ) ∘ₗ (comul (R := k)).lTensor U := by
    rw [LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.comp_id]
  have h3 := LinearMap.congr_fun h1 ((comul (R := k)).rTensor U (comul u))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coassoc_apply] at h3
  rw [h2, LinearMap.comp_apply, h3, ← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc,
    mul_antipode_lTensor_comul, LinearMap.rTensor_comp_apply, rTensor_counit_comul]
  simp [K]

/-- **A representation over a point of the centre is faithful on the fibre** if its product with a
faithful representation of the fibre at the unit is a multiple of it. -/
theorem mem_span_of_apply_eq_zero {V : Type*} {Z : Subalgebra k U}
    (hΔ : ∀ z ∈ Z, comul (R := k) z ∈
      LinearMap.range (TensorProduct.map Z.val.toLinearMap Z.val.toLinearMap))
    (hSZ : ∀ z ∈ Z, antipode k z ∈ Z) [AddCommGroup V] [Module k V] {ρ : U →ₐ[k] Module.End k V}
    (hρ : ∀ u, ρ u = 0 → u ∈ Ideal.span {z | z ∈ Z ∧ counit (R := k) z = 0}) [Nontrivial B]
    {r : U →ₐ[k] B} {x : Z →ₐ[k] k} (hr : ∀ z : Z, r z = algebraMap k B (x z))
    {T : Module.End k V ⊗[k] B} (hT : IsUnit T)
    (h : ∀ u, 1 ⊗ₜ r u * T =
      T * Algebra.TensorProduct.map ρ r (TensorProduct.comm k U U (comul u)))
    {u : U} (hu : r u = 0) : u ∈ Ideal.span {z | ∃ w : Z, x w = 0 ∧ (w : U) = z} := by
  by_contra hu'
  obtain ⟨φ, hφu, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (Ideal.span {z | ∃ w : Z, x w = 0 ∧ (w : U) = z}).restrictScalars k) hu' inferInstance
  have hφ' (a : U) (w : Z) (hw : x w = 0) : φ (a * w) = 0 :=
    (Submodule.eq_bot_iff _).1 hφ _ (Submodule.mem_map_of_mem
      (Ideal.mul_mem_left _ a (Ideal.subset_span ⟨w, hw, rfl⟩)))
  have ht : Algebra.TensorProduct.map ρ r (TensorProduct.comm k U U (comul u)) = 0 := by
    rw [← hT.mul_right_eq_zero, ← h, hu, tmul_zero, zero_mul]
  obtain ⟨s, hs⟩ := ρ.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨s', hs'⟩ := LinearMap.exists_extend s
  have hs'' (a : U) : ρ (s' (ρ a)) = ρ a := by
    have h1 := LinearMap.congr_fun hs' ⟨ρ a, a, rfl⟩
    have h2 := LinearMap.congr_fun hs ⟨ρ a, a, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    exact congrArg Subtype.val h2
  have h1 : LinearMap.mul' k B ∘ₗ TensorProduct.map r.toLinearMap (antipodePairing r φ ∘ₗ comul) =
      LinearMap.mul' k B ∘ₗ TensorProduct.map .id (antipodePairing r φ ∘ₗ comul ∘ₗ s') ∘ₗ
        (TensorProduct.comm k _ _).toLinearMap ∘ₗ
          TensorProduct.map ρ.toLinearMap r.toLinearMap ∘ₗ
            (TensorProduct.comm k U U).toLinearMap := by
    refine TensorProduct.ext' fun p q => ?_
    have h2 := antipodePairing_comul hΔ hSZ hr (hρ (s' (ρ q) - q) (by rw [map_sub, hs'', sub_self]))
      φ hφ'
    rw [map_sub, map_sub, sub_eq_zero] at h2
    simp [h2]
  have h2 := LinearMap.congr_fun h1 (comul u)
  have h3 : TensorProduct.map ρ.toLinearMap r.toLinearMap
      (TensorProduct.comm k U U (comul u)) = 0 := ht
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mul_antipodePairing_comul, h3,
    map_zero] at h2
  exact hφu ((smul_eq_zero.1 h2).resolve_right one_ne_zero)

end StatementNotions.GenusOne
