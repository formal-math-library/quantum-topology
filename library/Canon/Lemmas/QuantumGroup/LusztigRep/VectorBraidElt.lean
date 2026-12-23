/-
Lusztig's braid element on the vector representation of `SL₂` in `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumGroup.LusztigRep.WeylBasis
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.QuantumGroup.WeightBraiding

/-!
# The braid element on the vector representation of `SL₂`

On the vector representation `V(1)` of `SL₂` in `Rep_q(G)`, with basis `e_0`, `e_1` of degrees
`1`, `-1`, write `E^(n)`, `F^(n)` for the divided powers and `P n` for the projection onto the
graded piece of degree `n`.  For a unit `v`, Lusztig's braid element `T = T''_{i,1}` of these
data (`QuantumGroup.braidElt`) and the element `T'` of the exchanged data satisfy

* `braidElt_sl2Vector_single_zero`, `braidElt_sl2Vector_single_one`: `T e_0 = -v e_1`,
  `T e_1 = e_0`;
* `braidElt_inv_sl2Vector_single_zero`, `braidElt_inv_sl2Vector_single_one`: `T' e_0 = e_1`,
  `T' e_1 = -v⁻¹ e_0`;
* `braidElt_mul_F_mul_braidElt_inv_sl2Vector`, `braidElt_mul_E_mul_braidElt_inv_sl2Vector`:
  `T F T' = -v⁻¹ E` and `T E T' = -v F`; `braidElt_mul_braidElt_inv_sl2Vector`: `T T' = 1`.

`coordProj_coroot_sl2Vector` identifies the projections that the braid element of the index
`0` uses when the family of projections is indexed by the coroot coordinates.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace LusztigRep

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k] (q : kˣ)

/-- In the vector representation of `SL₂`, `E^(n) = 0` for `n ≥ 2`. -/
theorem sl2Vector_rho_E_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n) = 0 := by
  refine (Pi.basisFun k (Fin 2)).ext fun a => ?_
  rw [Pi.basisFun_apply]
  exact weyl_E_single_eq_zero sl2 k q 1 1 sl2_coroot_default_one 0 n a (by omega)

/-- In the vector representation of `SL₂`, `F^(n) = 0` for `n ≥ 2`. -/
theorem sl2Vector_rho_F_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n) = 0 := by
  refine (Pi.basisFun k (Fin 2)).ext fun a => ?_
  rw [Pi.basisFun_apply]
  exact weyl_F_single_eq_zero sl2 k q 1 1 sl2_coroot_default_one 0 n a (by omega)

/-- In the vector representation of `SL₂`, the projection onto the piece of degree `n` fixes
`e_0` for `n = 1` and kills it otherwise. -/
theorem sl2Vector_proj_single_zero (n : ℤ) :
    (sl2Vector k q).proj n (Pi.single 0 1 : Fin 2 → k) =
      if n = 1 then (Pi.single 0 1 : Fin 2 → k) else 0 := by
  split_ifs with h
  · rw [h]
    exact (sl2Vector k q).proj_of_mem (sl2Vector_single_zero_mem k q 1)
  · exact (sl2Vector k q).proj_of_mem_of_ne (sl2Vector_single_zero_mem k q 1) (Ne.symm h)

/-- In the vector representation of `SL₂`, the projection onto the piece of degree `n` fixes
`e_1` for `n = -1` and kills it otherwise. -/
theorem sl2Vector_proj_single_one (n : ℤ) :
    (sl2Vector k q).proj n (Pi.single 1 1 : Fin 2 → k) =
      if n = -1 then (Pi.single 1 1 : Fin 2 → k) else 0 := by
  split_ifs with h
  · rw [h]
    exact (sl2Vector k q).proj_of_mem (sl2Vector_single_one_mem k q 1)
  · exact (sl2Vector k q).proj_of_mem_of_ne (sl2Vector_single_one_mem k q 1) (Ne.symm h)

/-- A braid element of data whose divided powers vanish from the second on is a sum of eight
terms. -/
theorem braidElt_eq_sum_range_two {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (e f : ℕ → A)
    (P : ℤ → A) (he : ∀ n, 2 ≤ n → e n = 0) (hf : ∀ n, 2 ≤ n → f n = 0) :
    braidElt v e f P = ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
      braidTerm v e f P a b c := by
  rw [braidElt]
  refine WeightData.finsum_nat3_eq_sum_range
    (fun x : ℕ × ℕ × ℕ => braidTerm v e f P x.1 x.2.1 x.2.2) 2 ?_
  rintro a b c (h | h | h)
  · simp [braidTerm, he a h]
  · simp [braidTerm, hf b h]
  · simp [braidTerm, he c h]

section Elt

variable (v : kˣ)

/-- On the vector representation of `SL₂` the braid element sends `e_0` to `-v e_1`. -/
theorem braidElt_sl2Vector_single_zero :
    braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).proj n) (Pi.single 0 1 : Fin 2 → k) =
      -((v : k) • (Pi.single 1 1 : Fin 2 → k)) := by
  rw [braidElt_eq_sum_range_two k v _ _ _ (fun n h => sl2Vector_rho_E_of_two_le k q h)
    (fun n h => sl2Vector_rho_F_of_two_le k q h)]
  have hF0 : (sl2.weylRep k q 1 1 sl2_coroot_default_one) (F sl2.latticeDatum k q 0 1)
      (Pi.single 0 1) = Pi.single 1 1 := sl2Vector_F_single_zero k q 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, braidTerm,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  repeat rw [sl2Vector_proj_single_zero k q]
  simp [hF0, RestrictedUq.E_zero, RestrictedUq.F_zero]

/-- On the vector representation of `SL₂` the braid element sends `e_1` to `e_0`. -/
theorem braidElt_sl2Vector_single_one :
    braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).proj n) (Pi.single 1 1 : Fin 2 → k) =
      (Pi.single 0 1 : Fin 2 → k) := by
  rw [braidElt_eq_sum_range_two k v _ _ _ (fun n h => sl2Vector_rho_E_of_two_le k q h)
    (fun n h => sl2Vector_rho_F_of_two_le k q h)]
  have hE1 : (sl2.weylRep k q 1 1 sl2_coroot_default_one) (E sl2.latticeDatum k q 0 1)
      (Pi.single 1 1) = Pi.single 0 1 := sl2Vector_E_single_one k q 0
  have hF0 : (sl2.weylRep k q 1 1 sl2_coroot_default_one) (F sl2.latticeDatum k q 0 1)
      (Pi.single 0 1) = Pi.single 1 1 := sl2Vector_F_single_zero k q 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, braidTerm,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  repeat rw [sl2Vector_proj_single_one k q]
  simp [hE1, hF0, RestrictedUq.E_zero, RestrictedUq.F_zero]

/-- On the vector representation of `SL₂` the braid element of the exchanged data sends `e_0`
to `e_1`. -/
theorem braidElt_inv_sl2Vector_single_zero :
    braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).proj (-n)) (Pi.single 0 1 : Fin 2 → k) =
      (Pi.single 1 1 : Fin 2 → k) := by
  rw [braidElt_eq_sum_range_two k v⁻¹ _ _ _ (fun n h => sl2Vector_rho_F_of_two_le k q h)
    (fun n h => sl2Vector_rho_E_of_two_le k q h)]
  have hE1 : (sl2.weylRep k q 1 1 sl2_coroot_default_one) (E sl2.latticeDatum k q 0 1)
      (Pi.single 1 1) = Pi.single 0 1 := sl2Vector_E_single_one k q 0
  have hF0 : (sl2.weylRep k q 1 1 sl2_coroot_default_one) (F sl2.latticeDatum k q 0 1)
      (Pi.single 0 1) = Pi.single 1 1 := sl2Vector_F_single_zero k q 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, braidTerm,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  repeat rw [sl2Vector_proj_single_zero k q]
  simp [hE1, hF0, RestrictedUq.E_zero, RestrictedUq.F_zero]

/-- On the vector representation of `SL₂` the braid element of the exchanged data sends `e_1`
to `-v⁻¹ e_0`. -/
theorem braidElt_inv_sl2Vector_single_one :
    braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
        (fun n => (sl2Vector k q).proj (-n)) (Pi.single 1 1 : Fin 2 → k) =
      -(((v⁻¹ : kˣ) : k) • (Pi.single 0 1 : Fin 2 → k)) := by
  rw [braidElt_eq_sum_range_two k v⁻¹ _ _ _ (fun n h => sl2Vector_rho_F_of_two_le k q h)
    (fun n h => sl2Vector_rho_E_of_two_le k q h)]
  have hE1 : (sl2.weylRep k q 1 1 sl2_coroot_default_one) (E sl2.latticeDatum k q 0 1)
      (Pi.single 1 1) = Pi.single 0 1 := sl2Vector_E_single_one k q 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, braidTerm,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  repeat rw [sl2Vector_proj_single_one k q]
  simp [hE1, RestrictedUq.E_zero, RestrictedUq.F_zero]

/-- On the vector representation of `SL₂` the braid element `T` and the element `T'` of the
exchanged data satisfy `T T' = 1`. -/
theorem braidElt_mul_braidElt_inv_sl2Vector :
    braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).proj n) *
        braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).proj (-n)) = 1 := by
  refine (Pi.basisFun k (Fin 2)).ext fun a => ?_
  rw [Pi.basisFun_apply]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [Module.End.mul_apply, braidElt_inv_sl2Vector_single_zero, braidElt_sl2Vector_single_one,
      Module.End.one_apply]
  · rw [Module.End.mul_apply, braidElt_inv_sl2Vector_single_one, map_neg, map_smul,
      braidElt_sl2Vector_single_zero, smul_neg, neg_neg, smul_smul, Units.inv_mul, one_smul,
      Module.End.one_apply]

/-- On the vector representation of `SL₂`, `T F T' = -v⁻¹ E`: the braid element carries `F` to
`-K⁻¹ E`. -/
theorem braidElt_mul_F_mul_braidElt_inv_sl2Vector :
    braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).proj n) *
        (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1) *
        braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).proj (-n)) =
      -(((v⁻¹ : kˣ) : k) • (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 1)) := by
  refine (Pi.basisFun k (Fin 2)).ext fun a => ?_
  rw [Pi.basisFun_apply]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, braidElt_inv_sl2Vector_single_zero,
      sl2Vector_F_single_one, map_zero, LinearMap.neg_apply, LinearMap.smul_apply,
      sl2Vector_E_single_zero k q 0 one_ne_zero, smul_zero, neg_zero]
  · rw [Module.End.mul_apply, Module.End.mul_apply, braidElt_inv_sl2Vector_single_one, map_neg,
      map_smul, sl2Vector_F_single_zero, map_neg, map_smul, braidElt_sl2Vector_single_one,
      LinearMap.neg_apply, LinearMap.smul_apply, sl2Vector_E_single_one]

/-- On the vector representation of `SL₂`, `T E T' = -v F`: the braid element carries `E` to
`-F K`. -/
theorem braidElt_mul_E_mul_braidElt_inv_sl2Vector :
    braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).proj n) *
        (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 1) *
        braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
          (fun n => (sl2Vector k q).proj (-n)) =
      -((v : k) • (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1)) := by
  refine (Pi.basisFun k (Fin 2)).ext fun a => ?_
  rw [Pi.basisFun_apply]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, braidElt_inv_sl2Vector_single_zero,
      sl2Vector_E_single_one, braidElt_sl2Vector_single_zero, LinearMap.neg_apply,
      LinearMap.smul_apply, sl2Vector_F_single_zero]
  · rw [Module.End.mul_apply, Module.End.mul_apply, braidElt_inv_sl2Vector_single_one, map_neg,
      map_smul, sl2Vector_E_single_zero k q 0 one_ne_zero, smul_zero, neg_zero, map_zero,
      LinearMap.neg_apply, LinearMap.smul_apply, sl2Vector_F_single_one, smul_zero, neg_zero]

/-- On the tensor square of the vector representation of `SL₂`, a sum
`∑_n c n • F^(n) ⊗ E^(n)` is `c 0 • 1 ⊗ 1 + c 1 • F ⊗ E`. -/
theorem finsum_smul_F_tmul_E_sl2Vector (c : ℕ → k) :
    ∑ᶠ n : ℕ, c n • ((sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n) ⊗ₜ[k]
        (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n)) =
      c 0 • ((1 : Module.End k (sl2Vector k q).V) ⊗ₜ[k] (1 : Module.End k (sl2Vector k q).V)) +
        c 1 • ((sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1) ⊗ₜ[k]
          (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 1)) := by
  rw [WeightData.finsum_nat_eq_sum_range _ 2 fun n hn => by
    rw [sl2Vector_rho_F_of_two_le k q hn, TensorProduct.zero_tmul, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one, RestrictedUq.E_zero, RestrictedUq.F_zero,
    map_one]

/-- On the tensor square of the vector representation of `SL₂`, a sum
`∑_n c n • T F^(n) T' ⊗ T E^(n) T'` of the divided powers conjugated by the braid element is
`c 0 • 1 ⊗ 1 + c 1 • E ⊗ F`: the root vectors `T F T' = -v⁻¹ E` and `T E T' = -v F` of the
second letter of the word `0, 0`. -/
theorem finsum_smul_braid_F_tmul_braid_E_sl2Vector (c : ℕ → k) :
    ∑ᶠ n : ℕ, c n •
        ((braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).proj n) *
            (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n) *
            braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).proj (-n))) ⊗ₜ[k]
          (braidElt v (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).proj n) *
            (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n) *
            braidElt v⁻¹ (fun n => (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 n))
              (fun n => (sl2Vector k q).proj (-n)))) =
      c 0 • ((1 : Module.End k (sl2Vector k q).V) ⊗ₜ[k] (1 : Module.End k (sl2Vector k q).V)) +
        c 1 • ((sl2Vector k q).ρ (E sl2.latticeDatum k q 0 1) ⊗ₜ[k]
          (sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1)) := by
  rw [WeightData.finsum_nat_eq_sum_range _ 2 fun n hn => by
    rw [sl2Vector_rho_F_of_two_le k q hn, mul_zero, zero_mul, TensorProduct.zero_tmul,
      smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one, RestrictedUq.E_zero, RestrictedUq.F_zero,
    map_one, mul_one, braidElt_mul_braidElt_inv_sl2Vector,
    braidElt_mul_F_mul_braidElt_inv_sl2Vector, braidElt_mul_E_mul_braidElt_inv_sl2Vector,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul,
    Units.inv_mul, one_smul]

end Elt

/-- The projections of the braid element of the index `0` on the vector representation of
`SL₂`, when the family of projections is indexed by the coroot coordinates through a function
`g`: the sum of the projections `P μ` over the `μ` with `μ 0 = n`, where `P μ` is the sum of the
projections onto the pieces of the degrees `x` with `⟨x, α^∨⟩ = g (μ i)`, is the projection
onto the piece of degree `g n`. -/
theorem coordProj_coroot_sl2Vector (g : ℤ → ℤ) (n : ℤ) :
    coordProj (fun μ : Fin 1 → ℤ =>
        ∑ᶠ x ∈ {x : ℤ | ∀ i, sl2.coroot i x = g (μ i)}, (sl2Vector k q).proj x) 0 n =
      (sl2Vector k q).proj (g n) := by
  have h1 : {μ : Fin 1 → ℤ | μ 0 = n} = {fun _ => n} := by
    ext μ
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · rintro rfl
      rfl
  have h2 : {x : ℤ | ∀ _ : Fin 1, x = g n} = {g n} := by
    ext x
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [coordProj, h1, finsum_mem_singleton]
  exact (congrArg (fun s : Set ℤ => ∑ᶠ x ∈ s, (sl2Vector k q).proj x) h2).trans
    finsum_mem_singleton

/-- The element `a • 1 ⊗ 1 + b • f ⊗ g` of `End V ⊗ End W` sends `x ⊗ y` to
`a • x ⊗ y + b • f x ⊗ g y`. -/
theorem endTensorEnd_smul_one_add_smul_tmul_apply {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a b : k) (f : Module.End k V) (g : Module.End k W) (x : V)
    (y : W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)
        (a • ((1 : Module.End k V) ⊗ₜ[k] (1 : Module.End k W)) + b • (f ⊗ₜ[k] g))
        (x ⊗ₜ[k] y) =
      a • (x ⊗ₜ[k] y) + b • (f x ⊗ₜ[k] g y) := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.AlgebraTensorModule.map_tmul,
    Module.End.one_apply, Module.End.one_apply]

end LusztigRep

end QuantumGroup
