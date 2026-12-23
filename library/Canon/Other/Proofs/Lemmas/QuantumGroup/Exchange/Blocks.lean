import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Fundamental
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingSeries
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding

/-!
# The exchange past the two top weights

Let `A` be simple of a highest weight `w`, with highest weight vector `a` and its coefficient `ξ`.
In the leading coefficients the braiding of `X` past `A` is an exchange `T`. Its coordinates on
the weights `w` and `w - α i` (for `w i = 1`) are, on `u ⊗ a`, a nonzero scalar and a nonzero
multiple of `E i u`; on `u ⊗ F i a`, a nonzero multiple of `F i u` and, if `E i u = 0`, a nonzero
multiple of `u`.

## Main results

* `Canon.WeightRepresentation.IsHighest.exchange_top`, `exchange_raise`, `exchange_lower`,
  `exchange_swap`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup

variable {L A X : WeightRepresentation D.weightLattice q} {l w : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} {a : A.space} {ξ : A.space →ₗ[k] k} {i : I}
  {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : X.tensor A ⟶ A.tensor X}

/-- The quantum integers behind the exchange of two lines. -/
theorem qInt_mul_qInt_sub (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) (a b : ℤ) :
    qInt (q ^ D.d i) (a + b) * qInt (q ^ D.d i) (a + 1) - qInt (q ^ D.d i) b =
      qInt (q ^ D.d i) a * qInt (q ^ D.d i) (a + b + 1) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 (qi_sub_inv_ne_zero D hq i)) ?_
  have e := sub_inv_mul_qInt (q ^ D.d i)
  calc _ = ((((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k)) * qInt (q ^ D.d i) (a + b)) *
        ((((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k)) * qInt (q ^ D.d i) (a + 1)) -
        (((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k)) *
          ((((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k)) * qInt (q ^ D.d i) b) := by ring
    _ = ((((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k)) * qInt (q ^ D.d i) a) *
        ((((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k)) *
          qInt (q ^ D.d i) (a + b + 1)) := by
      rw [e, e, e, e, e]
      simp only [zpow_add, zpow_neg, mul_inv_rev, Units.val_mul, zpow_one,
        Units.val_inv_eq_inv_val]
      field_simp
      ring
    _ = _ := by ring

/-- The braiding on weight vectors, contracted with a functional. -/
theorem exists_slice_braiding (hc : IsRMatrixBraiding κ c) :
    ∃ θ : List I → List I →₀ k, θ [] = single [] 1 ∧ (∀ s, ∀ b ∈ (θ s).support, s.Perm b) ∧
      (∀ j, (∃ U : WeightRepresentation D.weightLattice q, U.E j ≠ 0) →
        θ [j] [j] = ((q ^ D.d j : kˣ) : k) - (((q ^ D.d j)⁻¹ : kˣ) : k)) ∧
      ∀ (χ : A.space →ₗ[k] k), ∀ μ ρ, ∀ u ∈ X.weightSpace μ, ∀ b ∈ A.weightSpace ρ,
        ∃ S : Finset (List I), (∀ s ∉ S, X.monomialE s u = 0) ∧
          slice X χ (c.toLinearMap (u ⊗ₜ b)) = ∑ s ∈ S, (θ s).sum fun t r =>
            (r * (κ (μ + (s.map D.weightLattice.root).sum)
              (ρ - (s.map D.weightLattice.root).sum) : k) * χ (A.monomialF t b)) •
                X.monomialE s u := by
  obtain ⟨θ, ⟨h0, hperm, -, hn⟩, hser⟩ := hc.exists_series
  refine ⟨θ, h0, hperm, fun j ⟨U, hU⟩ => ?_, fun χ μ ρ u hu b hb => ?_⟩
  · simpa [qFactorial, qInt, qNat] using hn j 1 ⟨U, by rwa [pow_one]⟩
  · obtain ⟨S, hS, e⟩ := hser μ ρ u hu b hb
    refine ⟨S, hS, ?_⟩
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun t _ => ?_
    rw [map_smul, slice_tmul, smul_smul]

namespace IsHighest

section Braiding

variable (hD : D.IsFiniteType) (hA : IsHighest A w a ξ)

include hD hA

/-- The coefficient of the highest weight vector kills the monomials in the `F j`. -/
theorem apply_monomialF {t : List I} (ht : t ≠ []) (b : A.space) : ξ (A.monomialF t b) = 0 := by
  obtain ⟨j, t, rfl⟩ := List.exists_cons_of_ne_nil ht
  simp [monomialF, hA.apply_F hD]

/-- The coefficient of `F i a` kills every other monomial in the `F j`. -/
theorem apply_E_monomialF {t : List I} (ht : t ≠ [i]) : ξ (A.E i (A.monomialF t a)) = 0 := by
  classical
  rcases t with - | ⟨j, t⟩
  · simp [monomialF, hA.E_eq_zero]
  rcases eq_or_ne j i with rfl | hji
  · have ht' : t ≠ [] := fun e => ht (by rw [e])
    have hsum : A.monomialF t a ∈ A.weightSpace (w - (t.map D.weightLattice.root).sum) := by
      clear ht ht'
      induction t with
      | nil => simpa [monomialF] using hA.mem
      | cons j' t ih =>
        have := A.F_mem j' _ _ ih
        simpa [monomialF, List.map_cons, sub_add_eq_sub_sub, sub_right_comm] using this
    have e := A.E_F_self j _ _ hsum
    rw [sub_eq_iff_eq_add] at e
    simp [monomialF] at e ⊢
    have h0 := hA.apply_monomialF hD ht' a
    simp [monomialF] at h0
    rw [e, map_add, map_smul, h0, hA.apply_F hD]
    simp
  · have e := LinearMap.congr_fun (A.E_F_ne i j hji.symm) (A.monomialF t a)
    simp [monomialF] at e ⊢
    rw [e, hA.apply_F hD]

/-- The braiding followed by the coefficient of the highest weight vector. -/
theorem slice_braiding (hc : IsRMatrixBraiding κ c) {μ ρ : I → ℤ} {u : X.space}
    (hu : u ∈ X.weightSpace μ) {b : A.space} (hb : b ∈ A.weightSpace ρ) :
    slice X ξ (c.toLinearMap (u ⊗ₜ b)) = ((κ μ ρ : k) * ξ b) • u := by
  classical
  obtain ⟨θ, h0, hperm, -, hθ⟩ := exists_slice_braiding hc
  obtain ⟨S, hS, e⟩ := hθ ξ μ ρ u hu b hb
  rw [e, Finset.sum_eq_single []]
  · simp [h0, monomialE, monomialF]
  · intro s _ hs
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t ≠ [] := fun e => hs (List.perm_nil.1 (e ▸ hperm s t ht))
    simp [hA.apply_monomialF hD ht']
  · intro h
    have := hS [] h
    simp [monomialE] at this
    simp [this]

variable (hw : w i = 1)

include hw

/-- The braiding of `u ⊗ a` followed by the coefficient of `F i a`. -/
theorem slice_E_braiding_top (hc : IsRMatrixBraiding κ c) {μ : I → ℤ} {u : X.space}
    (hu : u ∈ X.weightSpace μ) :
    slice X (ξ ∘ₗ A.E i) (c.toLinearMap (u ⊗ₜ a)) =
      ((κ μ w : k) * (((q ^ D.d i) ^ (-(μ i + 1)) : kˣ) : k) *
        (((q ^ D.d i : kˣ) : k) - (((q ^ D.d i)⁻¹ : kˣ) : k))) • X.E i u := by
  classical
  have hκ : κ (μ + D.weightLattice.root i) (w - D.weightLattice.root i) =
      κ μ w * (q ^ D.d i) ^ (-(μ i + 1)) := by
    obtain ⟨hadd, hsymm, hroot, -⟩ := hc
    have e1 : κ μ w = κ μ (w - D.weightLattice.root i) * KValue D.weightLattice q i μ := by
      conv_lhs => rw [← sub_add_cancel w (D.weightLattice.root i)]
      rw [hsymm μ, hadd, hsymm (w - _) μ, hroot]
    rw [hadd, hroot, e1]
    simp [KValue, CartanDatum.weightLattice, D.a_self, hw, zpow_add, mul_assoc]
  obtain ⟨θ, -, hperm, hθ1, hθ⟩ := exists_slice_braiding hc
  obtain ⟨S, hS, e⟩ := hθ (ξ ∘ₗ A.E i) μ w u hu a hA.mem
  have hone : ξ (A.E i (A.monomialF [i] a)) = 1 := by
    simp [monomialF, hA.E_F_top, hw, hA.apply_self, qInt, qNat]
  rw [e, Finset.sum_eq_single [i]]
  · rw [Finsupp.sum_eq_single [i]]
    · rw [hθ1 i ⟨A, fun h => one_ne_zero (α := k) ?_⟩]
      · simp only [LinearMap.comp_apply, hone, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, hκ, Units.val_mul, mul_one, monomialE, List.prod_cons,
          List.prod_nil]
        congr 1
        ring
      · rw [← hone, h]
        simp
    · intro t _ ht
      simp [hA.apply_E_monomialF hD ht]
    · simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t ≠ [i] := fun e => hs (List.perm_singleton.1 (e ▸ hperm s t ht))
    simp [hA.apply_E_monomialF hD ht']
  · intro h
    simp [hS [i] h]

/-- The braiding of `u ⊗ F i a` followed by the coefficient of `F i a`. -/
theorem slice_E_braiding_below (hc : IsRMatrixBraiding κ c) {μ : I → ℤ} {u : X.space}
    (hu : u ∈ X.weightSpace μ) :
    slice X (ξ ∘ₗ A.E i) (c.toLinearMap (u ⊗ₜ A.F i a)) =
      (κ μ (w - D.weightLattice.root i) : k) • u := by
  classical
  obtain ⟨θ, h0, hperm, -, hθ⟩ := exists_slice_braiding hc
  obtain ⟨S, hS, e⟩ := hθ (ξ ∘ₗ A.E i) μ _ u hu _ (A.F_mem i w a hA.mem)
  rw [e, Finset.sum_eq_single []]
  · simp [h0, monomialE, monomialF, hA.E_F_top, hw, hA.apply_self, qInt, qNat]
  · intro s _ hs
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t ≠ [] := fun e => hs (List.perm_nil.1 (e ▸ hperm s t ht))
    have := hA.apply_E_monomialF hD (i := i) (t := t ++ [i]) (by simpa using ht')
    simp [monomialF] at this ⊢
    simp [this]
  · intro h
    have := hS [] h
    simp [monomialE] at this
    simp [this]

end Braiding

section Exchange

variable (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (h : IsHighest L l v φ)
  (hA : IsHighest A w a ξ) (hc : IsRMatrixBraiding κ c)
  (hl : IsFusible X A l) (hl' : IsFusible A X l)
  {J : X.space ⊗[k] A.space →ₗ[k] X.space ⊗[k] A.space} (hJ : IsFusion L X A l φ J)
  {J' : A.space ⊗[k] X.space →ₗ[k] A.space ⊗[k] X.space} (hJ' : IsFusion L A X l φ J')
  {T : X.space ⊗[k] A.space →ₗ[k] A.space ⊗[k] X.space}
  (hT : ∀ z, J' (T z) = c.toLinearMap (J z))
  {μ : I → ℤ} {u : X.space} (hu : u ∈ X.weightSpace μ)

include hD hq h hA hc hl hl' hJ hJ' hT hu

/-- A highest line passes every weight vector with a nonzero scalar. -/
theorem exchange_top : slice X ξ (T (u ⊗ₜ a)) = (κ μ w : k) • u := by
  rw [← slice_fusion hD hq h hA hl' hJ', hT, fusion_top hD hq h hA hl hJ hu,
    hA.slice_braiding hD hc hu hA.mem, hA.apply_self, mul_one]

variable (hw : w i = 1) (hli : 0 < l i)

include hw hli

/-- A highest line passing `u` turns into the line below and raises `u`. -/
theorem exchange_raise :
    slice X (ξ ∘ₗ A.E i) (T (u ⊗ₜ a)) =
      ((κ μ w : k) * (((q ^ D.d i) ^ (l i - μ i) : kˣ) : k) *
        (qInt (q ^ D.d i) (l i + 1))⁻¹) • X.E i u := by
  have e := slice_E_fusion hD hq h hA hw hl' (by omega) hJ' (T (u ⊗ₜ a))
  rw [exchange_top hD hq h hA hc hl hl' hJ hJ' hT hu, hT, fusion_top hD hq h hA hl hJ hu,
    hA.slice_E_braiding_top hD hw hc hu, map_smul, map_smul,
    X.Kinv_apply i (X.E_mem i μ u hu)] at e
  rw [← sub_eq_iff_eq_add.1 e.symm |>.symm, smul_smul, smul_smul, ← add_smul]
  congr 1
  have hn := qInt_qi_ne_zero (D := D) hq i (show l i + 1 ≠ 0 by omega)
  have e' := sub_inv_mul_qInt (q ^ D.d i) (l i + 1)
  simp only [KValue, CartanDatum.weightLattice, LinearMap.proj_apply, Pi.add_apply, D.a_self,
    sub_eq_add_neg, neg_add, zpow_add, zpow_neg, zpow_one, zpow_two, mul_inv_rev, Units.val_mul,
    Units.val_inv_eq_inv_val] at e' ⊢
  field_simp at e' ⊢
  linear_combination e'

variable (hμi : 0 < l i + μ i)

include hμi

omit hli in
/-- The line below the highest one passing `u` becomes highest and lowers `u`. -/
theorem exchange_lower :
    slice X ξ (T (u ⊗ₜ A.F i a)) =
      (-((((q ^ D.d i) ^ (-(l i + 1)) : kˣ) : k) * (qInt (q ^ D.d i) (l i + μ i))⁻¹ *
        (κ (μ - D.weightLattice.root i) w : k))) • X.F i u := by
  rw [← slice_fusion hD hq h hA hl' hJ', hT,
    fusion_F_top hD hq h hA hw hl hJ (by omega) hu, map_sub, map_sub, map_smul, map_smul,
    hA.slice_braiding hD hc hu (A.F_mem i w a hA.mem),
    hA.slice_braiding hD hc (X.F_mem i μ u hu) hA.mem, hA.apply_F hD, hA.apply_self, mul_zero,
    zero_smul, zero_sub, mul_one, smul_smul, neg_smul]

/-- The line below the highest one passes a vector killed by `E i` with a nonzero scalar. -/
theorem exchange_swap (hE : X.E i u = 0) :
    slice X (ξ ∘ₗ A.E i) (T (u ⊗ₜ A.F i a)) =
      ((κ μ (w - D.weightLattice.root i) : k) * (qInt (q ^ D.d i) (l i) *
        qInt (q ^ D.d i) (l i + μ i + 1) *
          (qInt (q ^ D.d i) (l i + μ i) * qInt (q ^ D.d i) (l i + 1))⁻¹)) • u := by
  have e := slice_E_fusion hD hq h hA hw hl' (by omega) hJ' (T (u ⊗ₜ A.F i a))
  have hFu := X.F_mem i μ u hu
  have hEF : X.E i (X.F i u) = qInt (q ^ D.d i) (μ i) • u := by
    have := X.E_F_self i μ u hu
    simpa [hE, CartanDatum.weightLattice] using this
  rw [exchange_lower hD hq h hA hc hl hl' hJ hJ' hT hu hw hμi, hT,
    fusion_F_top hD hq h hA hw hl hJ (by omega) hu, map_sub, map_sub, map_smul, map_smul,
    hA.slice_E_braiding_below hD hw hc hu, hA.slice_E_braiding_top hD hw hc hFu, map_smul,
    map_smul, hEF, map_smul, X.Kinv_apply i hu] at e
  rw [← sub_eq_iff_eq_add.1 e.symm |>.symm]
  simp only [smul_smul, ← sub_smul, ← add_smul]
  congr 1
  obtain ⟨hadd, hsymm, hroot, -⟩ := hc
  have h1 := hadd (μ - D.weightLattice.root i) (D.weightLattice.root i) w
  rw [sub_add_cancel, hroot] at h1
  have h2 : κ μ (w - D.weightLattice.root i) * KValue D.weightLattice q i μ = κ μ w := by
    rw [← hroot, hsymm μ (w - _), ← hadd, sub_add_cancel, hsymm w]
  rw [h1] at h2
  rw [eq_mul_inv_of_mul_eq h2, ← qInt_mul_qInt_sub hq i (l i) (μ i)]
  have hn := qInt_qi_ne_zero (D := D) hq i (show l i + 1 ≠ 0 by omega)
  have hn' := qInt_qi_ne_zero (D := D) hq i (show l i + μ i ≠ 0 by omega)
  have e' := sub_inv_mul_qInt (q ^ D.d i) (l i + 1)
  simp only [KValue, CartanDatum.weightLattice, LinearMap.proj_apply, Pi.sub_apply, D.a_self, hw,
    sub_eq_add_neg, neg_add, neg_neg, zpow_add, zpow_neg, zpow_one, zpow_two, mul_inv_rev,
    Units.val_mul, Units.val_inv_eq_inv_val] at e' ⊢
  field_simp at e' ⊢
  linear_combination (-qInt (q ^ D.d i) (μ i)) * e'

end Exchange

end IsHighest

end WeightRepresentation

end Canon
