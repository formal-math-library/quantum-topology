import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Steps
import Mathlib.Algebra.Module.Rat

open CochainComplex

namespace Koszul

variable {n : ℕ} {P M : Type*} [CommRing P] [AddCommGroup M] [Module P M] {x : Fin n → P}
  {v : Fin n → M →+ M} (hv : ∀ i j a, x i • v j a = v j (x i • a) + if i = j then a else 0)
include hv

theorem pow_smul_apply (i : Fin n) (k : ℕ) (a : M) :
    x i ^ (k + 1) • v i a = v i (x i ^ (k + 1) • a) + (k + 1) • x i ^ k • a := by
  induction k generalizing a with
  | zero => simpa using hv i i a
  | succ k ih =>
    rw [pow_succ, mul_smul, hv, if_pos rfl, smul_add, ih, smul_smul, ← pow_succ, add_assoc,
      smul_smul, ← pow_succ, ← succ_nsmul]

theorem pow_smul_apply_of_ne {i j : Fin n} (hij : i ≠ j) (k : ℕ) (a : M) :
    x i ^ k • v j a = v j (x i ^ k • a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, hv, if_neg hij, add_zero, ih, smul_smul]

/-- **One power more.**  If the cohomology for one power more of an operator maps to zero, then a
multiple of the given one does. -/
theorem smul_raise_mem_range {μ ν : Fin n → ℕ} {i : Fin n} (hi : ν i = μ i + 1)
    (hμν : ∀ j ≠ i, ν j = μ j)
    (h : ∀ w : Finset (Fin n) → M, smulDeriv (fun j => x j ^ (1 + ν j)) w = 0 →
      w Finset.univ = 0 → raise x ν w ∈ LinearMap.range (smulDeriv (G := M) x))
    {w : Finset (Fin n) → M} (hw : smulDeriv (fun j => x j ^ (1 + μ j)) w = 0)
    (h0 : w Finset.univ = 0) :
    (μ i + 1) • raise x μ w ∈ LinearMap.range (smulDeriv (G := M) x) := by
  let B : M →+ M := (v i).comp (DistribSMul.toAddMonoidHom M (x i)) + (μ i + 2) • .id M
  let w' (t : Finset (Fin n)) : M := if i ∈ t then B (w t) else v i (w t)
  have hB (a : M) : x i ^ (1 + (μ i + 1)) • v i a = B (x i ^ (1 + μ i) • a) := by
    rw [add_comm 1, pow_smul_apply hv, pow_succ', mul_smul, add_comm 1 (μ i)]
    rfl
  have hB' {j : Fin n} (hj : j ≠ i) (k : ℕ) (a : M) : x j ^ k • B a = B (x j ^ k • a) := by
    change x j ^ k • (v i (x i • a) + (μ i + 2) • a) = v i (x i • x j ^ k • a) +
      (μ i + 2) • x j ^ k • a
    rw [smul_add, pow_smul_apply_of_ne hv hj, smul_comm (x i), smul_comm (μ i + 2)]
  have hd (t : Finset (Fin n)) : ∑ j ∈ t, koszulSign t j • x j ^ (1 + μ j) • w (t.erase j) = 0 :=
    (smulDeriv_apply _ _ _).symm.trans (congrFun hw t)
  have h1 : smulDeriv (fun j => x j ^ (1 + ν j)) w' = 0 := by
    funext t
    rw [smulDeriv_apply]
    by_cases hit : i ∈ t
    · refine Eq.trans ?_ ((congrArg B (hd t)).trans (map_zero B))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_zsmul]
      obtain rfl | hji := eq_or_ne j i
      · simp only [w', Finset.notMem_erase, if_false]
        rw [hi, hB]
      · simp only [w', Finset.mem_erase.2 ⟨hji.symm, hit⟩, if_true]
        rw [hB' hji, hμν j hji]
    · refine Eq.trans ?_ ((congrArg (v i) (hd t)).trans (map_zero _))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hit (h ▸ hj)
      have hit' : i ∉ t.erase j := fun h => hit (Finset.mem_of_mem_erase h)
      rw [map_zsmul]
      simp only [w', hit', if_false]
      rw [pow_smul_apply_of_ne hv hji, hμν j hji]
  have h2 : w' Finset.univ = 0 := by simp [w', h0]
  have h3 (t : Finset (Fin n)) : smulDeriv (fun j => x j ^ (1 + μ j)) (fun s => v i (w s)) t =
      if i ∈ t then koszulSign t i • (μ i + 1) • x i ^ μ i • w (t.erase i) else 0 := by
    have h4 (j : Fin n) (a : M) : x j ^ (1 + μ j) • v i a = v i (x j ^ (1 + μ j) • a) +
        if j = i then (μ i + 1) • x i ^ μ i • a else 0 := by
      split_ifs with hji
      · rw [hji, add_comm 1, pow_smul_apply hv]
      · rw [add_zero, pow_smul_apply_of_ne hv hji]
    rw [smulDeriv_apply]
    simp only [h4, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun j _ => (map_zsmul (v i) _ _).symm, ← map_sum, hd, map_zero,
      zero_add]
    simp [smul_ite]
  let b := raise x μ fun s => v i (w s)
  have h4 : smulDeriv x b =
      raise x μ (smulDeriv (fun j => x j ^ (1 + μ j)) fun s => v i (w s)) := by
    simpa only [pow_one] using smulDeriv_raise x (fun _ => 1) μ fun s => v i (w s)
  have h5 : (μ i + 1) • raise x μ w = raise x ν w' - smulDeriv x (contract (R := P) i b) := by
    funext t
    have h6 := deriv_contract_add (fun i => LinearMap.lsmul P M (x i)) i b t
    change smulDeriv x (contract (R := P) i b) t + contract (R := P) i (smulDeriv x b) t =
      x i • b t at h6
    rw [Pi.sub_apply, eq_sub_of_add_eq h6, h4, contract_apply, Pi.smul_apply]
    simp only [b, raise_apply]
    by_cases hit : i ∈ t
    · have h7 : ∏ j ∈ tᶜ, x j ^ ν j = ∏ j ∈ tᶜ, x j ^ μ j := Finset.prod_congr rfl fun j hj => by
        rw [hμν j fun h => Finset.mem_compl.1 hj (h ▸ hit)]
      simp only [w', hit, if_true, h7, sub_zero]
      rw [smul_comm (x i), hv, if_pos rfl, smul_comm (μ i + 1), ← smul_sub]
      refine congrArg _ ?_
      change (μ i + 1) • w t = v i (x i • w t) + (μ i + 2) • w t - (v i (x i • w t) + w t)
      rw [add_sub_add_left_eq_sub, eq_sub_iff_add_eq, ← succ_nsmul]
    · have hit' : i ∈ tᶜ := Finset.mem_compl.2 hit
      have h7 : ∏ j ∈ tᶜ, x j ^ ν j = x i * ∏ j ∈ tᶜ, x j ^ μ j := by
        rw [← Finset.mul_prod_erase _ _ hit', ← Finset.mul_prod_erase tᶜ (fun j => x j ^ μ j) hit',
          hi, pow_succ', mul_assoc]
        refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun j hj => ?_))
        rw [hμν j (Finset.ne_of_mem_erase hj)]
      simp only [w', hit, if_false, h7, h3, Finset.mem_insert_self, if_true,
        Finset.erase_insert hit, Finset.compl_insert]
      rw [mul_smul, sub_sub_cancel, smul_comm (∏ j ∈ tᶜ.erase i, _), smul_smul,
        koszulSign_mul_self, one_smul, smul_comm (∏ j ∈ tᶜ.erase i, _), smul_smul, mul_comm,
        Finset.mul_prod_erase _ (fun j => x j ^ μ j) hit']
  rw [h5]
  exact sub_mem (h w' h1 h2) (LinearMap.mem_range_self _ _)

/-- **The cohomology vanishes below the top** if that for some higher power maps to zero. -/
theorem mem_range_of_raise_mem_range [Module ℚ M] {k : ℕ}
    (h : ∀ w : Finset (Fin n) → M, smulDeriv (fun j => x j ^ (1 + k)) w = 0 →
      w Finset.univ = 0 → raise x (fun _ => k) w ∈ LinearMap.range (smulDeriv (G := M) x))
    {w : Finset (Fin n) → M} (hw : smulDeriv x w = 0) (h0 : w Finset.univ = 0) :
    w ∈ LinearMap.range (smulDeriv (G := M) x) := by
  have h1 (N : ℕ) : ∀ μ : Fin n → ℕ, (∀ j, μ j ≤ k) → ∑ j, (k - μ j) = N →
      ∀ w : Finset (Fin n) → M, smulDeriv (fun j => x j ^ (1 + μ j)) w = 0 →
        w Finset.univ = 0 → raise x μ w ∈ LinearMap.range (smulDeriv (G := M) x) := by
    induction N with
    | zero =>
      intro μ hμ hN
      obtain rfl : μ = fun _ => k := funext fun j =>
        (hμ j).antisymm
          (Nat.sub_eq_zero_iff_le.1 (Finset.sum_eq_zero_iff.1 hN j (Finset.mem_univ j)))
      exact h
    | succ N ih =>
      intro μ hμ hN w hw h0
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hN.trans_ne N.succ_ne_zero)
      have hi' : μ i + 1 ≤ k := by omega
      have h2 := ih (Function.update μ i (μ i + 1)) (fun j => by
        obtain rfl | hj := eq_or_ne j i
        · simpa using hi'
        · simpa [hj] using hμ j) (by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hN ⊢
          rw [Function.update_self, Finset.sum_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
          omega)
      obtain ⟨c, hc⟩ := smul_raise_mem_range hv (Function.update_self i (μ i + 1) μ)
        (fun j hj => Function.update_of_ne hj _ _) h2 hw h0
      refine ⟨(μ i + 1 : ℚ)⁻¹ • c, ?_⟩
      rw [map_rat_smul, hc, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_succ,
        inv_mul_cancel₀ (by positivity), one_smul]
  have h2 : raise x 0 w = w := funext fun t => by simp [raise_apply]
  exact h2 ▸ h1 _ 0 (fun _ => Nat.zero_le _) rfl w (by simpa using hw) h0

end Koszul
