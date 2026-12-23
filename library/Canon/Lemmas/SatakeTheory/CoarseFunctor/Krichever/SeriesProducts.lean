import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SmallRing

/-!
# Series that agree on infinitesimal neighbourhoods

A function with coefficients in a ring, over a chart with expansions at a point, is determined by
its values on the infinitesimal neighbourhoods of the point.

## Main results

* `SatakeTheory.CoarseFunctor.expandOver_eq_sum_of_truncations`
-/

noncomputable section

open LaurentSeries TensorProduct
open PowerSeries (mk)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k R A : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {e : A →ₐ[k] k⸨X⸩} {d : ℕ}

/-- **A function is a combination of series** if it is so on every infinitesimal neighbourhood of
the point, where a coordinate `t` has independent powers. -/
theorem expandOver_eq_sum_of_truncations (he : ∀ f, ∀ m < 0, (e f).coeff m = 0) {G : R ⊗[k] A}
    {v : Fin d → R⸨X⸩} (hv : ∀ i, ∀ m < 0, (v i).coeff m = 0) {r : Fin d × ℕ → R}
    (h : ∀ N : ℕ, ∃ (B : Type*) (_ : CommRing B) (_ : Algebra k B) (m : A →ₐ[k] B) (t : B),
      t ^ N = 0 ∧ (LinearIndependent k fun j : Fin N => t ^ (j : ℕ)) ∧
      (∀ f, m f = ∑ j ∈ Finset.range N, (e f).coeff j • t ^ j) ∧
      Algebra.TensorProduct.map (AlgHom.id k R) m G =
        ∑ i, (∑ j ∈ Finset.range N, (v i).coeff j ⊗ₜ (t ^ j)) *
          ∑ j ∈ Finset.range N, (1 ⊗ₜ t) ^ j * r (i, j) ⊗ₜ 1) :
    expandOver R e G = ∑ i, HahnSeries.ofPowerSeries ℤ R (mk fun n => r (i, n)) * v i := by
  have hv' (i) : HahnSeries.ofPowerSeries ℤ R (mk fun n => (v i).coeff n) = v i := by
    ext n
    rcases lt_or_ge n 0 with hn | hn
    · rw [PowerSeries.coeff_coe, if_pos hn, hv i n hn]
    · lift n to ℕ using hn
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  have hs : ∑ i, HahnSeries.ofPowerSeries ℤ R (mk fun n => r (i, n)) * v i =
      HahnSeries.ofPowerSeries ℤ R (∑ i, mk (fun n => r (i, n)) * mk fun n => (v i).coeff n) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hv']
  rw [hs]
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · rw [PowerSeries.coeff_coe, if_pos hn]
    clear h
    induction G with
    | zero => simp
    | add y z hy hz => rw [map_add, HahnSeries.coeff_add, hy, hz, add_zero]
    | tmul x a =>
      rw [expandOver_tmul, HahnSeries.coeff_smul, coeff_mapSeries, he a n hn, map_zero, smul_zero]
  lift n to ℕ using hn
  obtain ⟨B, _, _, m, t, htN, ht, hm, hG⟩ := h (n + 1)
  -- the coefficient of `t ^ n`
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 ht)
  let l : B →ₗ[k] k := Finsupp.lapply (Fin.last n) ∘ₗ g
  have hl (j : ℕ) : l (t ^ j) = if j = n then 1 else 0 := by
    rcases lt_or_ge n j with hj | hj
    · rw [pow_eq_zero_of_le (Nat.succ_le_of_lt hj) htN, map_zero, if_neg (by omega)]
    · have h := LinearMap.congr_fun hg (Finsupp.single ⟨j, by omega⟩ 1)
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at h
      change g (t ^ j) (Fin.last n) = _
      refine (DFunLike.congr_fun h (Fin.last n)).trans ?_
      rw [LinearMap.id_apply, Finsupp.single_apply]
      simp [Fin.ext_iff]
  let Φ : R ⊗[k] B →ₗ[k] R := TensorProduct.rid k R ∘ₗ l.lTensor R
  have hΦ (x : R) (b : B) : Φ (x ⊗ₜ b) = l b • x := rfl
  have h₁ : Φ (Algebra.TensorProduct.map (AlgHom.id k R) m G) = (expandOver R e G).coeff n := by
    clear h hG
    induction G with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, HahnSeries.coeff_add]
    | tmul x a =>
      rw [Algebra.TensorProduct.map_tmul, hΦ, hm, map_sum, expandOver_tmul, HahnSeries.coeff_smul,
        coeff_mapSeries, Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ n)
          fun j _ hj => by rw [map_smul, hl, if_neg hj, smul_zero]]
      rw [map_smul, hl, if_pos rfl, smul_eq_mul, mul_one, Algebra.smul_def, smul_eq_mul, mul_comm]
      rfl
  rw [← h₁, hG, LaurentSeries.coeff_coe_powerSeries, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (mk _), PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have ha (a : ℕ) : Φ ((v i).coeff j ⊗ₜ (t ^ j) * ((1 ⊗ₜ t) ^ a * r (i, a) ⊗ₜ 1)) =
      if a = n - j then (v i).coeff j * r (i, a) else 0 := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hΦ, one_pow, one_mul, mul_one, ← pow_add, hl]
    split_ifs <;> first | omega | simp
  rw [map_sum, Finset.sum_congr rfl fun a _ => ha a, Finset.sum_ite_eq', if_pos (by simp),
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]

end SatakeTheory.CoarseFunctor

end
