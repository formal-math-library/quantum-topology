/-
Integrals over vertices when two R-matrices agree in low degree.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals

/-!
# Integrals over vertices and the first difference of two `R`-matrices

The integral of a translate of the degree-zero theory against cotangent classes vanishes above
the dimension, sees the translation only up to the missing degree, and is zero when two of the
inserted vectors lie in different idempotents.

## Main results

* `StableMappingClass.Recon.vertexIntegral_eq_zero`: above the dimension.
* `StableMappingClass.Recon.vertexIntegral_congr`: translations agreeing in low degree.
* `StableMappingClass.Recon.vertexIntegral_eq_zero_of_mixed`: vectors in different idempotents.
* `StableMappingClass.Recon.edgeCoeff_congr`: the edge series sees low coefficients alone.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The edge coefficient at `(a, b)` sees the coefficients of `R⁻¹` up to `a + b + 1` alone. -/
theorem edgeCoeff_congr {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) {R R' : RMatrix η}
    {a b : ℕ} (h : ∀ j ≤ a + b + 1, R.invCoeff j = R'.invCoeff j) :
    R.edgeCoeff hη a b = R'.edgeCoeff hη a b := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [RMatrix.defectCoeff, RMatrix.defectCoeff, h (a + 1 + j) (by omega), h (b - j) (by omega)]

omit [FiniteDimensional ℂ V] in
/-- The translation vector sees the coefficients of `R⁻¹` one degree lower. -/
theorem translationCoeff_congr {η : LinearMap.BilinForm ℂ V} {R R' : RMatrix η} (one : V) {k : ℕ}
    (h : ∀ j < k, R.invCoeff j = R'.invCoeff j) {j : ℕ} (hj : j ≤ k) :
    R.translationCoeff one j = R'.translationCoeff one j := by
  rcases j with _ | j
  · rfl
  · simp only [RMatrix.translationCoeff, h j (by omega)]

variable {M : ModuliIntersectionData.{1}} {F : UnitalCohFT M V} (H : IntegralFacts M)
  (R R' : RMatrix F.pairing) {Θ Θ' : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
  {g n : ℕ} (h : 2 < 2 * g + n)

include H hΘ h

/-- **Above the dimension the integral over a vertex vanishes.** -/
theorem vertexIntegral_eq_zero (x : Fin n → V) (c : Fin n → ℕ) (hc : 3 * g + n - 3 < ∑ a, c a) :
    M.integral g n (Θ g n x * psiProduct M c) = 0 := by
  rw [Frame.vertexIntegral_eq H R hΘ h]
  refine Finset.sum_eq_zero fun m _ => smul_eq_zero.2 <| Or.inr <| Finset.sum_eq_zero fun k' _ => ?_
  split_ifs with hk
  · obtain ⟨j, hj⟩ : ∃ j, (k' j : ℕ) < 2 := by
      by_contra hs
      push Not at hs
      have h2 := Finset.card_nsmul_le_sum univ (fun i => (k' i : ℕ)) 2 fun i _ => hs i
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      omega
    rw [MultilinearMap.map_coord_zero (F.degreeZero.omega g (n + m)) (Fin.natAdd n j)
      (by rw [Fin.append_right]; exact translationCoeff_of_lt_two R F.unit hj)]
    simp
  · rfl

include hΘ'

/-- **Translations which agree in low degree give the same integral.** -/
theorem vertexIntegral_congr {k : ℕ} (hR : ∀ j < k, R.invCoeff j = R'.invCoeff j) (x : Fin n → V)
    (c : Fin n → ℕ) (hc : 3 * g + n - 3 < k + ∑ a, c a) :
    M.integral g n (Θ g n x * psiProduct M c) = M.integral g n (Θ' g n x * psiProduct M c) := by
  rw [Frame.vertexIntegral_eq H R hΘ h, Frame.vertexIntegral_eq H R' hΘ' h]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun k' _ => ?_)
  refine ite_congr rfl (fun hk => ?_) fun _ => rfl
  by_cases hs : ∃ j, (k' j : ℕ) < 2
  · obtain ⟨j, hj⟩ := hs
    rw [MultilinearMap.map_coord_zero (F.degreeZero.omega g (n + m)) (Fin.natAdd n j)
        (by rw [Fin.append_right]; exact translationCoeff_of_lt_two R F.unit hj),
      MultilinearMap.map_coord_zero (F.degreeZero.omega g (n + m)) (Fin.natAdd n j)
        (by rw [Fin.append_right]; exact translationCoeff_of_lt_two R' F.unit hj)]
  · push Not at hs
    have e : (fun j => R.translationCoeff F.unit (k' j)) =
        fun j => R'.translationCoeff F.unit (k' j) := funext fun j => by
      refine translationCoeff_congr F.unit hR ?_
      have h1 := Finset.add_sum_erase univ (fun i => (k' i : ℕ)) (Finset.mem_univ j)
      have h2 := Finset.card_nsmul_le_sum (univ.erase j) (fun i => (k' i : ℕ)) 2 fun i _ => hs i
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h2
      omega
    rw [e]

omit hΘ'

/-- **Vectors in different idempotents give zero.** -/
theorem vertexIntegral_eq_zero_of_mixed (f : Frame F)
    (hω : ∀ g n, 2 < 2 * g + n → f.HasTQFTValues g n) (x : Fin n → V) (c : Fin n → ℕ)
    {a b : Fin n} (hab : ∀ i, f.coord (x a) i = 0 ∨ f.coord (x b) i = 0) :
    M.integral g n (Θ g n x * psiProduct M c) = 0 := by
  rw [Frame.vertexIntegral_eq H R hΘ h]
  refine Finset.sum_eq_zero fun m _ => smul_eq_zero.2 <| Or.inr <| Finset.sum_eq_zero fun k' _ => ?_
  split_ifs with hk
  · have hz : ∀ y : Fin m → V, f.tqftValue g (Fin.append x y) = 0 := fun y => by
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero.2 (Or.inr ?_)
      rcases hab i with hi | hi
      · exact Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd m a)) (by rw [Fin.append_left, hi])
      · exact Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd m b)) (by rw [Fin.append_left, hi])
    rw [hω g (n + m) (by omega), hz, zero_smul]
    simp
  · rfl

end StableMappingClass.Recon
