/-
The potentials of vortices with moving zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Dependence
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize

/-!
# Vortices with moving zeros

Let the zeros of a vortex of degree `m` depend on a parameter. Then the derivatives of its potential
in the parameter and the point are bounded by those of the zeros, with constants that depend on `m`
only. The zeros may meet.

## Main results

* `SeibergWitten.VortexEnd.familyPotential`: the potentials of a family.
* `SeibergWitten.VortexEnd.exists_norm_iteratedFDeriv_potential_prod_le`,
  `SeibergWitten.VortexEnd.exists_norm_iteratedFDeriv_familyPotential_le`: the bounds.
-/

open Complex InnerProductSpace Laplacian Polynomial SeibergWitten.PlaneVortex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ}

/-- Bounds for the derivatives of a product. -/
private theorem norm_iteratedFDeriv_fin_prod_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : Fin m → E → ℂ} {x : E} {D : ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hD0 : 0 ≤ D)
    (hD : ∀ i j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ n (fun x => ∏ i, f i x) x‖ ≤ (∏ i, (1 + ‖f i x‖)) * (m * D) ^ n := by
  classical
  have h1 : (m : ℝ) ^ n = ∑ p ∈ (Finset.univ : Finset (Fin m)).sym n, (p.val.countPerms : ℝ) := by
    have h2 := Finset.sum_pow (s := (Finset.univ : Finset (Fin m))) (fun _ => (1 : ℝ)) n
    simpa using h2
  refine (norm_iteratedFDeriv_prod_le (fun i _ => hf i) (mod_cast le_top)).trans ?_
  rw [mul_pow, h1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h2 : ∏ j, ‖iteratedFDeriv ℝ (p.val.count j) (f j) x‖ ≤ (∏ i, (1 + ‖f i x‖)) * D ^ n := by
    have h3 : D ^ n = ∏ j, D ^ p.val.count j := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      simp
    rw [h3, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
    rcases Nat.eq_zero_or_pos (p.val.count j) with h4 | h4
    · rw [h4, norm_iteratedFDeriv_zero]
      linarith
    · exact (hD j _ h4 ((Multiset.count_le_card _ _).trans_eq p.2)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg (f j x)]))
  exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (mul_left_comm _ _ _)

/-- The coefficients of a polynomial with moving zeros. -/
theorem contDiff_coeff_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {r : ι → E → ℂ} (hr : ∀ i, ContDiff ℝ ∞ (r i)) (s : Finset ι) (k : ℕ) :
    ContDiff ℝ ∞ fun x => (∏ i ∈ s, (X - C (r i x))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using contDiff_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine ContDiff.sub ?_ ((hr i).mul (ih k))
    cases k with
    | zero => simpa using contDiff_const
    | succ k => simpa using ih k

/-- **Bounds for the derivatives of the potential** when the zeros move. -/
theorem exists_norm_iteratedFDeriv_potential_prod_le.{u} (hκ : 0 < κ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ A : ℝ, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : Fin m → E → ℂ} {x : E}
      {D : ℝ}, (∀ i, ContDiff ℝ ∞ (r i)) → 0 ≤ D →
        (∀ i j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (r i) x‖ ≤ D ^ j) → ∀ z,
          ‖iteratedFDeriv ℝ n (fun x => potential κ (∏ i, (X - C (r i x))) z) x‖ ≤ A * D ^ n := by
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_potential_le hκ m hn
  refine ⟨A * (max 1 K * m) ^ n, fun {E _ _ r x D} hr hD0 hD z => ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine hA (fun x => monic_prod_X_sub_C _ _) (fun x => by simp)
    (fun i => (contDiff_coeff_prod hr _ _).contDiffAt) (fun i h1 hi w => ?_) z
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  have h2 := norm_iteratedFDeriv_fin_prod_le (f := fun j x => w - r j x) (x := x) (n := i)
    (fun j => contDiff_const.sub (hr j)) hD0 (fun j k hk hki => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h3 : fderiv ℝ (fun x => w - r j x) = -fderiv ℝ (r j) :=
        funext fun y => fderiv_const_sub w
      rw [← norm_iteratedFDeriv_fderiv, h3, iteratedFDeriv_neg_apply, norm_neg,
        norm_iteratedFDeriv_fderiv]
      exact hD j _ hk (hki.trans hi))
  have h3 := (hK (fun j => r j x) w).2
  calc _ ≤ (∏ j, (1 + ‖w - r j x‖)) * (m * D) ^ i *
        Real.exp (potential κ (∏ j, (X - C (r j x))) w) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (potential κ (∏ j, (X - C (r j x))) w) * (∏ j, (1 + ‖w - r j x‖)) *
        (m * D) ^ i := by ring
    _ ≤ max 1 K ^ i * (m * D) ^ i := by
        gcongr
        exact h3.trans ((le_max_right 1 K).trans
          (le_self_pow₀ (le_max_left 1 K) (Nat.one_le_iff_ne_zero.1 h1)))
    _ = (max 1 K * m * D) ^ i := by rw [← mul_pow, mul_assoc]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {m : ℕ} {a : Fin m → V → ℂ}

/-- The potentials of the polynomials with the zeros `a i b`, as a function on the product of the
base and the plane. -/
def familyPotential (κ : ℝ) (a : Fin m → V → ℂ) (p : V × ℂ) : ℝ :=
  potential κ (∏ i, (X - C (a i p.1))) p.2

theorem contDiff_familyPotential (hκ : 0 < κ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContDiff ℝ ∞ (familyPotential κ a) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_potential hκ (fun _ => monic_prod_X_sub_C _ _)
    (m := m) (fun _ => by simp) (fun _ => (contDiff_coeff_prod
      (fun i => (ha i).comp contDiff_fst) _ _).contDiffAt) contDiff_snd.contDiffAt

/-- The potential at a point in terms of translated zeros. -/
theorem potential_prod_eq (hκ : 0 < κ) (a : Fin m → ℂ) (z : ℂ) :
    potential κ (∏ i, (X - C (a i))) z = potential κ (∏ i, (X - C (a i - z))) 0 := by
  have h := potential_comp_X_add_C hκ (monic_prod_X_sub_C a Finset.univ) z 0
  rw [zero_add] at h
  rw [← h, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

/-- The derivatives of a linear map. -/
private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [← norm_iteratedFDeriv_fderiv, funext fun x => L.fderiv (x := x)]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
    exact norm_nonneg L

/-- The derivatives of the zeros in terms of the point. -/
private theorem norm_iteratedFDeriv_sub_snd_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f) {b : V} {j : ℕ} (hj : 1 ≤ j)
    (h : ‖iteratedFDeriv ℝ j f b‖ ≤ 1) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (fun p : V × ℂ => f p.1 - p.2) (b, z)‖ ≤ 2 ^ j := by
  have h2 : ‖iteratedFDeriv ℝ j (f ∘ ContinuousLinearMap.fst ℝ V ℂ) (b, z)‖ ≤ 1 := by
    rw [(ContinuousLinearMap.fst ℝ V ℂ).iteratedFDeriv_comp_right hf (b, z) (mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    exact mul_le_one₀ h (by positivity)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  have h3 : ‖iteratedFDeriv ℝ j (ContinuousLinearMap.snd ℝ V ℂ) (b, z)‖ ≤ 1 :=
    (norm_iteratedFDeriv_clm_le (.snd ℝ V ℂ) _ hj).trans (ContinuousLinearMap.norm_snd_le _ _ _)
  have h4 : iteratedFDeriv ℝ j (fun p : V × ℂ => f p.1 - p.2) (b, z) =
      iteratedFDeriv ℝ j (f ∘ ContinuousLinearMap.fst ℝ V ℂ) (b, z) -
        iteratedFDeriv ℝ j (ContinuousLinearMap.snd ℝ V ℂ) (b, z) :=
    iteratedFDeriv_sub_apply
      (contDiff_infty.1 (hf.comp (ContinuousLinearMap.fst ℝ V ℂ).contDiff) j).contDiffAt
      (ContinuousLinearMap.snd ℝ V ℂ).contDiff.contDiffAt
  rw [h4]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans ?_)
  rw [one_add_one_eq_two]
  exact le_self_pow₀ one_le_two (Nat.one_le_iff_ne_zero.1 hj)

/-- **The derivatives of the potentials** of a family of polynomials. -/
theorem exists_norm_iteratedFDeriv_familyPotential_le.{u} (hκ : 0 < κ) (m : ℕ) {n : ℕ}
    (hn : n ≠ 0) : ∃ A : ℝ, ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {a : Fin m → V → ℂ} {b : V}, (∀ i, ContDiff ℝ ∞ (a i)) →
        (∀ i j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (a i) b‖ ≤ 1) → ∀ z,
          ‖iteratedFDeriv ℝ n (familyPotential κ a) (b, z)‖ ≤ A := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_potential_prod_le.{u} hκ m hn
  refine ⟨A * 2 ^ n, fun {V _ _ a b} ha hD z => ?_⟩
  rw [(funext fun p => potential_prod_eq hκ (fun i => a i p.1) p.2 :
    familyPotential κ a = fun p => potential κ (∏ i, (X - C (a i p.1 - p.2))) 0)]
  exact hA (E := V × ℂ) (r := fun i p => a i p.1 - p.2) (x := (b, z)) (D := 2)
    (fun i => ((ha i).comp contDiff_fst).sub contDiff_snd) zero_le_two
    (fun i j hj hjn => norm_iteratedFDeriv_sub_snd_le (ha i) hj (hD i j hj hjn) z) 0

end SeibergWitten.VortexEnd
