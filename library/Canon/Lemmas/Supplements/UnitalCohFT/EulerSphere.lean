import Canon.Lemmas.FurtherTheory.UnitalCohFT.EulerRecursion
import Canon.Lemmas.Supplements.UnitalCohFT.EulerDefect

/-!
# The defect of homogeneity on the sphere with three points

Let the `R`-matrix of a semisimple theory satisfy the recursion of an Euler field.  Then the pairing
has its weight, and the defect of homogeneity vanishes on `M(0, 3)`.

## Main results

* `Supplements.CohFT.pairing_operator_add_of_recursion`: the weight of the pairing.
* `Supplements.CohFT.invCoeff_recursion_of_recursion`: the recursion for the inverse series.
* `Supplements.CohFT.eulerDefect_zero_three`: the defect on `M(0, 3)`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon FurtherTheory.CohFT

noncomputable section

namespace Supplements.CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} {R : RMatrix F.pairing} {μ : Module.End ℂ V}
  {δ : ℂ} {r : V}

section Recursion

variable (hR : ∀ (k : ℕ) (x : V), F.mul r (PowerSeries.coeff (k + 1) R.series x) -
      PowerSeries.coeff (k + 1) R.series (F.mul r x) +
    (μ (PowerSeries.coeff k R.series x) +
      ((k : ℂ) - δ / 2) • PowerSeries.coeff k R.series x) = 0)

include hR

/-- The first step of the recursion. -/
theorem apply_of_recursion (x : V) :
    μ x = (δ / 2) • x + (F.mul r (R.invCoeff 1 x) - R.invCoeff 1 (F.mul r x)) := by
  have h := hR 0 x
  rw [coeff_zero_series, zero_add, Module.End.one_apply] at h
  have hm : ∀ y, F.mul r (-y) = -F.mul r y := fun y => by
    have := map_neg (mulRight F r) y
    rw [mulRight_apply, mulRight_apply] at this
    rwa [FurtherTheory.CohFT.mul_comm' F.isDeligneMumford,
      FurtherTheory.CohFT.mul_comm' F.isDeligneMumford F r]
  rw [invCoeff_one, LinearMap.neg_apply, LinearMap.neg_apply, hm]
  push_cast at h
  linear_combination (norm := module) h

/-- **The pairing has weight `δ`** if the recursion holds. -/
theorem pairing_operator_add_of_recursion (x y : V) :
    F.pairing (μ x) y + F.pairing x (μ y) = δ * F.pairing x y := by
  have hM := F.isDeligneMumford
  have h1 : ∀ x y, F.pairing (R.invCoeff 1 x) y = F.pairing x (R.invCoeff 1 y) := fun x y => by
    have h := R.symplectic 1 x y
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      if_neg one_ne_zero] at h
    simp only [zero_add, coeff_zero_series, Module.End.one_apply, pow_one, pow_zero] at h
    rw [invCoeff_one, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg,
      LinearMap.neg_apply]
    linear_combination -h
  have h2 : ∀ x y, F.pairing (F.mul r x) y = F.pairing x (F.mul r y) := fun x y => by
    rw [pairing_mul_right_comm hM, F.pairing_isSymm.eq]
  rw [apply_of_recursion hR x, apply_of_recursion hR y]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h1, h2]
  ring

/-- **The recursion for `S = R⁻¹`**: `k S_k + [r, S_{k+1}] - S_k (μ - δ/2) = 0`. -/
theorem invCoeff_recursion_of_recursion (k : ℕ) (v : V) :
    (k : ℂ) • R.invCoeff k v + F.mul r (R.invCoeff (k + 1) v) -
        R.invCoeff (k + 1) (F.mul r v) - R.invCoeff k (μ v) + (δ / 2) • R.invCoeff k v = 0 := by
  have hM := F.isDeligneMumford
  let L : Module.End ℂ V := mulRight F r
  have hL : ∀ x, L x = F.mul r x := fun x => FurtherTheory.CohFT.mul_comm' hM F x r
  let E : ℕ → Module.End ℂ V := fun k => PowerSeries.coeff k R.series
  let S : ℕ → Module.End ℂ V := R.invCoeff
  let X : ℕ → Module.End ℂ V := fun k =>
    (k : ℂ) • S k + L * S (k + 1) - S (k + 1) * L - S k * μ + (δ / 2) • S k
  suffices hX : ∀ k, X k = 0 from by
    have := LinearMap.congr_fun (hX k) v
    simpa [X, S, hL] using this
  -- the claim times `E` telescopes
  have hstep : ∀ p q, X p * E q = (S p * L * E (q + 1) - S (p + 1) * L * E q) +
      (L * (S (p + 1) * E q) - S p * E (q + 1) * L) + ((p + q : ℕ) : ℂ) • (S p * E q) := by
    intro p q
    have hm : μ * E q = E (q + 1) * L - L * E (q + 1) - ((q : ℂ) - δ / 2) • E q :=
      LinearMap.ext fun x => by
        have h := hR q x
        simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hL, E]
        linear_combination (norm := module) h
    simp only [X, add_mul, sub_mul, mul_assoc, hm, mul_sub, mul_smul_comm,
      smul_mul_assoc, Nat.cast_add, add_smul, sub_smul]
    abel
  have hSE : ∀ k, ∑ p ∈ antidiagonal k, S p.1 * E p.2 = if k = 0 then 1 else 0 :=
    sum_invCoeff_mul_coeff R
  have hsum : ∀ k, ∑ p ∈ antidiagonal k, X p.1 * E p.2 = 0 := by
    intro k
    have hS0 : S 0 = 1 := invCoeff_zero R
    have hE0 : E 0 = 1 := coeff_zero_series R
    have hk1 := hSE (k + 1)
    have hk2 := hSE (k + 1)
    rw [Finset.Nat.sum_antidiagonal_succ, if_neg (Nat.succ_ne_zero k), hS0, one_mul] at hk1
    rw [Finset.Nat.sum_antidiagonal_succ', if_neg (Nat.succ_ne_zero k), hE0, mul_one] at hk2
    have ha : ∑ p ∈ antidiagonal k, S p.1 * L * E (p.2 + 1) -
        ∑ p ∈ antidiagonal k, S (p.1 + 1) * L * E p.2 = S (k + 1) * L * -1 + L * E (k + 1) := by
      have h1 := Finset.Nat.sum_antidiagonal_succ (n := k) (f := fun p => S p.1 * L * E p.2)
      have h2 := Finset.Nat.sum_antidiagonal_succ' (n := k) (f := fun p => S p.1 * L * E p.2)
      simp only [hS0, hE0, one_mul, mul_one] at h1 h2
      rw [mul_neg, mul_one]
      linear_combination (norm := abel) h1 - h2
    have hb : ∑ p ∈ antidiagonal k, L * (S (p.1 + 1) * E p.2) -
        ∑ p ∈ antidiagonal k, S p.1 * E (p.2 + 1) * L = S (k + 1) * L - L * E (k + 1) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, eq_neg_of_add_eq_zero_right hk1,
        eq_neg_of_add_eq_zero_right hk2]
      simp [sub_eq_add_neg, add_comm]
    have hc : ∑ p ∈ antidiagonal k, ((p.1 + p.2 : ℕ) : ℂ) • (S p.1 * E p.2) = 0 := by
      rw [Finset.sum_congr rfl fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp],
        ← Finset.smul_sum, hSE]
      split_ifs with h <;> simp [h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha, hb, hc]
    rw [mul_neg, mul_one]
    abel
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := hsum k
    rw [Finset.sum_eq_single (k, 0)] at h
    · simpa [E, coeff_zero_series] using h
    · rintro ⟨p, q⟩ hp hne
      have hpq : p + q = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have : q ≠ 0 := fun h => hne (by subst h; simp at hpq; simp [hpq])
      rw [ih p (by omega), zero_mul]
    · exact fun hn => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero k)) hn

end Recursion

/-- The number of the defect on `M(0, 3)`. -/
theorem integral_eulerDefect (hw : ∀ x y, F.pairing (μ x) y + F.pairing x (μ y) =
      δ * F.pairing x y) (u w x : V) :
    M.integral 0 3 (eulerDefect F μ δ r 0 3 ![u, w, x]) =
      M.integral 0 4 (F.omega 0 4 ![u, w, x, r]) +
        F.pairing (μ (F.mul u w) - F.mul (μ u) w - F.mul u (μ w)) x := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have : Nonempty (M.space 0 3) := Hx.pathConnectedSpace_zero_three.nonempty
  have hβ := isForgetMap_forgetPush hM (by norm_num : 2 < 2 * 0 + 3) (F.omega 0 4 ![u, w, x, r]) 1
  have e : Fin.snoc (α := fun _ => V) ![u, w, x] r = ![u, w, x, r] :=
    funext fun i => by fin_cases i <;> rfl
  have e0 : Function.update ![u, w, x] 0 (μ u) = ![μ u, w, x] :=
    funext fun i => by fin_cases i <;> simp
  have e1 : Function.update ![u, w, x] 1 (μ w) = ![u, μ w, x] :=
    funext fun i => by fin_cases i <;> simp
  have e2 : Function.update ![u, w, x] 2 (μ x) = ![u, w, μ x] :=
    funext fun i => by fin_cases i <;> simp
  rw [map_one, mul_one, mul_one] at hβ
  rw [eulerDefect_apply]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, e, e0, e1, e2, omega_three_eq hM, halfDegree_smul_one]
  simp only [map_add, map_sub, map_smul, map_zero, hβ, Hx.toIntegralFacts.integral_one, smul_eq_mul,
    mul_one, LinearMap.sub_apply]
  push_cast
  linear_combination -hw (F.mul u w) x

variable {Θ : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))

include hΘ hΩ

/-- The defect on `M(0, 3)` at idempotents of which the first is unlike the others. -/
theorem eulerDefect_zero_three_of_ne (f : Frame F)
    (hw : ∀ x y, F.pairing (μ x) y + F.pairing x (μ y) = δ * F.pairing x y)
    (h1 : ∀ x, μ x = (δ / 2) • x + (F.mul r (R.invCoeff 1 x) - R.invCoeff 1 (F.mul r x)))
    {a b c : Fin f.rank} (ha : a ≠ c) (hb : b ≠ c) :
    eulerDefect F μ δ r 0 3 ![f.basis c, f.basis a, f.basis b] = 0 := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
  have := Hx.subsingleton_zero_three
  set I : V →ₗ[ℂ] ℂ := (M.integral 0 4).comp
    ((F.omega 0 4).toLinearMap ![f.basis c, f.basis a, f.basis b, 0] (Fin.last 3)) with hI
  have hIv : ∀ y, I y = M.integral 0 4 (F.omega 0 4 ![f.basis c, f.basis a, f.basis b, y]) :=
    fun y => by
      rw [hI, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
      congr 2
      funext i; fin_cases i <;> simp [Function.update]
  have hIc : ∀ p, p ≠ c → I (f.basis p) = if b = a ∧ p = a then
      f.theta a * f.coord (R.invCoeff 1 (f.basis c)) a else 0 := fun p hp => by
    have e : ![f.basis c, f.basis a, f.basis b, f.basis p] =
        fun l => f.basis (![c, a, b, p] l) := funext fun l => by fin_cases l <;> rfl
    rw [hIv, e, integral_four_eq hΘ hΩ hM f ![c, a, b, p] (fun l hl => by
      fin_cases l <;> simp_all)]
    exact if_congr Iff.rfl rfl rfl
  have hI1 : I F.unit = 0 := by
    rw [hIv, omega_four_unit hM, Hx.toIntegralFacts.eq_zero (by norm_num)
      (isPureDegree_smul_one _) (by norm_num)]
  have hIr : I r = if b = a then (f.coord r a - f.coord r c) *
      (f.theta a * f.coord (R.invCoeff 1 (f.basis c)) a) else 0 := by
    have e : I r - f.coord r c * I F.unit = ∑ p, (f.coord r p - f.coord r c) * I (f.basis p) := by
      rw [f.map_eq_sum_coord I r, f.map_eq_sum_coord I F.unit, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [f.coord_unit]; ring
    rw [hI1, mul_zero, sub_zero] at e
    rw [e, Fintype.sum_eq_single a fun p hp => ?_, hIc a ha]
    · split_ifs with h h' h' <;> simp_all
    · by_cases hpc : p = c
      · rw [hpc, sub_self, zero_mul]
      · rw [hIc p hpc, if_neg fun h => hp h.2, mul_zero]
  have h0 : F.mul (f.basis c) (f.basis a) = 0 := f.coord.injective (funext fun p => by
    simp only [coord_mul, Pi.mul_apply, Frame.coord_basis, map_zero, Pi.zero_apply]
    split_ifs with h1 h2 <;> simp_all)
  have hrc : F.mul r (f.basis c) = f.coord r c • f.basis c := f.coord.injective (funext fun p => by
    simp only [coord_mul, Pi.mul_apply, Frame.coord_basis, map_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with h1 <;> simp_all)
  have hT := integral_eulerDefect (r := r) hw (f.basis c) (f.basis a) (f.basis b)
  have hz : M.integral 0 3 (eulerDefect F μ δ r 0 3 ![f.basis c, f.basis a, f.basis b]) = 0 := by
    rw [hT, ← hIv, hIr, h0, map_zero, zero_sub, map_sub, map_neg, LinearMap.sub_apply,
      LinearMap.neg_apply, pairing_basis, pairing_basis, coord_mul, coord_mul, h1, hrc]
    simp only [map_add, map_sub, map_smul, coord_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Frame.coord_basis, if_neg hb]
    by_cases hab : b = a
    · subst hab
      simp
      ring
    · simp [hab]
  have he := eq_valueAt_smul_one pt
    (eulerDefect F μ δ r 0 3 ![f.basis c, f.basis a, f.basis b])
  rw [he, map_smul, Hx.toIntegralFacts.integral_one, smul_eq_mul, mul_one] at hz
  rw [he, hz, zero_smul]

omit hΘ hΩ in
/-- A class on `M(0, 3)` is zero if its number is. -/
theorem eq_zero_of_integral_zero_three (hM : M.IsDeligneMumford)
    {x : ComplexCohomology (M.space 0 3)} (h : M.integral 0 3 x = 0) : x = 0 := by
  have Hx := intersectionFacts_of_isDeligneMumford hM
  obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
  have := Hx.subsingleton_zero_three
  rw [eq_valueAt_smul_one pt x] at h ⊢
  rw [map_smul, Hx.toIntegralFacts.integral_one, smul_eq_mul, mul_one] at h
  rw [h, zero_smul]

/-- **The defect vanishes on `M(0, 3)`**. -/
theorem eulerDefect_zero_three (f : Frame F)
    (hw : ∀ x y, F.pairing (μ x) y + F.pairing x (μ y) = δ * F.pairing x y)
    (h1 : ∀ x, μ x = (δ / 2) • x + (F.mul r (R.invCoeff 1 x) - R.invCoeff 1 (F.mul r x)))
    (hμ : μ F.unit = 0) : eulerDefect F μ δ r 0 3 = 0 := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
  have := Hx.subsingleton_zero_three
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) v,
      eulerDefect F μ δ r 0 3 (v ∘ σ) = eulerDefect F μ δ r 0 3 v := fun σ v => by
    rw [← (isVariation_eulerDefect F r hw).relabel 0 3 (by norm_num) σ v,
      eq_valueAt_smul_one pt (eulerDefect F μ δ r 0 3 v), map_smul, map_one]
  have hne : ∀ c : Fin 3 → Fin f.rank, ¬(c 0 = c 1 ∧ c 0 = c 2) →
      eulerDefect F μ δ r 0 3 (fun i => f.basis (c i)) = 0 := by
    intro c hc
    obtain ⟨σ, h₁, h₂⟩ : ∃ σ : Equiv.Perm (Fin 3), c (σ 1) ≠ c (σ 0) ∧ c (σ 2) ≠ c (σ 0) := by
      by_cases h01 : c 0 = c 1
      · exact ⟨Equiv.swap 0 2, fun h => hc ⟨h01, h01.trans h⟩, fun h => hc ⟨h01, h⟩⟩
      · by_cases h02 : c 0 = c 2
        · exact ⟨Equiv.swap 0 1, h01, fun h => h01 (h02.trans h)⟩
        · exact ⟨1, Ne.symm h01, Ne.symm h02⟩
    rw [← hperm σ]
    have e : (fun i => f.basis (c i)) ∘ σ =
        ![f.basis (c (σ 0)), f.basis (c (σ 1)), f.basis (c (σ 2))] :=
      funext fun i => by fin_cases i <;> rfl
    rw [e]
    exact eulerDefect_zero_three_of_ne hΘ hΩ f hw h1 h₁ h₂
  refine Module.Basis.ext_multilinear (fun _ => f.basis) fun c => ?_
  by_cases hc : c 0 = c 1 ∧ c 0 = c 2
  swap
  · exact hne c hc
  obtain ⟨hc₁, hc₂⟩ := hc
  set a := c 0 with ha
  have e : (fun i => f.basis (c i)) = ![f.basis a, f.basis a, f.basis a] :=
    funext fun i => by fin_cases i <;> simp [ha, ← hc₁, ← hc₂]
  -- the number with a unit in the last place is the sum over the idempotents
  let J : V →ₗ[ℂ] ℂ := (M.integral 0 3).comp
    ((eulerDefect F μ δ r 0 3).toLinearMap ![f.basis a, f.basis a, 0] (Fin.last 2))
  have hJ : ∀ y, J y = M.integral 0 3 (eulerDefect F μ δ r 0 3 ![f.basis a, f.basis a, y]) :=
    fun y => by
      rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
      congr 2
      funext i; fin_cases i <;> simp [Function.update]
  have hJ₁ : J F.unit = 0 := by
    have e₁ : ![f.basis a, f.basis a, F.unit, r] =
        ![f.basis a, f.basis a, r, F.unit] ∘ Equiv.swap 2 3 :=
      funext fun i => by fin_cases i <;> rfl
    have h₁ : ∀ x y, F.pairing (F.mul x y) F.unit = F.pairing x y := fun x y => by
      rw [pairing_mul_right_comm hM, mul_unit hM]
    have h₂ := hw (F.mul (f.basis a) (f.basis a)) F.unit
    rw [hJ, integral_eulerDefect hw, e₁, ← F.omega_relabel (by norm_num), omega_four_unit hM,
      map_smul, map_one, Hx.toIntegralFacts.eq_zero (by norm_num) (isPureDegree_smul_one _)
        (by norm_num), map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h₁, h₁]
    rw [hμ, map_zero, add_zero, h₁] at h₂
    rw [h₂, ← hw (f.basis a) (f.basis a)]
    ring
  rw [f.map_eq_sum_coord J, Fintype.sum_eq_single a fun d hd => ?_, f.coord_unit, one_mul,
    hJ] at hJ₁
  · rw [e]
    exact eq_zero_of_integral_zero_three hM hJ₁
  · have h := hne ![a, a, d] fun h => hd h.2.symm
    have e' : (fun i => f.basis (![a, a, d] i)) = ![f.basis a, f.basis a, f.basis d] :=
      funext fun i => by fin_cases i <;> rfl
    rw [hJ, ← e', h, map_zero, mul_zero]

end Supplements.CohFT
