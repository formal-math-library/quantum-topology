/-
Forms with one pole on the sphere in a coordinate bent to second order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereForms

/-!
# The bent coordinate of the sphere

In the coordinate `ξ = z / (1 + z²)`, where `z = ξ + ξ³ + 2 ξ⁵ + ⋯`, the expansions of the exact
forms with one pole are given to low order.
-/

noncomputable section

open BordismB HahnSeries LaurentSeries Filter Polynomial
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.SphereDifferentials

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace sphereChartedSpace

/-- The identity change of coordinate. -/
theorem isChange_refl : IsChange (OpenPartialHomeomorph.refl ℂ) where
  zero_mem := Set.mem_univ _
  map_zero := rfl
  differentiableOn := differentiable_id.differentiableOn
  differentiableOn_symm := differentiable_id.differentiableOn

/-- `z ↦ z / (1 + z²)`. -/
def bend (z : ℂ) : ℂ :=
  z / (1 + z ^ 2)

/-- The derivative of `z / (1 + z²)`. -/
theorem hasDerivAt_bend {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) :
    HasDerivAt bend ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
  refine ((hasDerivAt_id' z).div ((hasDerivAt_pow 2 z).const_add 1) hz).congr_deriv ?_
  push_cast
  ring

/-- The derivative of `z / (1 + z²)` at `0` is one. -/
theorem hasStrictDerivAt_bend : HasStrictDerivAt bend 1 0 := by
  have h : HasStrictDerivAt bend ((1 * (1 + (0 : ℂ) ^ 2) - 0 * (0 + 2 * 0 ^ (2 - 1) * 1)) /
      (1 + (0 : ℂ) ^ 2) ^ 2) 0 :=
    (hasStrictDerivAt_id (0 : ℂ)).div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasStrictDerivAt_id (0 : ℂ)).pow 2))
      (by simp)
  simpa using h

/-- The change of coordinate `ξ = z / (1 + z²)` near `0`. -/
def bendChange : OpenPartialHomeomorph ℂ ℂ :=
  (((hasStrictDerivAt_bend.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
      bend)).restrOpen
    {z : ℂ | 1 + z ^ 2 ≠ 0 ∧ 1 - z ^ 2 ≠ 0}
    ((isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop)))

/-- The bent coordinate is the map `z / (1 + z²)`. -/
theorem bendChange_apply (z : ℂ) : bendChange z = bend z := rfl

/-- The bent coordinate is a change of the coordinate `z`. -/
theorem isChange_bend : IsChange bendChange where
  zero_mem := ⟨(hasStrictDerivAt_bend.hasStrictFDerivAt_equiv
    one_ne_zero).mem_toOpenPartialHomeomorph_source, by simp⟩
  map_zero := by simp [bendChange_apply, bend]
  differentiableOn := fun z hz => (hasDerivAt_bend hz.2.1).differentiableAt.differentiableWithinAt
  differentiableOn_symm := fun z hz => by
    have hm := bendChange.map_target hz
    exact (bendChange.hasDerivAt_symm hz (div_ne_zero hm.2.2 (pow_ne_zero 2 hm.2.1))
      (hasDerivAt_bend hm.2.1)).differentiableAt.differentiableWithinAt

/-- The `n`-th Taylor coefficient of a derivative is `n + 1` times the next one. -/
theorem coeff_deriv {H : ℂ → ℂ} {d e : LaurentSeries ℂ} (hd : d.IsExpansionAtZero (deriv H))
    (hd0 : d ∈ orderFrom ℂ 0) (he : e.IsExpansionAtZero H) (he0 : e ∈ orderFrom ℂ 0)
    (hH : AnalyticAt ℂ H 0) (n : ℕ) : d.coeff (n : ℤ) = (n + 1) * e.coeff (n + 1 : ℕ) := by
  have key : ∀ {F : ℂ → ℂ} {c : LaurentSeries ℂ}, c.IsExpansionAtZero F → c ∈ orderFrom ℂ 0 →
      AnalyticAt ℂ F 0 → ∀ k : ℕ, c.coeff (k : ℤ) = iteratedDeriv k F 0 / k.factorial := by
    intro F c hc hc0 hF k
    obtain ⟨A, hA, hFA, hco⟩ := hc.exists_eq_zpow_mul hc0
    have hAF : F =ᶠ[𝓝 0] A := by
      refine (hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hA.continuousAt).1 ?_
      filter_upwards [hFA] with x hx
      simpa using hx
    rw [show (k : ℤ) = 0 + k by simp, ← hco, ← TopologicalRecursion.taylorSeries_congr hAF]
    simp [TopologicalRecursion.taylorSeries]
  rw [key hd hd0 hH.deriv, key he he0 hH, ← iteratedDeriv_succ', Nat.factorial_succ]
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  push_cast
  field_simp

/-- The series of `z` in `ξ = z / (1 + z²)` and of its square and cube, to low order. -/
theorem exists_series_bend :
    ∃ e : LaurentSeries ℂ, e.IsExpansionAtZero bendChange.symm ∧ e ∈ orderFrom ℂ 1 ∧
      e.coeff 1 = 1 ∧ e.coeff 2 = 0 ∧ e.coeff 3 = 1 ∧ (e * e).coeff 1 = 0 ∧
      (e * e).coeff 2 = 1 ∧ (e * e * e).coeff 1 = 0 := by
  obtain ⟨e, he1, he, -⟩ := exists_isExpansionAtZero_coordinate isChange_bend.analyticAt_symm
    isChange_bend.symm_zero
  have ht : IsExpansionAtZero (single (1 : ℤ) (1 : ℂ)) fun s => s := by
    simpa using isExpansionAtZero_monomial 1 1
  have heq : e = single 1 1 + single 1 1 * (e * e) := by
    refine he.eq_series ((ht.add_series (ht.mul_series (he.mul_series he))).of_eventuallyEq ?_)
    have h0 : (0 : ℂ) ∈ bendChange.target :=
      isChange_bend.map_zero ▸ bendChange.map_source isChange_bend.zero_mem
    filter_upwards [nhdsWithin_le_nhds (bendChange.open_target.mem_nhds h0)] with s hs
    have hm := bendChange.map_target hs
    have hb : bend (bendChange.symm s) = s := bendChange.right_inv hs
    rw [bend, div_eq_iff hm.2.1] at hb
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination -hb
  have hee : e * e ∈ orderFrom ℂ 2 := mul_mem_orderFrom he1 he1
  have htt : single (1 : ℤ) (1 : ℂ) * (e * e) ∈ orderFrom ℂ 3 :=
    fun n hn => mul_mem_orderFrom (single_mem_orderFrom (m := (1 : ℤ)) (1 : ℂ)) hee n (by omega)
  have hc1 : e.coeff 1 = 1 := by
    rw [heq, HahnSeries.coeff_add, htt 1 (by norm_num)]; simp
  have hc2 : e.coeff 2 = 0 := by
    rw [heq, HahnSeries.coeff_add, htt 2 (by norm_num)]; simp
  -- `e - t` has order three
  have hr : e - single 1 1 ∈ orderFrom ℂ 3 := by
    rw [heq]
    simpa using htt
  have hsq : e * e = single 2 1 + ((e - single 1 1) * e + single 1 1 * (e - single 1 1)) := by
    rw [show (single 2 1 : LaurentSeries ℂ) = single 1 1 * single 1 1 by
      rw [single_mul_single]; norm_num]
    ring
  have hq : (e - single 1 1) * e + single 1 1 * (e - single 1 1) ∈ orderFrom ℂ 4 :=
    add_mem (fun n hn => mul_mem_orderFrom hr he1 n (by omega))
      fun n hn => mul_mem_orderFrom (single_mem_orderFrom (m := (1 : ℤ)) (1 : ℂ)) hr n (by omega)
  have hsq2 : (e * e).coeff 2 = 1 := by
    rw [hsq, HahnSeries.coeff_add, hq 2 (by norm_num)]; simp
  refine ⟨e, he, he1, hc1, hc2, ?_, hee 1 (by norm_num), hsq2,
    mul_mem_orderFrom hee he1 1 (by norm_num)⟩
  rw [heq, HahnSeries.coeff_add, show (3 : ℤ) = 2 + 1 by norm_num, HahnSeries.coeff_single_mul_add]
  simp [hsq2]

/-- The expansions of the differentials of order two, three and four in the bent coordinate. -/
theorem exists_forms_bend :
    ∃ (η : ℕ → CovectorField (ClosedOrientedManifold.sphere 2).carrier)
      (c : ℕ → LaurentSeries ℂ),
      (∀ m : ℕ, IsHolomorphicFormOn (η m) {origin}ᶜ ∧
        HasZeroPeriods surface (η m) {origin}ᶜ ⊥ ∧
        (∀ k : ℤ, k < 0 → (c m).coeff k = if k = -((m : ℤ) + 2) then 1 else 0) ∧
        ∃ f : ℂ → ℂ, (c m).IsExpansionAtZero f ∧
          ∀ y ∈ (coordinate bendChange).source \ {origin}, ∀ v : TangentSpace (𝓡 2) y,
            η m y v = f (coordinate bendChange y) *
              coordinateDifferential (coordinate bendChange) y v) ∧
      (c 0).coeff 0 = 1 ∧ (c 0).coeff 2 = 3 ∧ (c 1).coeff 1 = 1 ∧ (c 2).coeff 0 = 1 := by
  obtain ⟨e, he, he1, h1, h2, h3, s1, s2, t1⟩ := exists_series_bend
  let P : ℕ → ℂ[X] := fun n => ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 2 * j < n),
    Polynomial.C (n.choose j : ℂ) * X ^ (n - 2 * j)
  let R : ℕ → ℂ[X] := fun n => ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ 2 * j < n),
    Polynomial.C (n.choose j : ℂ) * X ^ (2 * j - n)
  have hPR : ∀ m, ∀ z ∈ bendChange.source, z ≠ 0 →
      ((bendChange z)⁻¹) ^ (m + 1) = (P (m + 1)).eval z⁻¹ + (R (m + 1)).eval z := by
    intro m z _ hz0
    have hb : (bendChange z)⁻¹ = z + z⁻¹ := by
      rw [bendChange_apply, bend, inv_div]
      field_simp
      ring
    rw [hb, add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1 + 1))
      (fun j => 2 * j < m + 1)]
    simp only [P, R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hexp : m + 1 - j = (m + 1 - 2 * j) + j := by omega
      rw [hexp, pow_add, mul_comm ((m + 1).choose j : ℂ)]
      have : z ^ j * (z⁻¹) ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
      linear_combination (z⁻¹ ^ (m + 1 - 2 * j) * ((m + 1).choose j : ℂ)) * this
    · simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hj
      have hexp : j = (2 * j - (m + 1)) + (m + 1 - j) := by omega
      nth_rewrite 1 [hexp]
      rw [pow_add, mul_comm ((m + 1).choose j : ℂ)]
      have : z ^ (m + 1 - j) * (z⁻¹) ^ (m + 1 - j) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
      linear_combination (z ^ (2 * j - (m + 1)) * ((m + 1).choose j : ℂ)) * this
  choose η d hd hd0 hη using fun m =>
    exists_form isChange_bend ⊥ (m := m) (hPR m)
  refine ⟨η, fun m => single (-((m : ℤ) + 2)) 1 + d m, hη, ?_⟩
  have hA : ∀ Q : ℂ[X], AnalyticAt ℂ (fun s => Q.eval (bendChange.symm s)) 0 := fun Q =>
    (Q.differentiable.analyticAt _).comp isChange_bend.analyticAt_symm
  have he0 : e ∈ orderFrom ℂ 0 := fun n hn => he1 n (by omega)
  have key : ∀ (m n : ℕ) (E : LaurentSeries ℂ), E ∈ orderFrom ℂ 0 →
      E.IsExpansionAtZero (fun s => (R (m + 1)).eval (bendChange.symm s)) →
      (single (-((m : ℤ) + 2)) 1 + d m).coeff (n : ℤ) =
        (n + 1) * E.coeff (n + 1 : ℕ) / (m + 1) := by
    intro m n E hE0 hE
    have hm : (((m : ℂ) + 1)⁻¹ • E).IsExpansionAtZero
        fun s => (R (m + 1)).eval (bendChange.symm s) / (m + 1) :=
      (hE.smul_series _).of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_inv_mul])
    have hm0 : ((m : ℂ) + 1)⁻¹ • E ∈ orderFrom ℂ 0 := fun k hk => by
      rw [HahnSeries.coeff_smul, hE0 k hk, smul_zero]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), zero_add,
      coeff_deriv (hd m) (hd0 m) hm hm0 ((hA _).div_const) n]
    simp [div_eq_inv_mul]
    ring
  have R1 : R 1 = X := by
    simp [R, Finset.sum_filter, Finset.sum_range_succ]
  have R2 : R 2 = 2 + X ^ 2 := by
    simp [R, Finset.sum_filter, Finset.sum_range_succ]
  have R3 : R 3 = 3 * X + X ^ 3 := by
    simp [R, Finset.sum_filter, Finset.sum_range_succ]
  have E2 : IsExpansionAtZero (single 0 2 + e * e)
      fun s => (R 2).eval (bendChange.symm s) := by
    refine ((isExpansionAtZero_monomial 0 2).add_series (he.mul_series he)).of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp [R2]; ring
  have E3 : ((3 : ℂ) • e + e * e * e).IsExpansionAtZero
      fun s => (R 3).eval (bendChange.symm s) := by
    refine ((he.smul_series 3).add_series
      ((he.mul_series he).mul_series he)).of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [R3]; ring
  have o1 : e ∈ orderFrom ℂ 0 := he0
  have o2 : single 0 2 + e * e ∈ orderFrom ℂ 0 :=
    add_mem (single_mem_orderFrom 2) (fun n hn => mul_mem_orderFrom he1 he1 n (by omega))
  have o3 : (3 : ℂ) • e + e * e * e ∈ orderFrom ℂ 0 :=
    add_mem (Submodule.smul_mem _ _ he0)
      (fun n hn => mul_mem_orderFrom (mul_mem_orderFrom he1 he1) he1 n (by omega))
  have hE1 : e.IsExpansionAtZero fun s => (R (0 + 1)).eval (bendChange.symm s) := by
    simpa [R1] using he
  have a0 := key 0 0 e o1 hE1
  have a2 := key 0 2 e o1 hE1
  have b1 := key 1 1 _ o2 E2
  have c0 := key 2 0 _ o3 E3
  refine ⟨by simpa [h1] using a0, by simpa [h3] using a2.trans (by norm_num [h3]), ?_, ?_⟩
  · exact_mod_cast b1.trans (by simp [s2])
  · exact_mod_cast c0.trans (by simp [h1, t1]; norm_num)

end FarTopology.ConformalBlocks.SphereDifferentials

end
