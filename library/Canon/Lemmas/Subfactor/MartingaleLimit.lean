import Canon.Lemmas.Subfactor.CommutantTrace

/-!
# Bounded martingales in standard form

Let `M` act in standard form with the cyclic trace vector `Ω`, let `A 0 ⊆ A 1 ⊆ …` be von Neumann
subalgebras of `M` and `F i` the expectation of `M` onto `A i` that preserves the vector
functional of `Ω`. A bounded sequence `x i ∈ A i` with `x i = F i (x (i + 1))` converges in the
norm `y ↦ ‖y Ω‖` to an element `y` of `M` with `F i y = x i`
(`TracialVector.exists_mem_tendsto_norm_sub_apply_of_martingale`).
-/

open scoped InnerProductSpace

open Subfactor

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra K} {Ω : K}

/-- For a balanced vector `Ω` of `P` and `m`, `z` in `P`: `‖z (m Ω)‖ ≤ ‖m‖ * ‖z Ω‖`. -/
theorem IsBalanced.norm_apply_apply_le {P : VonNeumannAlgebra K} (hbal : IsBalanced P Ω)
    {m z : K →L[ℂ] K} (hm : m ∈ P) (hz : z ∈ P) : ‖z (m Ω)‖ ≤ ‖m‖ * ‖z Ω‖ := by
  have h1 : z (m Ω) = star (star m * star z) Ω := by
    rw [star_mul, star_star, star_star, mul_apply_eq_comp]
  have h2 : ‖star (star m * star z) Ω‖ = ‖(star m * star z) Ω‖ :=
    hbal _ (mul_mem (star_mem hm) (star_mem hz))
  rw [h1, h2, mul_apply_eq_comp]
  calc ‖star m (star z Ω)‖ ≤ ‖star m‖ * ‖star z Ω‖ := (star m).le_opNorm _
    _ = ‖m‖ * ‖z Ω‖ := by rw [hbal z hz, norm_star m]

/-- An expectation `E` of `M` onto `N` that preserves the vector functional of `Ω` satisfies
`⟪a Ω, E z Ω⟫ = ⟪a Ω, z Ω⟫` for `a` in `N` and `z` in `M`. -/
theorem inner_apply_map_apply_of_isExpectation {N : VonNeumannAlgebra K}
    {E : (K →L[ℂ] K) → (K →L[ℂ] K)} (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {a z : K →L[ℂ] K} (ha : a ∈ N) (hz : z ∈ M) :
    ⟪a Ω, E z Ω⟫_ℂ = ⟪a Ω, z Ω⟫_ℂ := by
  have h1 : ∀ w : K →L[ℂ] K, ⟪a Ω, w Ω⟫_ℂ = ⟪Ω, (star a * w) Ω⟫_ℂ := fun w => by
    rw [mul_apply_eq_comp, ← inner_star_apply (star a), star_star]
  rw [h1, h1, ← hE.map_mul_left (star_mem ha) hz, hEΩ _ (mul_mem (hE.le (star_mem ha)) hz)]

/-- **Convergence of bounded martingales.** Let `Ω` be a cyclic trace vector of `M`, let
`A 0 ⊆ A 1 ⊆ …` be von Neumann subalgebras of `M` and `F i` the expectation of `M` onto `A i`
that preserves the vector functional of `Ω`. If `x i ∈ A i` is a bounded sequence with
`x i = F i (x (i + 1))` for every `i`, then there is `y` in `M` with `F i y = x i` for every `i`,
and `x i` converges to `y` in the norm `z ↦ ‖z Ω‖`. -/
theorem exists_mem_tendsto_norm_sub_apply_of_martingale (hcyc : IsCyclic M Ω)
    (htr : IsTracial M Ω) {A : ℕ → VonNeumannAlgebra K}
    {F : ℕ → (K →L[ℂ] K) → (K →L[ℂ] K)} (hA : Monotone A)
    (hF : ∀ i, IsExpectation (A i) M (F i))
    (hFΩ : ∀ i, ∀ x ∈ M, ⟪Ω, F i x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ)
    {x : ℕ → K →L[ℂ] K} {C : ℝ} (hxA : ∀ i, x i ∈ A i) (hC : ∀ i, ‖x i‖ ≤ C)
    (hx : ∀ i, x i = F i (x (i + 1))) :
    ∃ y ∈ M, (∀ i, F i y = x i) ∧
      Filter.Tendsto (fun i => ‖(x i - y) Ω‖) Filter.atTop (nhds 0) := by
  have hxM : ∀ i, x i ∈ M := fun i => (hF i).le (hxA i)
  -- the martingale property against the vectors `a Ω`, `a ∈ A i`
  have hle : ∀ i j, i ≤ j → ∀ a ∈ A i, ⟪a Ω, x j Ω⟫_ℂ = ⟪a Ω, x i Ω⟫_ℂ := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro a _; rfl
    | succ j hij ih =>
      intro a ha
      rw [← ih a ha, hx j,
        inner_apply_map_apply_of_isExpectation (hF j) (hFΩ j) (hA hij ha) (hxM (j + 1))]
  set ξ : ℕ → K := fun i => x i Ω with hξ
  -- Pythagoras
  have hpyth : ∀ i j, i ≤ j → ‖ξ j‖ ^ 2 = ‖ξ i‖ ^ 2 + ‖ξ j - ξ i‖ ^ 2 := by
    intro i j hij
    have h0 : ⟪ξ i, ξ j - ξ i⟫_ℂ = 0 := by
      rw [inner_sub_right, hle i j hij (x i) (hxA i), sub_self]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (ξ i) (ξ j - ξ i) h0
    rw [add_sub_cancel] at h1
    rw [sq, sq, sq]
    exact h1
  have hΩC : ∀ i, ‖ξ i‖ ≤ C * ‖Ω‖ := fun i =>
    ((x i).le_opNorm Ω).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg Ω))
  set s : ℕ → ℝ := fun i => ‖ξ i‖ ^ 2 with hs
  have hmono : Monotone s := fun i j hij => by
    have := hpyth i j hij
    have h2 : 0 ≤ ‖ξ j - ξ i‖ ^ 2 := sq_nonneg _
    show ‖ξ i‖ ^ 2 ≤ ‖ξ j‖ ^ 2
    linarith
  have hbdd : BddAbove (Set.range s) :=
    ⟨(C * ‖Ω‖) ^ 2, by
      rintro _ ⟨i, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hΩC i) 2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L : ℝ := ⨆ i, s i with hL
  have hsL : ∀ i, s i ≤ L := fun i => le_ciSup hbdd i
  have hdist : ∀ i j, i ≤ j → dist (ξ j) (ξ i) ≤ Real.sqrt (L - s i) := by
    intro i j hij
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    have := hpyth i j hij
    have := hsL j
    show ‖ξ j - ξ i‖ ^ 2 ≤ L - ‖ξ i‖ ^ 2
    have h3 : s j = ‖ξ j‖ ^ 2 := rfl
    linarith
  have hcau : CauchySeq ξ := by
    refine cauchySeq_of_le_tendsto_0 (fun i => 2 * Real.sqrt (L - s i)) ?_ ?_
    · intro n m k hkn hkm
      have h1 := hdist k n hkn
      have h2 := hdist k m hkm
      rw [dist_comm] at h2
      have := dist_triangle (ξ n) (ξ k) (ξ m)
      linarith
    · have h1 : Filter.Tendsto (fun i => L - s i) Filter.atTop (nhds 0) := by
        simpa using hlim.const_sub L
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      simpa using h2.const_mul 2
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit is a bounded vector
  have hbal := htr.isBalanced
  have hηb : IsBoundedVector M Ω η := by
    refine ⟨C, fun z hz => ?_⟩
    have h1 : Filter.Tendsto (fun i => ‖z (ξ i)‖) Filter.atTop (nhds ‖z η‖) :=
      ((z.continuous.tendsto η).comp hη).norm
    refine le_of_tendsto h1 (Filter.Eventually.of_forall fun i => ?_)
    exact (hbal.norm_apply_apply_le (hxM i) hz).trans
      (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))
  obtain ⟨y, hyM, hyΩ⟩ := hηb.exists_mem_apply_eq hcyc hbal
  refine ⟨y, hyM, fun i => ?_, ?_⟩
  · -- `F i y - x i` lies in `A i` and kills `Ω`
    have hdA : F i y - x i ∈ A i := sub_mem ((hF i).map_mem hyM) (hxA i)
    have hinner : ∀ a ∈ A i, ⟪a Ω, η⟫_ℂ = ⟪a Ω, x i Ω⟫_ℂ := by
      intro a ha
      have h1 : Filter.Tendsto (fun j => ⟪a Ω, ξ j⟫_ℂ) Filter.atTop (nhds ⟪a Ω, η⟫_ℂ) :=
        (Filter.Tendsto.inner tendsto_const_nhds hη)
      have h2 : Filter.Tendsto (fun j => ⟪a Ω, ξ j⟫_ℂ) Filter.atTop (nhds ⟪a Ω, x i Ω⟫_ℂ) :=
        tendsto_atTop_of_eventually_const (i₀ := i) fun j hj => hle i j hj a ha
      exact tendsto_nhds_unique h1 h2
    have hd : ⟪(F i y - x i) Ω, F i y Ω⟫_ℂ = ⟪(F i y - x i) Ω, x i Ω⟫_ℂ := by
      rw [inner_apply_map_apply_of_isExpectation (hF i) (hFΩ i) hdA hyM, hyΩ, hinner _ hdA]
    have h0 : ⟪(F i y - x i) Ω, (F i y - x i) Ω⟫_ℂ = 0 := by
      have e : (F i y - x i) Ω = F i y Ω - x i Ω := sub_apply _ _ _
      rw [show ⟪(F i y - x i) Ω, (F i y - x i) Ω⟫_ℂ =
        ⟪(F i y - x i) Ω, F i y Ω - x i Ω⟫_ℂ by rw [← e], inner_sub_right, hd, sub_self]
    have h1 : (F i y - x i) Ω = 0 := inner_self_eq_zero.mp h0
    have h2 := hcyc.eq_zero_of_mem_of_apply_eq_zero htr ((hF i).le hdA) h1
    exact sub_eq_zero.mp h2
  · have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hη
    refine h1.congr fun i => ?_
    rw [sub_apply, hyΩ]

end TracialVector
