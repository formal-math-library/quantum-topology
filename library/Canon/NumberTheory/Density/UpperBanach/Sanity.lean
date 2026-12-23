import Canon.NumberTheory.Density.UpperBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Topology.Order.LiminfLimsup

open Filter Topology

namespace Set

/-- The translated cube `x + [0, N)^d` has `N^d` points. -/
theorem ncard_univ_pi_Ico {d : ℕ} (x : Fin d → ℤ) (N : ℕ) :
    (Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard = N ^ d := by
  have h : (Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)) =
      ↑(Fintype.piFinset fun i ↦ Finset.Ico (x i) (x i + N)) := by
    rw [Fintype.coe_piFinset]
    simp only [Finset.coe_Ico]
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp [Int.card_Ico]

/-- A set meets the translated cube `x + [0, N)^d` in at most `N^d` points. -/
theorem ncard_inter_univ_pi_Ico_le {d : ℕ} (E : Set (Fin d → ℤ)) (x : Fin d → ℤ) (N : ℕ) :
    (E ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard ≤ N ^ d := by
  rw [← ncard_univ_pi_Ico x N]
  exact Set.ncard_le_ncard Set.inter_subset_right (Set.Finite.pi fun _ ↦ Set.finite_Ico _ _)

/-- In `ℤ^1 = Fin 1 → ℤ`, the points of `{y | P (y 0)}` in `x + [0, N)` are the integers of
`[x 0, x 0 + N)` satisfying `P`. -/
theorem ncard_setOf_inter_univ_pi_Ico_fin_one (P : ℤ → Prop) [DecidablePred P]
    (x : Fin 1 → ℤ) (N : ℕ) :
    ({y : Fin 1 → ℤ | P (y 0)} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard =
      ((Finset.Ico (x 0) (x 0 + N)).filter P).card := by
  have h : ({y : Fin 1 → ℤ | P (y 0)} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)) =
      (fun z : ℤ ↦ fun _ : Fin 1 ↦ z) '' ↑((Finset.Ico (x 0) (x 0 + N)).filter P) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ico,
      Set.mem_image, Finset.coe_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hP, h⟩
      refine ⟨y 0, ⟨h 0, hP⟩, funext fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0]
    · rintro ⟨z, ⟨h, hP⟩, rfl⟩
      exact ⟨hP, fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h⟩
  rw [h, Set.ncard_image_of_injective _ fun a b hab ↦ congrFun hab 0, Set.ncard_coe_finset]

/-- At most `(N + 1) / 2` of `N` consecutive integers are even. -/
theorem two_mul_card_filter_two_dvd_Ico_le (a : ℤ) (N : ℕ) :
    2 * ((Finset.Ico a (a + N)).filter fun z : ℤ ↦ 2 ∣ z).card ≤ N + 1 := by
  have h := Int.Ico_filter_dvd_card a (a + N) (r := 2) (by norm_num)
  have h1 := Int.ceil_lt_add_one ((((a + N : ℤ)) : ℚ) / ((2 : ℤ) : ℚ))
  have h2 := Int.le_ceil (((a : ℤ) : ℚ) / ((2 : ℤ) : ℚ))
  have h3 : (((⌈(((a + N : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉ -
      ⌈(((a : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉ : ℤ)) : ℚ) * 2 < N + 2 := by
    push_cast at h1 h2 ⊢
    linarith
  have h4 : (⌈(((a + N : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉ -
      ⌈(((a : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉) * 2 < (N : ℤ) + 2 := by
    exact_mod_cast h3
  rw [max_def] at h
  split_ifs at h <;> omega

/-- At least half of `0, 1, …, N - 1` are even. -/
theorem le_two_mul_card_filter_two_dvd_Ico (N : ℕ) :
    N ≤ 2 * ((Finset.Ico (0 : ℤ) (0 + N)).filter fun z : ℤ ↦ 2 ∣ z).card := by
  have h := Int.Ico_filter_dvd_card (0 : ℤ) (0 + N) (r := 2) (by norm_num)
  have h1 := Int.le_ceil ((((0 + N : ℤ)) : ℚ) / ((2 : ℤ) : ℚ))
  have h3 : (N : ℚ) ≤ ((⌈(((0 + N : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉ : ℤ) : ℚ) * 2 := by
    push_cast at h1 ⊢
    linarith
  have h4 : (N : ℤ) ≤ ⌈(((0 + N : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉ * 2 := by
    exact_mod_cast h3
  have h5 : ⌈(((0 : ℤ)) : ℚ) / ((2 : ℤ) : ℚ)⌉ = 0 := by simp
  rw [h5, max_def] at h
  split_ifs at h <;> omega

/-- A sequence of naturals with `N ≤ 2 M N ≤ N + 1` has `M N / N → 1 / 2`. -/
theorem tendsto_div_of_two_mul_bounds (M : ℕ → ℕ) (hup : ∀ N, 2 * M N ≤ N + 1)
    (hlow : ∀ N, N ≤ 2 * M N) :
    Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ) ^ 1) atTop (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + 1 / 2 * (1 / (N : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)).const_add
      (1 / 2 : ℝ)
    rwa [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h : (N : ℝ) ≤ 2 * (M N : ℝ) := by exact_mod_cast hlow N
    rw [pow_one, le_div_iff₀ hN']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h : 2 * (M N : ℝ) ≤ N + 1 := by exact_mod_cast hup N
    have h' : (1 / 2 + 1 / 2 * (1 / (N : ℝ))) * N = N / 2 + 1 / 2 := by
      rw [add_mul, mul_assoc, one_div_mul_cancel hN'.ne']
      ring
    rw [pow_one, div_le_iff₀ hN', h']
    linarith

/-- `ℤ^d` has upper Banach density `1`, for every `d` (including `d = 0`, where `ℤ^0` is a
point and every cube is that point). -/
theorem upperBanachDensity_univ (d : ℕ) :
    (Set.univ : Set (Fin d → ℤ)).upperBanachDensity = 1 := by
  unfold upperBanachDensity
  have hsup : ∀ N : ℕ, (⨆ x : Fin d → ℤ,
      (Set.univ ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) = N ^ d := by
    intro N
    simp only [Set.univ_inter, ncard_univ_pi_Ico, ciSup_const]
  simp only [hsup]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Nat.cast_pow, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))]

/-- The upper Banach density of the half-line `{y ≤ 0}` in `ℤ = ℤ^1` is the `limsup` of `N / N`:
for each `N` some translate of `[0, N)` (namely `[-N, 0)`) lies entirely in the half-line. -/
theorem upperBanachDensity_setOf_nonpos_eq_limsup :
    {y : Fin 1 → ℤ | y 0 ≤ 0}.upperBanachDensity =
      Filter.limsup (fun N : ℕ ↦ (N : ℝ) / (N : ℝ) ^ 1) atTop := by
  unfold upperBanachDensity
  have hsup : ∀ N : ℕ, (⨆ x : Fin 1 → ℤ,
      ({y : Fin 1 → ℤ | y 0 ≤ 0} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) = N := by
    intro N
    apply le_antisymm
    · exact ciSup_le fun x ↦ by simpa using ncard_inter_univ_pi_Ico_le _ x N
    · refine le_ciSup_of_le ⟨N ^ 1, ?_⟩ (fun _ ↦ -(N : ℤ)) ?_
      · rintro _ ⟨x, rfl⟩
        exact ncard_inter_univ_pi_Ico_le _ x N
      · refine le_of_eq ((ncard_setOf_inter_univ_pi_Ico_fin_one (fun z : ℤ ↦ z ≤ 0) _ N).trans
          ?_).symm
        rw [Finset.filter_true_of_mem fun z hz ↦ by simp only [Finset.mem_Ico] at hz; omega]
        simp
  simp only [hsup]

/-- The half-line `{y ≤ 0}` in `ℤ = ℤ^1` has upper Banach density `1` (its upper asymptotic
density along `[0, N)` is `0`, and so is its lower Banach density). -/
theorem upperBanachDensity_setOf_nonpos :
    {y : Fin 1 → ℤ | y 0 ≤ 0}.upperBanachDensity = 1 := by
  rw [upperBanachDensity_setOf_nonpos_eq_limsup]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [pow_one, div_self (Nat.cast_ne_zero.2 (by omega))]

/-- The even integers, as a subset of `ℤ = ℤ^1`, have upper Banach density `1 / 2`. -/
theorem upperBanachDensity_setOf_even :
    {y : Fin 1 → ℤ | Even (y 0)}.upperBanachDensity = 1 / 2 := by
  have hE : {y : Fin 1 → ℤ | Even (y 0)} = {y | 2 ∣ y 0} := Set.ext fun _ ↦ even_iff_two_dvd
  rw [hE]
  unfold upperBanachDensity
  have hbdd : ∀ N : ℕ, BddAbove (Set.range fun x : Fin 1 → ℤ ↦
      ({y : Fin 1 → ℤ | 2 ∣ y 0} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) :=
    fun N ↦ ⟨N ^ 1, by rintro _ ⟨x, rfl⟩; exact ncard_inter_univ_pi_Ico_le _ x N⟩
  have hup : ∀ N : ℕ, 2 * (⨆ x : Fin 1 → ℤ,
      ({y : Fin 1 → ℤ | 2 ∣ y 0} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) ≤
        N + 1 := by
    intro N
    have : (⨆ x : Fin 1 → ℤ,
        ({y : Fin 1 → ℤ | 2 ∣ y 0} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) ≤
          (N + 1) / 2 :=
      ciSup_le fun x ↦ (ncard_setOf_inter_univ_pi_Ico_fin_one (fun z : ℤ ↦ 2 ∣ z) x N).trans_le
        (by have := two_mul_card_filter_two_dvd_Ico_le (x 0) N; omega)
    omega
  have hlow : ∀ N : ℕ, N ≤ 2 * (⨆ x : Fin 1 → ℤ,
      ({y : Fin 1 → ℤ | 2 ∣ y 0} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) := by
    intro N
    have : ((Finset.Ico (0 : ℤ) (0 + N)).filter fun z : ℤ ↦ 2 ∣ z).card ≤ (⨆ x : Fin 1 → ℤ,
        ({y : Fin 1 → ℤ | 2 ∣ y 0} ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard) :=
      (ncard_setOf_inter_univ_pi_Ico_fin_one (fun z : ℤ ↦ 2 ∣ z) (fun _ ↦ 0) N).symm.trans_le
        (le_ciSup (hbdd N) _)
    have := le_two_mul_card_filter_two_dvd_Ico N
    omega
  exact Tendsto.limsup_eq (tendsto_div_of_two_mul_bounds _ hup hlow)

end Set
