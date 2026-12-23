/-
Smooth partitions of unity of period one on the parameters of a system of closed curves.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Compactness.Compact

/-!
# Periodic partitions of unity on the parameters of closed curves

The parameters of a system of `n` closed curves of period `1` are the pairs `(i, s)` of an index
`i : Fin n` and a real number `s`.  Given, around every parameter `(i, s₀)`, an open set of
parameters of the curve `i` which is invariant under `s ↦ s + 1`, this file provides a finite
smooth partition of unity of period `1` on the parameters, each of whose functions lives on one
curve and vanishes outside a closed subset, invariant under `s ↦ s + 1`, of one of the given
sets.

## Main results

* `Skein.Fibred.exists_pos_sin_sq_le_subset`: an open set of reals invariant under `s ↦ s + 1`
  contains a sublevel set of `s ↦ sin² (π (s - s₀))` around each of its points `s₀`.
* `Skein.Fibred.exists_periodic_bump`: a smooth bump of period `1` around a point of an open set
  invariant under `s ↦ s + 1`, vanishing outside a closed invariant subset of that set.
* `Skein.Fibred.exists_periodic_partition`: the partition of unity.
* `Skein.Fibred.exists_periodic_partition_range`: the partition of unity with its functions in a
  row, numbered by natural numbers.
-/

open Set Topology
open scoped ContDiff

namespace Skein.Fibred

/-- An open set `G` of real numbers which is invariant under `s ↦ s + 1` contains, with a point
`s₀`, the set where `sin² (π (s - s₀)) ≤ b`, for some `b > 0`: a neighbourhood of all the
translates of `s₀` by integers. -/
theorem exists_pos_sin_sq_le_subset {G : Set ℝ} (hG : IsOpen G) {s₀ : ℝ} (hs₀ : s₀ ∈ G)
    (hper : ∀ s, s + 1 ∈ G ↔ s ∈ G) :
    ∃ b : ℝ, 0 < b ∧ {s | Real.sin (Real.pi * (s - s₀)) ^ 2 ≤ b} ⊆ G := by
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.mp hG s₀ hs₀
  have hnat : ∀ (m : ℕ) (s : ℝ), s + m ∈ G ↔ s ∈ G := by
    intro m
    induction m with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [show s + ((k + 1 : ℕ) : ℝ) = s + k + 1 by push_cast; ring, hper, ih]
  have hint : ∀ (m : ℤ) (s : ℝ), s + m ∈ G ↔ s ∈ G := by
    intro m s
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact_mod_cast hnat k s
    · have h := hnat k (s + ((-(k : ℤ) : ℤ) : ℝ))
      rw [show s + ((-(k : ℤ) : ℤ) : ℝ) + (k : ℝ) = s by push_cast; ring] at h
      exact h.symm
  have hmin : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  refine ⟨min ε (1 / 2) ^ 2, by positivity, fun s hs => ?_⟩
  set m : ℤ := round (s - s₀) with hm
  set x : ℝ := s - s₀ - m with hx
  have hx2 : |x| ≤ 1 / 2 := abs_sub_round (s - s₀)
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    norm_num
  have h1 : Real.sin (Real.pi * (s - s₀)) ^ 2 = Real.sin (Real.pi * |x|) ^ 2 := by
    have h2 : Real.pi * (s - s₀) = Real.pi * x + m * Real.pi := by
      rw [hx]
      ring
    rw [h2, Real.sin_add_int_mul_pi, mul_pow, hsq, one_mul]
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have h3 : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
    have h4 := Real.mul_le_sin (x := Real.pi * |x|) (by positivity)
      (by nlinarith [Real.pi_pos])
    calc 2 * |x| = 2 / Real.pi * (Real.pi * |x|) := by
          field_simp
      _ ≤ Real.sin (Real.pi * |x|) := h4
  have h5 : (2 * |x|) ^ 2 ≤ min ε (1 / 2) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h3 2).trans (h1 ▸ hs)
  have h6 : 2 * |x| ≤ min ε (1 / 2) := le_of_pow_le_pow_left₀ two_ne_zero hmin.le h5
  have h7 : |x| < ε := by
    have := min_le_left ε (1 / 2)
    linarith [abs_nonneg x]
  have h8 : s₀ + x ∈ G := hεG (by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa using h7)
  have h9 : s = s₀ + x + m := by
    rw [hx]
    ring
  rw [h9, hint]
  exact h8

/-- **A periodic bump.**  Let `G` be an open set of real numbers which is invariant under
`s ↦ s + 1` and contains `s₀`.  There are a smooth function `μ ≥ 0` of period `1` which is `1`
near `s₀`, and a closed subset `S` of `G`, invariant under `s ↦ s + 1`, outside of which `μ`
vanishes. -/
theorem exists_periodic_bump {G : Set ℝ} (hG : IsOpen G) {s₀ : ℝ} (hs₀ : s₀ ∈ G)
    (hper : ∀ s, s + 1 ∈ G ↔ s ∈ G) :
    ∃ (μ : ℝ → ℝ) (S : Set ℝ), ContDiff ℝ ∞ μ ∧ (∀ s, μ (s + 1) = μ s) ∧ (∀ s, 0 ≤ μ s) ∧
      (∀ᶠ s in 𝓝 s₀, μ s = 1) ∧ IsClosed S ∧ (∀ s, s + 1 ∈ S ↔ s ∈ S) ∧ S ⊆ G ∧
      ∀ s, s ∉ S → μ s = 0 := by
  obtain ⟨b, hb, hbG⟩ := exists_pos_sin_sq_le_subset hG hs₀ hper
  -- the periodic function which vanishes exactly at the translates of `s₀` by integers
  let e : ℝ → ℝ := fun s => Real.sin (Real.pi * (s - s₀)) ^ 2
  have he : ContDiff ℝ ∞ e :=
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2
  have heper : ∀ s, e (s + 1) = e s := by
    intro s
    simp only [e]
    rw [show Real.pi * (s + 1 - s₀) = Real.pi * (s - s₀) + Real.pi by ring, Real.sin_add_pi,
      neg_sq]
  have he0 : e s₀ = 0 := by simp [e]
  refine ⟨fun s => Real.smoothTransition (2 * (b - e s) / b), {s | e s ≤ b},
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub he)).div_const _),
    fun s => by simp only [heper], fun s => Real.smoothTransition.nonneg _, ?_,
    isClosed_le he.continuous continuous_const, fun s => by simp only [mem_ofPred_eq, heper],
    hbG, fun s hs => ?_⟩
  · have hopen : IsOpen {s | e s < b / 2} := isOpen_lt he.continuous continuous_const
    filter_upwards [hopen.mem_nhds (show e s₀ < b / 2 by rw [he0]; linarith)] with s hs
    have hs' : e s < b / 2 := hs
    exact Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hb]
      linarith)
  · have hs' : b < e s := not_le.mp hs
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)

/-- **A periodic partition of unity on the parameters of closed curves.**  For every index
`i : Fin n` and every real `s₀` let `G i s₀` be an open set of reals which contains `s₀` and is
invariant under `s ↦ s + 1`.  Then there are finitely many pairs `k = (i₀, s₀)` and, for each
pair, a family `ρ k i` of smooth functions of period `1` and a closed set `S k ⊆ G i₀ s₀`
invariant under `s ↦ s + 1`, such that `ρ k i s` vanishes unless `i = i₀` and `s ∈ S k`, the
functions `ρ k`, for the finitely many pairs, add up to `1` at every parameter `(i, s)`, and
they are nonnegative. -/
theorem exists_periodic_partition {n : ℕ} (G : Fin n → ℝ → Set ℝ)
    (hG : ∀ i s₀, IsOpen (G i s₀)) (hmem : ∀ i s₀, s₀ ∈ G i s₀)
    (hper : ∀ i s₀ s, s + 1 ∈ G i s₀ ↔ s ∈ G i s₀) :
    ∃ (K : Finset (Fin n × ℝ)) (ρ : Fin n × ℝ → Fin n → ℝ → ℝ) (S : Fin n × ℝ → Set ℝ),
      (∀ k i, ContDiff ℝ ∞ (ρ k i)) ∧ (∀ k i s, ρ k i (s + 1) = ρ k i s) ∧
      (∀ k, IsClosed (S k)) ∧ (∀ k s, s + 1 ∈ S k ↔ s ∈ S k) ∧ (∀ k, S k ⊆ G k.1 k.2) ∧
      (∀ k i s, (i ≠ k.1 ∨ s ∉ S k) → ρ k i s = 0) ∧ (∀ i s, ∑ k ∈ K, ρ k i s = 1) ∧
      ∀ k i s, 0 ≤ ρ k i s := by
  classical
  -- a periodic bump around the translates of each `s₀`, inside the given set
  choose μ S hμ hμper hμnn hμ1 hS hSper hSG hμ0 using fun i s₀ =>
    exists_periodic_bump (hG i s₀) (hmem i s₀) (hper i s₀)
  -- finitely many bumps cover each curve
  have hcov : ∀ i, ∃ T : Finset ℝ, ∀ s, ∃ s₀ ∈ T, μ i s₀ s = 1 := by
    intro i
    obtain ⟨T, -, hT⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc (0 : ℝ) 1)
      (fun s₀ => {s | μ i s₀ s = 1}) fun s₀ _ => hμ1 i s₀
    refine ⟨T, fun s => ?_⟩
    have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    obtain ⟨s₀, hs₀, hs⟩ := mem_iUnion₂.mp (hT hfr)
    refine ⟨s₀, hs₀, ?_⟩
    have h1 : μ i s₀ (Int.fract s) = μ i s₀ s := by
      have hfr' : Int.fract s = s - ⌊s⌋ • (1 : ℝ) := by
        rw [zsmul_one]
        exact (Int.self_sub_floor s).symm
      rw [hfr']
      exact Function.Periodic.sub_zsmul_eq (hμper i s₀) _
    rw [← h1]
    exact hs
  choose T hT using hcov
  let K : Finset (Fin n × ℝ) := Finset.univ.biUnion fun i => (T i).image fun s₀ => (i, s₀)
  let Lam : Fin n × ℝ → Fin n → ℝ → ℝ := fun k i s => if i = k.1 then μ k.1 k.2 s else 0
  let D : Fin n → ℝ → ℝ := fun i s => ∑ k ∈ K, Lam k i s
  have hLam : ∀ k i, ContDiff ℝ ∞ (Lam k i) := by
    intro k i
    by_cases h : i = k.1
    · have h1 : Lam k i = μ k.1 k.2 := funext fun s => if_pos h
      rw [h1]
      exact hμ k.1 k.2
    · have h1 : Lam k i = fun _ => 0 := funext fun s => if_neg h
      rw [h1]
      exact contDiff_const
  have hLamnn : ∀ k i s, 0 ≤ Lam k i s := by
    intro k i s
    simp only [Lam]
    split_ifs
    · exact hμnn k.1 k.2 s
    · exact le_rfl
  have hLamper : ∀ k i s, Lam k i (s + 1) = Lam k i s := by
    intro k i s
    simp only [Lam, hμper]
  have hD : ∀ i, ContDiff ℝ ∞ (D i) := fun i => ContDiff.sum fun k _ => hLam k i
  have hD1 : ∀ i s, 1 ≤ D i s := by
    intro i s
    obtain ⟨s₀, hs₀, hs⟩ := hT i s
    have hk : (i, s₀) ∈ K :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hs₀⟩
    have h1 : Lam (i, s₀) i s = 1 := by
      simp only [Lam, if_true]
      exact hs
    calc (1 : ℝ) = Lam (i, s₀) i s := h1.symm
      _ ≤ D i s := Finset.single_le_sum (f := fun k => Lam k i s) (fun k _ => hLamnn k i s) hk
  have hDne : ∀ i s, D i s ≠ 0 := fun i s => (lt_of_lt_of_le one_pos (hD1 i s)).ne'
  have hDper : ∀ i s, D i (s + 1) = D i s := fun i s => by simp only [D, hLamper]
  refine ⟨K, fun k i s => Lam k i s / D i s, fun k => S k.1 k.2,
    fun k i => (hLam k i).div (hD i) (hDne i), fun k i s => by simp only [hLamper, hDper],
    fun k => hS k.1 k.2, fun k => hSper k.1 k.2, fun k => hSG k.1 k.2, fun k i s h => ?_,
    fun i s => ?_, fun k i s => div_nonneg (hLamnn k i s) (zero_le_one.trans (hD1 i s))⟩
  · have h1 : Lam k i s = 0 := by
      rcases h with h | h
      · simp only [Lam, if_neg h]
      · simp only [Lam]
        split_ifs
        · exact hμ0 k.1 k.2 s h
        · rfl
    simp only [h1, zero_div]
  · rw [← Finset.sum_div]
    exact div_self (hDne i s)

/-- **The periodic partition of unity, in a row.**  For every index `i : Fin n`, `n ≥ 1`, and
every real `s₀` let `G i s₀` be an open set of reals which contains `s₀` and is invariant under
`s ↦ s + 1`.  Then there are a number `R`, pairs `w r = (i₀, s₀)` and families `ρ r i` of
nonnegative smooth functions of period `1`, for `r = 0, 1, …`, such that `ρ r i s` vanishes
unless `i = i₀` and `s ∈ G i₀ s₀`, and the first `R` functions add up to `1` at every parameter
`(i, s)`. -/
theorem exists_periodic_partition_range {n : ℕ} [NeZero n] (G : Fin n → ℝ → Set ℝ)
    (hG : ∀ i s₀, IsOpen (G i s₀)) (hmem : ∀ i s₀, s₀ ∈ G i s₀)
    (hper : ∀ i s₀ s, s + 1 ∈ G i s₀ ↔ s ∈ G i s₀) :
    ∃ (R : ℕ) (w : ℕ → Fin n × ℝ) (ρ : ℕ → Fin n → ℝ → ℝ),
      (∀ r i, ContDiff ℝ ∞ (ρ r i)) ∧ (∀ r i s, ρ r i (s + 1) = ρ r i s) ∧
      (∀ r i s, 0 ≤ ρ r i s) ∧ (∀ r i s, ρ r i s ≠ 0 → i = (w r).1 ∧ s ∈ G (w r).1 (w r).2) ∧
      ∀ i s, ∑ r ∈ Finset.range R, ρ r i s = 1 := by
  classical
  obtain ⟨K, ρ, S, hρ, hρper, -, -, hSG, hρ0, hsum, hρnn⟩ :=
    exists_periodic_partition G hG hmem hper
  let en : Fin K.card ≃ K := K.equivFin.symm
  refine ⟨K.card, fun r => if h : r < K.card then (en ⟨r, h⟩ : Fin n × ℝ) else (0, 0),
    fun r i s => if h : r < K.card then ρ (en ⟨r, h⟩) i s else 0, fun r i => ?_, fun r i s => ?_,
    fun r i s => ?_, fun r i s hne => ?_, fun i s => ?_⟩
  · by_cases h : r < K.card
    · simp only [dif_pos h]
      exact hρ _ i
    · simp only [dif_neg h]
      exact contDiff_const
  · by_cases h : r < K.card
    · simp only [dif_pos h]
      exact hρper _ i s
    · simp only [dif_neg h]
  · by_cases h : r < K.card
    · simp only [dif_pos h]
      exact hρnn _ i s
    · simp only [dif_neg h, le_refl]
  · by_cases h : r < K.card
    · simp only [dif_pos h] at hne ⊢
      by_contra hcon
      refine hne (hρ0 _ i s ?_)
      by_contra hcon'
      push Not at hcon'
      exact hcon ⟨hcon'.1, hSG _ hcon'.2⟩
    · simp only [dif_neg h, ne_eq, not_true_eq_false] at hne
  · rw [Finset.sum_range fun r => if h : r < K.card then ρ (en ⟨r, h⟩) i s else 0]
    have h1 : ∀ r : Fin K.card,
        (if h : (r : ℕ) < K.card then ρ (en ⟨r, h⟩) i s else 0) = ρ (en r) i s :=
      fun r => dif_pos r.2
    rw [Finset.sum_congr rfl fun r _ => h1 r, Equiv.sum_comp en fun k : K => ρ k i s,
      Finset.sum_coe_sort K fun k => ρ k i s]
    exact hsum i s

end Skein.Fibred
