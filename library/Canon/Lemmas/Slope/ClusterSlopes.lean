/-
Cluster points of the sequences `4 d(n) / n²`.
-/
import Canon.Slope.QuasiPolynomial
import Mathlib

/-!
# Cluster points of `4 d(n) / n²`

The Jones slopes of a knot are the cluster points of the sequence `4 d(n) / n²`, where `d(n)` is
the highest or the lowest degree of its `n`-th coloured Jones polynomial.  This file treats the
sequences `4 d(n) / n²` for an arbitrary real sequence `d`: the two descriptions of cluster
points used by the sources (limits of subsequences; infinitely many terms in every
neighbourhood), computed sets (the degrees `2n² + 2n` and `−2n² − 2n` of the knot `8₁₇`, a
degree with two cluster points, a sequence without any), the passage from a quadratic leading
term to a single cluster point used by Futer–Kalfagianni–Purcell, invariance under a shift of the
index, and the cluster points of a quadratic quasi-polynomial.

## Main definitions

* `Slope.clusterSlopes d`: the set of cluster points of `n ↦ 4 * d n / n ^ 2`.
-/

namespace Slope

open Filter Topology

/-- The set of cluster points of the real sequence `n ↦ 4 * d n / n ^ 2`. -/
def clusterSlopes (d : ℕ → ℝ) : Set ℝ :=
  {x | MapClusterPt x Filter.atTop fun n : ℕ => 4 * d n / (n : ℝ) ^ 2}

/-! ### Cluster points, in the words of the sources -/

/-- Motegi–Takata, Futer–Kalfagianni–Purcell: a cluster point is a limit of a subsequence of
`4 d(n) / n²`. -/
theorem mem_clusterSlopes_iff_exists_subseq (d : ℕ → ℝ) (x : ℝ) :
    x ∈ clusterSlopes d ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => 4 * d (φ k) / (φ k : ℝ) ^ 2) atTop (𝓝 x) := by
  constructor
  · intro h
    exact MapClusterPt.tendsto_subseq h
  · rintro ⟨φ, hφ, h⟩
    exact (h.mapClusterPt).of_comp hφ.tendsto_atTop

/-- Garoufalidis: `x` is a cluster point when every neighbourhood of `x` holds `4 d(n) / n²` for
infinitely many `n`. -/
theorem mem_clusterSlopes_iff_frequently (d : ℕ → ℝ) (x : ℝ) :
    x ∈ clusterSlopes d ↔ ∀ ε > 0, ∃ᶠ n : ℕ in atTop, |x - 4 * d n / (n : ℝ) ^ 2| < ε := by
  unfold clusterSlopes
  rw [Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε
    have := h (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
    refine this.mono fun n hn => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hn
    exact hn
  · intro h s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
    refine (h ε hε).mono fun n hn => hεs ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact hn

/-! ### A convergent sequence has one slope -/

/-- If `4 d(n) / n²` converges, its limit is the only cluster point. -/
theorem clusterSlopes_eq_singleton_of_tendsto {d : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => 4 * d n / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    clusterSlopes d = {L} := by
  ext x
  simp only [clusterSlopes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have : ClusterPt x (𝓝 L) := ClusterPt.mono hx h
    exact eq_of_nhds_neBot this
  · rintro rfl
    exact h.mapClusterPt

/-- A quadratic leading term with a linear error gives convergence of `4 d(n) / n²`. -/
theorem tendsto_of_quadratic_growth {d : ℕ → ℝ} {A C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |d n - A * (n : ℝ) ^ 2| ≤ C * n) :
    Tendsto (fun n : ℕ => 4 * d n / (n : ℝ) ^ 2) atTop (𝓝 (4 * A)) := by
  have h1 : Tendsto (fun n : ℕ => 4 * |C| / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (4 * |C|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : 4 * d n / (n : ℝ) ^ 2 - 4 * A = 4 * (d n - A * (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    field_simp
  rw [Real.norm_eq_abs, key, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  rw [div_le_div_iff₀ (by positivity) hn']
  have := h n hn
  have hC : C * n ≤ |C| * n := by gcongr; exact le_abs_self C
  calc |(4 : ℝ)| * |d n - A * (n : ℝ) ^ 2| * n ≤ 4 * (|C| * n) * n := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        gcongr
        exact this.trans hC
    _ = 4 * |C| * (n : ℝ) ^ 2 := by ring

/-- Futer–Kalfagianni–Purcell, proof of Theorem 1: if `d(n) = A n² + O(n)` then `4A` is the
only cluster point. -/
theorem clusterSlopes_of_quadratic_growth {d : ℕ → ℝ} {A C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |d n - A * (n : ℝ) ^ 2| ≤ C * n) :
    clusterSlopes d = {4 * A} :=
  clusterSlopes_eq_singleton_of_tendsto (tendsto_of_quadratic_growth h)

/-! ### Computed slope sets -/

/-- The degree sequence `n²` has the single slope `4`: the factor is `4`, the power is `n²`. -/
theorem clusterSlopes_sq : clusterSlopes (fun n : ℕ => (n : ℝ) ^ 2) = {4} := by
  have := clusterSlopes_of_quadratic_growth (d := fun n : ℕ => (n : ℝ) ^ 2) (A := 1) (C := 0)
    (fun n _ => by simp)
  simpa using this

/-- The unknot: all degrees vanish and the only slope is `0`. -/
theorem clusterSlopes_zero : clusterSlopes (fun _ : ℕ => (0 : ℝ)) = {0} := by
  have := clusterSlopes_of_quadratic_growth (d := fun _ : ℕ => (0 : ℝ)) (A := 0) (C := 0)
    (fun n _ => by simp)
  simpa using this

/-- Garoufalidis, Example 1.2, the knot `8₁₇`: the highest degree `2n² + 2n` has the single
slope `8`. -/
theorem clusterSlopes_eight_seventeen :
    clusterSlopes (fun n : ℕ => 2 * (n : ℝ) ^ 2 + 2 * n) = {8} := by
  have := clusterSlopes_of_quadratic_growth (d := fun n : ℕ => 2 * (n : ℝ) ^ 2 + 2 * n)
    (A := 2) (C := 2) (fun n _ => by
      have : 2 * (n : ℝ) ^ 2 + 2 * n - 2 * (n : ℝ) ^ 2 = 2 * n := by ring
      rw [this, abs_of_nonneg (by positivity)])
  norm_num at this
  exact this

/-- Garoufalidis, Example 1.2, the knot `8₁₇`: the lowest degree `−2n² − 2n` has the single
slope `−8`. -/
theorem clusterSlopes_eight_seventeen_star :
    clusterSlopes (fun n : ℕ => -2 * (n : ℝ) ^ 2 - 2 * n) = {-8} := by
  have := clusterSlopes_of_quadratic_growth (d := fun n : ℕ => -2 * (n : ℝ) ^ 2 - 2 * n)
    (A := -2) (C := 2) (fun n _ => by
      have : -2 * (n : ℝ) ^ 2 - 2 * n - -2 * (n : ℝ) ^ 2 = -(2 * n) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)])
  rw [this]
  norm_num

/-- A sequence growing like `n³` has no cluster point at all. -/
theorem clusterSlopes_cube : clusterSlopes (fun n : ℕ => (n : ℝ) ^ 3) = ∅ := by
  ext x
  simp only [clusterSlopes, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h1 : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ 3 / (n : ℝ) ^ 2) atTop atTop := by
    have : Tendsto (fun n : ℕ => 4 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 : ClusterPt x (atTop : Filter ℝ) := ClusterPt.mono hx h1
  have h3 : Disjoint (𝓝 x) (atTop : Filter ℝ) := disjoint_nhds_atTop x
  exact h2.ne (disjoint_iff.mp h3)

/-- Garoufalidis, after Theorem 1: the degree `n²(1+(−1)ⁿ)/2 + 17` has exactly the two
slopes `0` and `4`, so a slope set need not be a single limit. -/
theorem clusterSlopes_garoufalidis_example :
    clusterSlopes (fun n : ℕ => (n : ℝ) ^ 2 * (1 + (-1) ^ n) / 2 + 17) = {0, 4} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    obtain ⟨h0, h4⟩ := hne
    rw [mem_clusterSlopes_iff_exists_subseq] at hx
    obtain ⟨φ, hφ, h⟩ := hx
    have hε : 0 < min |x| |x - 4| := lt_min (abs_pos.mpr h0) (abs_pos.mpr (sub_ne_zero.mpr h4))
    set ε := min |x| |x - 4| with hεdef
    have h1 : Tendsto (fun k : ℕ => 68 / (φ k : ℝ) ^ 2) atTop (𝓝 0) := by
      have : Tendsto (fun k : ℕ => (φ k : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (two_ne_zero)).comp
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop this
    have e1 := (Metric.tendsto_atTop.mp h) (ε / 2) (by positivity)
    have e2 := (Metric.tendsto_atTop.mp h1) (ε / 2) (by positivity)
    obtain ⟨N1, hN1⟩ := e1
    obtain ⟨N2, hN2⟩ := e2
    set k := max (max N1 N2) 1 with hk
    have hk1 : N1 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
    have hk2 : N2 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    have hk3 : 1 ≤ φ k := le_trans (le_max_right _ _) (hφ.id_le k)
    have a1 := hN1 k hk1
    have a2 := hN2 k hk2
    rw [Real.dist_eq] at a1 a2
    have hpos : (0 : ℝ) < (φ k : ℝ) ^ 2 := by positivity
    rw [sub_zero, abs_of_pos (by positivity)] at a2
    have hq : 0 < 68 / (φ k : ℝ) ^ 2 := by positivity
    rcases Nat.even_or_odd (φ k) with he | ho
    · have : ((-1 : ℝ)) ^ (φ k) = 1 := he.neg_one_pow
      rw [this] at a1
      have e : 4 * ((φ k : ℝ) ^ 2 * (1 + 1) / 2 + 17) / (φ k : ℝ) ^ 2
          = 4 + 68 / (φ k : ℝ) ^ 2 := by
        field_simp; ring
      rw [e] at a1
      have : |x - 4| < ε := by
        have := abs_sub_lt_iff.mp a1
        rw [abs_lt]
        constructor <;> linarith [this.1, this.2, hq]
      exact absurd (min_le_right _ _) (not_le.mpr this)
    · have : ((-1 : ℝ)) ^ (φ k) = -1 := ho.neg_one_pow
      rw [this] at a1
      have e : 4 * ((φ k : ℝ) ^ 2 * (1 + -1) / 2 + 17) / (φ k : ℝ) ^ 2
          = 68 / (φ k : ℝ) ^ 2 := by
        field_simp; ring
      rw [e] at a1
      have : |x| < ε := by
        have := abs_sub_lt_iff.mp a1
        rw [abs_lt]
        constructor <;> linarith [this.1, this.2, hq]
      exact absurd (min_le_left _ _) (not_le.mpr this)
  · rintro (rfl | rfl)
    · rw [mem_clusterSlopes_iff_exists_subseq]
      refine ⟨fun k => 2 * k + 1, fun a b hab => by simp only; omega, ?_⟩
      have h1 : Tendsto (fun k : ℕ => 68 / (((2 * k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
        have : Tendsto (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (two_ne_zero)).comp
            (tendsto_natCast_atTop_atTop.comp
              (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id))
        exact tendsto_const_nhds.div_atTop this
      refine h1.congr fun k => ?_
      have : ((-1 : ℝ)) ^ (2 * k + 1) = -1 := (odd_two_mul_add_one k).neg_one_pow
      rw [this]
      have hp : (((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
      ring
    · rw [mem_clusterSlopes_iff_exists_subseq]
      refine ⟨fun k => 2 * k + 2, fun a b hab => by simp only; omega, ?_⟩
      have h1 : Tendsto (fun k : ℕ => 4 + 68 / (((2 * k + 2 : ℕ) : ℝ)) ^ 2) atTop
          (𝓝 (4 + 0)) := by
        have : Tendsto (fun k : ℕ => (((2 * k + 2 : ℕ) : ℝ)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (two_ne_zero)).comp
            (tendsto_natCast_atTop_atTop.comp
              (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id))
        exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop this)
      rw [add_zero] at h1
      refine h1.congr fun k => ?_
      have : ((-1 : ℝ)) ^ (2 * k + 2) = 1 := by
        have : Even (2 * k + 2) := ⟨k + 1, by ring⟩
        exact this.neg_one_pow
      rw [this]
      have hp : (((2 * k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
      ring

/-! ### Symmetries -/

/-- Mirror image: negating the degrees negates the slopes, `js*(K) = −js(K*)`. -/
theorem clusterSlopes_neg (d : ℕ → ℝ) :
    clusterSlopes (fun n => -d n) = {x | -x ∈ clusterSlopes d} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_clusterSlopes_iff_exists_subseq]
  constructor
  · rintro ⟨φ, hφ, h⟩
    refine ⟨φ, hφ, ?_⟩
    have := h.neg
    refine this.congr fun k => ?_
    ring
  · rintro ⟨φ, hφ, h⟩
    refine ⟨φ, hφ, ?_⟩
    have := h.neg
    rw [neg_neg] at this
    refine this.congr fun k => ?_
    ring

/-- The ratio `(n+1)² / n²` tends to `1`. -/
theorem tendsto_succ_sq_div_sq :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2
  simp only [add_zero, one_pow] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Shifting the colour by one does not change the slopes: indexing the coloured Jones
polynomials by the dimension `n` or by `n + 1` gives the same set. -/
theorem clusterSlopes_shift (d : ℕ → ℝ) :
    clusterSlopes (fun n => d (n + 1)) = clusterSlopes d := by
  ext x
  rw [mem_clusterSlopes_iff_exists_subseq, mem_clusterSlopes_iff_exists_subseq]
  constructor
  · rintro ⟨φ, hφ, h⟩
    refine ⟨fun k => φ k + 1, fun a b hab => Nat.add_lt_add_right (hφ hab) 1, ?_⟩
    have hr := (tendsto_succ_sq_div_sq.comp hφ.tendsto_atTop).inv₀ one_ne_zero
    have := h.mul hr
    simp only [inv_one, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h1 : 1 ≤ φ k := le_trans hk (hφ.id_le k)
    have h2 : (φ k : ℝ) ≠ 0 := by positivity
    have h3 : (φ k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply]
    push_cast
    field_simp
  · rintro ⟨φ, hφ, h⟩
    have hpos : ∀ k, 1 ≤ φ (k + 1) := fun k => le_trans (Nat.le_add_left 1 k) (hφ.id_le (k + 1))
    refine ⟨fun k => φ (k + 1) - 1, fun a b hab => ?_, ?_⟩
    · have := hφ (Nat.add_lt_add_right hab 1)
      have ha := hpos a
      have hb := hpos b
      show φ (a + 1) - 1 < φ (b + 1) - 1
      omega
    · have hψ : Tendsto (fun k => φ (k + 1) - 1) atTop atTop := by
        refine tendsto_atTop_mono (fun k => ?_) tendsto_id
        have := hφ.id_le (k + 1)
        show k ≤ φ (k + 1) - 1
        simp only [id] at this ⊢
        omega
      have hr := tendsto_succ_sq_div_sq.comp hψ
      have h' := h.comp (tendsto_add_atTop_nat 1)
      have := h'.mul hr
      simp only [mul_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h1 : 1 ≤ φ (k + 1) := hpos k
      have h4 : 2 ≤ φ (k + 1) := by
        have := hφ.id_le (k + 1)
        simp only [id] at this
        omega
      have e1 : φ (k + 1) - 1 + 1 = φ (k + 1) := by omega
      have e2 : ((φ (k + 1) - 1 : ℕ) : ℝ) = (φ (k + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; simp
      have h2 : (φ (k + 1) : ℝ) ≠ 0 := by positivity
      have h3 : (φ (k + 1) : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ φ (k + 1) := by exact_mod_cast h4
        linarith
      simp only [Function.comp_apply, e1, e2]
      field_simp
      ring

/-- The cluster points of `2 d(n) / n ^ 2` are the halves of those of `4 d(n) / n ^ 2`. -/
theorem mapClusterPt_two_mul_div_sq_iff (d : ℕ → ℝ) (x : ℝ) :
    MapClusterPt x atTop (fun n : ℕ => 2 * d n / (n : ℝ) ^ 2) ↔ 2 * x ∈ clusterSlopes d := by
  show MapClusterPt x atTop (fun n : ℕ => 2 * d n / (n : ℝ) ^ 2) ↔
    MapClusterPt (2 * x) atTop (fun n : ℕ => 4 * d n / (n : ℝ) ^ 2)
  constructor
  · intro h
    have := h.continuousAt_comp (f := fun y : ℝ => 2 * y) (by fun_prop)
    have e : ((fun y : ℝ => 2 * y) ∘ fun n : ℕ => 2 * d n / (n : ℝ) ^ 2) =
        fun n : ℕ => 4 * d n / (n : ℝ) ^ 2 := by
      funext n; simp only [Function.comp_apply]; ring
    rw [e] at this
    exact this
  · intro h
    have := h.continuousAt_comp (f := fun y : ℝ => y / 2) (by fun_prop)
    have e : ((fun y : ℝ => y / 2) ∘ fun n : ℕ => 4 * d n / (n : ℝ) ^ 2) =
        fun n : ℕ => 2 * d n / (n : ℝ) ^ 2 := by
      funext n; simp only [Function.comp_apply]; ring
    have e' : 2 * x / 2 = x := by ring
    rw [e, e'] at this
    exact this

/-- Garoufalidis's normalisation: with colours indexed from `0` and the factor `2`, the
cluster points of `2 d(n+1) / n²` are the halves of the cluster points, so his `2 js_K` is
`clusterSlopes` of the highest degrees. -/
theorem mem_clusterSlopes_iff_garoufalidis (d : ℕ → ℝ) (x : ℝ) :
    MapClusterPt x atTop (fun n : ℕ => 2 * d (n + 1) / (n : ℝ) ^ 2) ↔ 2 * x ∈ clusterSlopes d := by
  rw [← clusterSlopes_shift d]
  exact mapClusterPt_two_mul_div_sq_iff (fun n => d (n + 1)) x

/-! ### Terms linear in the colour -/

/-- Two degree sequences that differ by at most a linear term have the same cluster points: this
is why the normalisation of the unknot, which changes the degrees by `(n - 1) / 2`, does not
matter. -/
theorem clusterSlopes_congr_of_linear {d e : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |d n - e n| ≤ C * n) : clusterSlopes d = clusterSlopes e := by
  have h0 : Tendsto (fun n : ℕ => 4 * (d n - e n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have := tendsto_of_quadratic_growth (d := fun n => d n - e n) (A := 0) (C := C)
      (fun n hn => by simpa using h n hn)
    simpa using this
  ext x
  rw [mem_clusterSlopes_iff_exists_subseq, mem_clusterSlopes_iff_exists_subseq]
  constructor
  · rintro ⟨φ, hφ, hx⟩
    refine ⟨φ, hφ, ?_⟩
    have := hx.sub (h0.comp hφ.tendsto_atTop)
    rw [sub_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]
    ring
  · rintro ⟨φ, hφ, hx⟩
    refine ⟨φ, hφ, ?_⟩
    have := hx.add (h0.comp hφ.tendsto_atTop)
    rw [add_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]
    ring

/-- Degree sequences that agree from some colour on have the same cluster points. -/
theorem clusterSlopes_congr_of_eventuallyEq {d e : ℕ → ℝ} (h : ∀ᶠ n in atTop, d n = e n) :
    clusterSlopes d = clusterSlopes e := by
  ext x
  simp only [clusterSlopes, Set.mem_ofPred_eq, MapClusterPt]
  rw [Filter.map_congr (h.mono fun n hn => by rw [hn])]

/-! ### Slopes of a quadratic quasi-polynomial -/

/-- A periodic rational sequence is bounded. -/
theorem exists_bound_of_periodic {f : ℕ → ℚ} {π : ℕ} (hπ : 0 < π) (hf : Function.Periodic f π) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |(f n : ℝ)| ≤ M := by
  refine ⟨∑ i ∈ Finset.range π, |(f i : ℝ)|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  rw [← hf.map_mod_nat n]
  exact Finset.single_le_sum (f := fun i => |(f i : ℝ)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n hπ))

/-- Garoufalidis, Corollary 1.6; Motegi–Takata: the cluster points of a quadratic
quasi-polynomial are the numbers `4 a(n)`, four times the values of its leading coefficient. -/
theorem clusterSlopes_eval (P : QuadraticQuasiPolynomial) :
    clusterSlopes (fun n => (P.eval n : ℝ)) = Set.range fun n => ((4 * P.a n : ℚ) : ℝ) := by
  obtain ⟨π, hπ, ha, hb, hc⟩ := P.exists_period
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_periodic hπ hb
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_periodic hπ hc
  have hdiff : ∀ n : ℕ, 1 ≤ n →
      |4 * (P.eval n : ℝ) / (n : ℝ) ^ 2 - ((4 * P.a n : ℚ) : ℝ)| ≤ 4 * (B + C) / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : 4 * (P.eval n : ℝ) / (n : ℝ) ^ 2 - ((4 * P.a n : ℚ) : ℝ) =
        (4 * ((P.b n : ℝ) * n + P.c n)) / (n : ℝ) ^ 2 := by
      simp only [QuadraticQuasiPolynomial.eval]
      push_cast
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
      div_le_div_iff₀ (by positivity) hn0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |(P.b n : ℝ) * n + P.c n| ≤ B * n + C * n := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hn0]
        gcongr
        exact hB n
      · calc |(P.c n : ℝ)| ≤ C := hC n
          _ ≤ C * n := by nlinarith
    calc 4 * |(P.b n : ℝ) * n + P.c n| * n ≤ 4 * (B * n + C * n) * n := by gcongr
      _ = 4 * (B + C) * (n : ℝ) ^ 2 := by ring
  have hfin : (Set.range fun n => ((4 * P.a n : ℚ) : ℝ)).Finite := by
    have : (Set.range fun n => ((4 * P.a n : ℚ) : ℝ)) ⊆
        (fun n => ((4 * P.a n : ℚ) : ℝ)) '' (Finset.range π : Set ℕ) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n % π, by simpa using Nat.mod_lt n hπ, by simp only; rw [ha.map_mod_nat n]⟩
    exact (Set.Finite.image _ (Finset.finite_toSet _)).subset this
  ext x
  constructor
  · intro hx
    rw [mem_clusterSlopes_iff_frequently] at hx
    have hcl : x ∈ closure (Set.range fun n => ((4 * P.a n : ℚ) : ℝ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have h1 : ∀ᶠ n : ℕ in atTop, 4 * (B + C) / (n : ℝ) < ε / 2 := by
        have : Tendsto (fun n : ℕ => 4 * (B + C) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat _
        exact this.eventually (gt_mem_nhds (by positivity))
      obtain ⟨n, ⟨hn1, hn2, hn3⟩⟩ :=
        ((hx (ε / 2) (by positivity)).and_eventually (h1.and (eventually_ge_atTop 1))).exists
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      rw [Real.dist_eq]
      have := hdiff n hn3
      calc |x - ((4 * P.a n : ℚ) : ℝ)|
          ≤ |x - 4 * (P.eval n : ℝ) / (n : ℝ) ^ 2| +
            |4 * (P.eval n : ℝ) / (n : ℝ) ^ 2 - ((4 * P.a n : ℚ) : ℝ)| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
    rwa [hfin.isClosed.closure_eq] at hcl
  · rintro ⟨n₀, rfl⟩
    rw [mem_clusterSlopes_iff_exists_subseq]
    refine ⟨fun k => n₀ + (k + 1) * π, fun i j hij => ?_, ?_⟩
    · have : (i + 1) * π < (j + 1) * π := Nat.mul_lt_mul_of_pos_right (by omega) hπ
      simp only
      omega
    · have hφ : Tendsto (fun k : ℕ => n₀ + (k + 1) * π) atTop atTop := by
        refine tendsto_atTop_mono (fun k => ?_) tendsto_id
        simp only [id]
        nlinarith
      have h0 : Tendsto (fun k : ℕ => 4 * (B + C) / ((n₀ + (k + 1) * π : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (4 * (B + C))).comp hφ
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
      have hk : 1 ≤ n₀ + (k + 1) * π := by nlinarith
      have := hdiff _ hk
      have e : P.a (n₀ + (k + 1) * π) = P.a n₀ := by simpa using (ha.nat_mul (k + 1)) n₀
      rw [e] at this
      rw [Real.norm_eq_abs]
      exact this

/-- Garoufalidis, Example 1.3: the highest degree `⌊37/8 n² + 17/2 n⌋` of the coloured Jones
polynomial of the pretzel knot `(−2,3,7)` has the single slope `37/2`, which is not an
integer. -/
theorem clusterSlopes_pretzel :
    clusterSlopes (fun n : ℕ => ((⌊(37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n⌋ : ℤ) : ℝ)) =
      {37 / 2} := by
  have := clusterSlopes_of_quadratic_growth
    (d := fun n : ℕ => ((⌊(37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n⌋ : ℤ) : ℝ))
    (A := 37 / 8) (C := 19 / 2) (fun n hn => by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : ((⌊(37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n⌋ : ℤ) : ℝ) ≤
          37 / 8 * (n : ℝ) ^ 2 + 17 / 2 * n := by
        have := Int.floor_le ((37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n)
        have h := (Rat.cast_le (K := ℝ)).mpr this
        push_cast at h
        exact h
      have h2 : 37 / 8 * (n : ℝ) ^ 2 + 17 / 2 * n - 1 <
          ((⌊(37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n⌋ : ℤ) : ℝ) := by
        have := Int.sub_one_lt_floor ((37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n)
        have h := (Rat.cast_lt (K := ℝ)).mpr this
        push_cast at h
        exact h
      rw [abs_le]
      constructor <;> nlinarith)
  rw [this]
  norm_num

/-- A quadratic quasi-polynomial has finitely many cluster points. -/
theorem finite_clusterSlopes_eval (P : QuadraticQuasiPolynomial) :
    (clusterSlopes fun n => (P.eval n : ℝ)).Finite := by
  rw [clusterSlopes_eval]
  obtain ⟨π, hπ, ha, -, -⟩ := P.exists_period
  have : (Set.range fun n => ((4 * P.a n : ℚ) : ℝ)) ⊆
      (fun n => ((4 * P.a n : ℚ) : ℝ)) '' (Finset.range π : Set ℕ) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n % π, by simpa using Nat.mod_lt n hπ, by simp only; rw [ha.map_mod_nat n]⟩
  exact (Set.Finite.image _ (Finset.finite_toSet _)).subset this

/-- Motegi–Takata, Lemma 2.1: a cluster point of the sum of two quadratic quasi-polynomials, as
for the degrees of a connected sum of two knots, is the sum of a cluster point of the first and a
cluster point of the second. -/
theorem clusterSlopes_eval_add (P Q : QuadraticQuasiPolynomial) :
    (clusterSlopes fun n => ((P.eval n + Q.eval n : ℚ) : ℝ)) ⊆
      Set.image2 (fun x y => x + y) (clusterSlopes fun n => (P.eval n : ℝ))
        (clusterSlopes fun n => (Q.eval n : ℝ)) := by
  obtain ⟨p, hp, hPa, hPb, hPc⟩ := P.exists_period
  obtain ⟨q, hq, hQa, hQb, hQc⟩ := Q.exists_period
  have hper : ∀ {f g : ℕ → ℚ}, Function.Periodic f p → Function.Periodic g q →
      Function.Periodic (fun n => f n + g n) (p * q) := by
    intro f g hf hg n
    have h1 : f (n + p * q) = f n := by simpa [mul_comm] using (hf.nat_mul q) n
    have h2 : g (n + p * q) = g n := by simpa using (hg.nat_mul p) n
    simp only [h1, h2]
  let R : QuadraticQuasiPolynomial :=
    ⟨fun n => P.a n + Q.a n, fun n => P.b n + Q.b n, fun n => P.c n + Q.c n, p * q,
      Nat.mul_pos hp hq, hper hPa hQa, hper hPb hQb, hper hPc hQc⟩
  have hR : (fun n => ((P.eval n + Q.eval n : ℚ) : ℝ)) = fun n => (R.eval n : ℝ) := by
    funext n
    simp only [QuadraticQuasiPolynomial.eval, R]
    push_cast
    ring
  rw [hR, clusterSlopes_eval, clusterSlopes_eval, clusterSlopes_eval]
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨n, rfl⟩, _, ⟨n, rfl⟩, ?_⟩
  simp only [R]
  push_cast
  ring

end Slope
