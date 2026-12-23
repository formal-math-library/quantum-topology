/-
The expansions of families of functions and their bounds near a parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Basic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Discs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Parameter
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# Bounds near a parameter

The members of a family of functions are functions with poles at the points, with expansions
continuous in the parameter, and near a parameter they are bounded on compact sets free of
points.  The Laurent coefficients of a family of holomorphic functions over a power of the
variable grow at most geometrically, uniformly near each parameter.

## Main results

* `FarTopology.ConformalBlocks.eventually_norm_coeff_le`: the coefficients.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.exists_markedFunctions`: the members.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.eventually_norm_le`: the values.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- An expansion of a holomorphic function over `s ^ n` has poles of order at most `n`. -/
theorem coeff_eq_zero_of_isExpansionAtZero_div_pow {e : LaurentSeries ℂ} {Q : ℂ → ℂ}
    (hQ : AnalyticAt ℂ Q 0) {n : ℕ} (he : e.IsExpansionAtZero fun s => Q s / s ^ n)
    {j : ℤ} (hj : j < -(n : ℤ)) : e.coeff j = 0 := by
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hQ
  have h : LaurentSeries.IsExpansionAtZero (HahnSeries.single (-(n : ℤ)) (1 : ℂ) * d)
      fun s => Q s / s ^ n :=
    ((LaurentSeries.isExpansionAtZero_monomial (-(n : ℤ)) (1 : ℂ)).mul_series hd).of_eventuallyEq
      (Eventually.of_forall fun s => by simp [zpow_neg, div_eq_mul_inv, mul_comm])
  rw [he.eq_series h, HahnSeries.coeff_single_mul, one_mul]
  exact hd0 _ (sub_neg.2 hj)

/-- **Cauchy's bounds near a parameter**: the coefficients of a continuous family of holomorphic
functions over a power of the variable grow at most geometrically, uniformly nearby. -/
theorem eventually_norm_coeff_le {P : Type*} [TopologicalSpace P] {J : Set P} (hJ : IsOpen J)
    {p₀ : P} (hp₀ : p₀ ∈ J) {r : ℝ} (hr : 0 < r) {Q : P × ℂ → ℂ}
    (hQ : ContinuousOn Q (J ×ˢ ball 0 r))
    (hQd : ∀ p ∈ J, DifferentiableOn ℂ (fun s => Q (p, s)) (ball 0 r)) {n : ℕ}
    {e : P → LaurentSeries ℂ} (he : ∀ p ∈ J, (e p).IsExpansionAtZero fun s => Q (p, s) / s ^ n) :
    ∃ (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ p in 𝓝 p₀, (∀ j < -(n : ℤ), (e p).coeff j = 0) ∧
      ∀ j : ℤ, ‖(e p).coeff j‖ ≤ M * R ^ j.natAbs := by
  set ρ := min 1 (r / 2)
  have hρ : 0 < ρ := lt_min one_pos (half_pos hr)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 r :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr))
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (f := fun s => Q (p₀, s)) (hQ.comp (Continuous.prodMk_right p₀).continuousOn fun s hs =>
      ⟨hp₀, hsub (sphere_subset_closedBall hs)⟩)
  have hev := (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually
    (P := fun p s => ‖Q (p, s)‖ ≤ |B| + 1) (x₀ := p₀) fun s hs => by
      refine ((hQ.continuousAt ((hJ.prod isOpen_ball).mem_nhds
        ⟨hp₀, hsub (sphere_subset_closedBall hs)⟩)).norm).eventually_le_const ?_
      exact ((hB s hs).trans (le_abs_self B)).trans_lt (lt_add_one _)
  refine ⟨(|B| + 1) / ρ ^ n, ρ⁻¹, by positivity, (one_le_inv₀ hρ).2 hρ1, ?_⟩
  filter_upwards [hev, hJ.eventually_mem hp₀] with p hp hpJ
  refine ⟨fun j hj => coeff_eq_zero_of_isExpansionAtZero_div_pow
    ((hQd p hpJ).analyticAt (ball_mem_nhds 0 hr)) (he p hpJ) hj, fun j => ?_⟩
  refine ((he p hpJ).norm_coeff_le hρ (fun z hz hz0 => ((hQd p hpJ).differentiableAt
    (isOpen_ball.mem_nhds (hsub hz))).fun_div (differentiableAt_pow n) (pow_ne_zero n hz0))
    (B := (|B| + 1) / ρ ^ n) (fun z hz => ?_) j).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
  · rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.1 hz]
    exact div_le_div_of_nonneg_right (hp z hz) (by positivity)
  · rcases Int.natAbs_eq j with h | h
    · rw [h, zpow_neg, zpow_natCast, Int.natAbs_natCast, inv_pow]
    · rw [h, neg_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ hρ.le (hρ1.trans ((one_le_inv₀ hρ).2 hρ1)) _

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PointedCurve S m} {U : Set P} {N : PointIndex S m → ℕ}
  {f : P → S.surface.carrier → ℂ}

/-- **The members of a family** are functions with poles at the points, of orders at most `N`,
with expansions smooth in the parameter. -/
theorem IsFunctionFamily.exists_markedFunctions (hU : IsOpen U) (hf : IsFunctionFamily c U N f) :
    ∃ e : P → PointIndex S m → LaurentSeries ℂ,
      (∀ i j, ContDiffOn ℝ ∞ (fun p => (e p i).coeff j) U) ∧ ∀ p ∈ U,
        (∀ i, ∀ j < -(N i : ℤ), (e p i).coeff j = 0) ∧
        ∃ fm : markedFunctions (c p).insertion,
          fm.1 = f p ∧ expansionHom (c p).insertion fm = e p := by
  choose r hr H hH hHd hHe using hf.expansion
  choose e he hexp using fun i => exists_seriesFamily_div_pow hU (hr i) (hH i) (hHd i) (N i)
  refine ⟨fun p i => e i p, fun i j => (he i).1 j, fun p hp =>
    ⟨fun i j hj => coeff_eq_zero_of_isExpansionAtZero_div_pow
      ((hHd i p hp).analyticAt (ball_mem_nhds 0 (hr i))) (hexp i p hp) hj, ?_⟩⟩
  have hx : ∀ i, (e i p).IsExpansionAtZero (f p ∘ ((c p).insertion.coord i).symm) := fun i => by
    refine (hexp i p hp).of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i)), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact (hHe i p hp s hs hs0).symm
  exact ⟨⟨f p, fun y hy => hf.isHolomorphicOn p hp y hy, fun i => ⟨_, hx i⟩⟩, rfl,
    funext fun i => (isExpansionAtZero_expansionHom _ _ i).eq_series (hx i)⟩

/-- **Values near a parameter**: on a compact set free of points the members are bounded. -/
theorem IsFunctionFamily.eventually_norm_le [FiniteDimensional ℝ P] (hc : IsSmoothFamily c)
    (hU : IsOpen U) {p₀ : P} (hp₀ : p₀ ∈ U) (hf : IsFunctionFamily c U N f)
    {K : Set S.surface.carrier} (hK : IsCompact K) (hKp : ∀ i, (c p₀).point i ∉ K) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, ‖f p y‖ ≤ B := by
  have hO := hc.isOpen_compl_points hU
  have hmem : ∀ y ∈ K, (p₀, y) ∈ {q : P × S.surface.carrier | q.1 ∈ U ∧ q.2 ∉ range (c q.1).point} :=
    fun y hy => ⟨hp₀, fun ⟨i, hi⟩ => hKp i (by rwa [show (c p₀).point i = y from hi])⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun y => f p₀ y)
    (hf.contMDiffOn.continuousOn.comp (Continuous.prodMk_right p₀).continuousOn hmem)
  refine ⟨|B| + 1, by positivity, hK.eventually_forall_of_forall_eventually
    (P := fun p y => ‖f p y‖ ≤ |B| + 1) fun y hy => ?_⟩
  exact ((hf.contMDiffOn.continuousOn.continuousAt (hO.mem_nhds (hmem y hy))).norm
    ).eventually_le_const (((hB y hy).trans (le_abs_self B)).trans_lt (lt_add_one _))

end PointedCurve

end FarTopology.ConformalBlocks

end
