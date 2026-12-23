/-
Parabolic maximum principles in their abstract form on a compact space.
-/
import Canon.Lemmas.Manifold.LeviFormMaximum
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Maximum principles with comparison to an ordinary differential equation

A family `u t x`, `t ∈ [a, b]`, `x` in a compact space, is compared with a solution `φ` of an
ordinary differential inequality.  Nothing is asked of the space: the elliptic part of a parabolic
equation enters only through the sign of the time derivative at the spatial extrema, where the
second derivative test (`IsLocalMin.sum_mul_fderiv_fderiv_nonneg`) gives it.

* `MaximumPrinciple.lt_of_touching`: no first touching point gives a strict inequality.
* `MaximumPrinciple.le_of_ode`: comparison with `φ' ≤ F t φ`.
* `MaximumPrinciple.neg_inv_le_of_riccati`, `MaximumPrinciple.mul_sub_lt_one_of_riccati`: the
  lower bound and the bound on the time of existence for `u' ≥ c u²` at the minima.
* `MaximumPrinciple.mem_of_convex`: invariance of a closed convex set.
-/

open Set Filter Topology Function
open scoped RealInnerProductSpace

namespace MaximumPrinciple

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A function whose left derivative at `t` is positive and whose value there is zero is negative
at some points just before `t`. -/
theorem exists_lt_zero_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {a t d : ℝ} (hat : a < t)
    (hf : HasDerivWithinAt f d (Icc a t) t) (hd : 0 < d) (h0 : f t = 0) :
    ∃ s ∈ Ico a t, f s < 0 := by
  have hf' : HasDerivWithinAt f d (Ico a t) t := hf.mono Ico_subset_Icc_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hf'
  have : NeBot (𝓝[Ico a t] t) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hat]
    infer_instance
  obtain ⟨s, hs, hsa⟩ := ((hf'.eventually_const_lt hd).and self_mem_nhdsWithin).exists
  refine ⟨s, hsa, ?_⟩
  rw [slope_def_field, h0, sub_zero] at hs
  rcases div_pos_iff.mp hs with h | h
  · linarith [h.2, hsa.2]
  · exact h.1

/-- The touching lemma: if `φ < u` at the initial time and, wherever a spatial minimum of `u`
touches `φ`, the left derivative of `φ` is smaller than that of `u`, then `φ < u` throughout. -/
theorem lt_of_touching {u u' : ℝ → X → ℝ} {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ)) (hφ : ContinuousOn φ (Icc a b))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hφ' : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a t) t)
    (h0 : ∀ x, φ a < u a x)
    (htouch : ∀ t ∈ Ioc a b, ∀ x, u t x = φ t → (∀ y, u t x ≤ u t y) → φ' t < u' t x)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) : φ t < u t x := by
  by_contra hcon
  rw [not_lt] at hcon
  set B : Set (ℝ × X) := {p ∈ Icc a b ×ˢ univ | uncurry u p ≤ φ p.1} with hB
  have hBc : IsCompact B := by
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset ?_ fun p hp => hp.1
    refine (isClosed_Icc.prod isClosed_univ).isClosed_le hu ?_
    exact hφ.comp continuousOn_fst fun p hp => hp.1
  obtain ⟨⟨t₀, x₀⟩, hp, hmin⟩ :=
    hBc.exists_isMinOn ⟨(t, x), ⟨ht, mem_univ _⟩, hcon⟩ continuous_fst.continuousOn
  obtain ⟨⟨ht₀, -⟩, hle⟩ := hp
  simp only [uncurry_apply_pair] at hle
  have hat : a < t₀ := lt_of_le_of_ne ht₀.1 fun h => (h0 x₀).not_ge (h ▸ hle)
  have hbefore : ∀ s ∈ Ico a t₀, ∀ y, φ s < u s y := by
    intro s hs y
    by_contra h
    exact hs.2.not_ge (hmin (show (s, y) ∈ B from
      ⟨⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, mem_univ _⟩, not_lt.mp h⟩))
  have hge : ∀ y, φ t₀ ≤ u t₀ y := by
    intro y
    have : NeBot (𝓝[Ico a t₀] t₀) := by
      rw [nhdsWithin_Ico_eq_nhdsLT hat]
      infer_instance
    have hsub : Ico a t₀ ⊆ Icc a b := fun s hs => ⟨hs.1, hs.2.le.trans ht₀.2⟩
    refine le_of_tendsto_of_tendsto ((hφ t₀ ht₀).mono hsub)
      ((hu' t₀ ⟨hat, ht₀.2⟩ y).continuousWithinAt.mono Ico_subset_Icc_self) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbefore s hs y).le
  have heq : u t₀ x₀ = φ t₀ := le_antisymm hle (hge x₀)
  have hlt := htouch t₀ ⟨hat, ht₀.2⟩ x₀ heq fun y => heq ▸ hge y
  obtain ⟨s, hs, hneg⟩ := exists_lt_zero_of_hasDerivWithinAt_pos hat
    ((hu' t₀ ⟨hat, ht₀.2⟩ x₀).sub (hφ' t₀ ⟨hat, ht₀.2⟩)) (sub_pos.mpr hlt)
    (by simp [heq])
  simp only [Pi.sub_apply, sub_neg] at hneg
  exact lt_asymm hneg (hbefore s hs x₀)

/-- The scalar maximum principle: if `F t u ≤ ∂u/∂t` at the spatial minima of `u`, with `F`
Lipschitz in its second variable on bounded sets, then a function `φ` with `φ' ≤ F t φ` that
starts below `u` stays below `u`. -/
theorem le_of_ode {u u' : ℝ → X → ℝ} {φ φ' : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ)) (hφ : ContinuousOn φ (Icc a b))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hφ' : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a t) t)
    (hF : ∀ K : ℝ, ∃ L : NNReal, ∀ t ∈ Ioc a b, LipschitzOnWith L (F t) (Icc (-K) K))
    (hode : ∀ t ∈ Ioc a b, φ' t ≤ F t (φ t))
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → F t (u t x) ≤ u' t x)
    (h0 : ∀ x, φ a ≤ u a x) {t : ℝ} (ht : t ∈ Icc a b) (x : X) : φ t ≤ u t x := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨L, hL⟩ := hF (K + 1)
  set E : ℝ → ℝ := fun s => Real.exp ((L + 1) * (s - a)) with hE
  have hEpos : ∀ s, 0 < E s := fun s => Real.exp_pos _
  have hEd : ∀ s, HasDerivAt E (E s * (L + 1)) s := by
    intro s
    simpa using (((hasDerivAt_id s).sub_const a).const_mul ((L : ℝ) + 1)).exp
  have key : ∀ ε, 0 < ε → ε * E b ≤ 1 → φ t - ε * E t < u t x := by
    intro ε hε hεb
    refine lt_of_touching (φ := fun s => φ s - ε * E s)
      (φ' := fun s => φ' s - ε * (E s * (L + 1))) hu
      (hφ.sub (Continuous.continuousOn (by fun_prop))) hu'
      (fun s hs => (hφ' s hs).sub ((hEd s).const_mul ε).hasDerivWithinAt) ?_ ?_ ht x
    · intro y
      nlinarith [h0 y, hEpos a, mul_pos hε (hEpos a)]
    · intro s hs y heq hm
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
      have hb := abs_le.mp (Real.norm_eq_abs _ ▸ hK s hs')
      have hes : ε * E s ≤ 1 := by
        refine le_trans ?_ hεb
        have : E s ≤ E b := by
          refine Real.exp_le_exp.mpr ?_
          have : (0 : ℝ) ≤ L := L.coe_nonneg
          nlinarith [hs.2]
        nlinarith
      have hpos := mul_pos hε (hEpos s)
      have hd := (hL s hs).dist_le_mul (φ s) ⟨by linarith, by linarith⟩ (φ s - ε * E s)
        ⟨by linarith, by linarith⟩
      rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_pos hpos] at hd
      have := (abs_le.mp hd).2
      have hu'' := hmin s hs y hm
      rw [heq] at hu''
      nlinarith [hode s hs]
  refine le_of_forall_pos_lt_add fun η hη => ?_
  set ε := min (η / E t) (1 / E b) with hεdef
  have hε : 0 < ε := lt_min (div_pos hη (hEpos t)) (one_div_pos.mpr (hEpos b))
  have h1 : ε * E t ≤ η := (le_div_iff₀ (hEpos t)).mp (min_le_left _ _)
  have h2 : ε * E b ≤ 1 := (le_div_iff₀ (hEpos b)).mp (min_le_right _ _)
  linarith [key ε hε h2]

/-- The minimum over the space of a function whose time derivative is nonnegative at its spatial
minima does not decrease. -/
theorem le_of_nonneg {u u' : ℝ → X → ℝ} {a b m : ℝ}
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → 0 ≤ u' t x)
    (h0 : ∀ x, m ≤ u a x) {t : ℝ} (ht : t ∈ Icc a b) (x : X) : m ≤ u t x :=
  le_of_ode (φ := fun _ => m) (φ' := fun _ => 0) (F := fun _ _ => 0) hu continuousOn_const hu'
    (fun s _ => hasDerivWithinAt_const s (Icc a s) m)
    (fun _ => ⟨0, fun _ _ => (LipschitzWith.const 0).lipschitzOnWith⟩) (fun _ _ => le_rfl)
    hmin h0 ht x

/-- The square is Lipschitz on bounded intervals, uniformly in a parameter. -/
theorem exists_lipschitzOnWith_mul_sq (c K : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L (fun r => c * r ^ 2) (Icc (-K) K) := by
  refine ⟨⟨|c| * (2 * |K|), by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  simp only [Real.dist_eq]
  change |c * p ^ 2 - c * q ^ 2| ≤ |c| * (2 * |K|) * |p - q|
  rw [show c * p ^ 2 - c * q ^ 2 = c * (p + q) * (p - q) by ring, abs_mul, abs_mul]
  have : |p + q| ≤ 2 * |K| := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2, le_abs_self K]
  gcongr

/-- If `c u² ≤ ∂u/∂t` at the spatial minima of `u`, `c > 0`, then `u ≥ -1 / (c (t - a))` whatever
the initial values.  For the scalar curvature of a Ricci flow in dimension `n`, `c = 2 / n`. -/
theorem neg_inv_le_of_riccati {u u' : ℝ → X → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → c * u t x ^ 2 ≤ u' t x)
    {t : ℝ} (ht : t ∈ Ioc a b) (x : X) : -1 / (c * (t - a)) ≤ u t x := by
  have hab : a ≤ b := ht.1.le.trans ht.2
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hu
  set δ : ℝ := 1 / (c * (|K| + 1)) with hδdef
  have hK1 : 0 < |K| + 1 := by positivity
  have hδ : 0 < δ := by positivity
  set φ : ℝ → ℝ := fun s => -1 / (c * (s - a + δ)) with hφ
  have hd : ∀ s ∈ Icc a b, HasDerivAt φ (c * φ s ^ 2) s := by
    intro s hs
    have hne : c * (s - a + δ) ≠ 0 := (mul_pos hc (by linarith [hs.1])).ne'
    have h := (hasDerivAt_const s (-1 : ℝ)).div
      ((((hasDerivAt_id' s).sub_const a).add_const δ).const_mul c) hne
    refine h.congr_deriv ?_
    simp only [hφ]
    field_simp
    ring
  have h0 : ∀ y, φ a ≤ u a y := by
    intro y
    have hb := hK (a, y) ⟨left_mem_Icc.mpr hab, mem_univ _⟩
    simp only [uncurry_apply_pair, Real.norm_eq_abs] at hb
    have : φ a = -(|K| + 1) := by
      simp only [hφ, hδdef]
      field_simp
      ring
    rw [this]
    linarith [(abs_le.mp hb).1, le_abs_self K]
  refine le_trans ?_ (le_of_ode (φ := φ) (φ' := fun s => c * φ s ^ 2)
    (F := fun _ r => c * r ^ 2) hu
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hu'
    (fun s hs => (hd s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt)
    (fun K' => (exists_lipschitzOnWith_mul_sq c K').imp fun L hL _ _ => hL)
    (fun _ _ => le_rfl) hmin h0 ⟨ht.1.le, ht.2⟩ x)
  have h1 : 0 < c * (t - a) := mul_pos hc (sub_pos.mpr ht.1)
  simp only [hφ, neg_div]
  exact neg_le_neg (one_div_le_one_div_of_le h1 (by nlinarith))

/-- If `c u² ≤ ∂u/∂t` at the spatial minima of `u` and `u ≥ m > 0` at the initial time, `c > 0`,
then the interval of time is shorter than `1 / (c m)`. -/
theorem mul_sub_lt_one_of_riccati [Nonempty X] {u u' : ℝ → X → ℝ} {a b c m : ℝ} (hc : 0 < c)
    (hm : 0 < m) (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → c * u t x ^ 2 ≤ u' t x)
    (h0 : ∀ x, m ≤ u a x) : c * m * (b - a) < 1 := by
  by_contra! hcon
  have hab : a ≤ b := by
    by_contra! h
    nlinarith [mul_pos hc hm]
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hu
  have hbound : ∀ s ∈ Ico a (a + 1 / (c * m)), m / (1 - c * m * (s - a)) ≤ K := by
    intro s hs
    have hcm : 0 < c * m := mul_pos hc hm
    have hsb : s ≤ b := by
      have : 1 / (c * m) ≤ b - a := by
        rw [div_le_iff₀ hcm]
        linarith
      linarith [hs.2]
    have hpos : ∀ r ≤ s, 0 < 1 - c * m * (r - a) := by
      intro r hr
      have : (s - a) * (c * m) < 1 := by
        rw [← lt_div_iff₀ hcm]
        linarith [hs.2]
      nlinarith
    set φ : ℝ → ℝ := fun r => m / (1 - c * m * (r - a)) with hφ
    have hd : ∀ r ≤ s, HasDerivAt φ (c * φ r ^ 2) r := by
      intro r hr
      have h := (hasDerivAt_const r m).div
        ((((hasDerivAt_id' r).sub_const a).const_mul (c * m)).const_sub 1) (hpos r hr).ne'
      refine h.congr_deriv ?_
      simp only [hφ]
      field_simp
      ring
    have hle := le_of_ode (φ := φ) (φ' := fun r => c * φ r ^ 2) (F := fun _ r => c * r ^ 2)
      (hu.mono (prod_mono (Icc_subset_Icc_right hsb) subset_rfl))
      (fun r hr => (hd r hr.2).continuousAt.continuousWithinAt)
      (fun r hr => hu' r ⟨hr.1, hr.2.trans hsb⟩)
      (fun r hr => (hd r hr.2).hasDerivWithinAt)
      (fun K' => (exists_lipschitzOnWith_mul_sq c K').imp fun L hL _ _ => hL)
      (fun _ _ => le_rfl) (fun r hr => hmin r ⟨hr.1, hr.2.trans hsb⟩)
      (fun y => by simpa [hφ] using h0 y) (right_mem_Icc.mpr hs.1) x
    exact hle.trans ((Real.le_norm_self _).trans
      (hK (s, x) ⟨⟨hs.1, hsb⟩, mem_univ _⟩))
  have hcm : 0 < c * m := mul_pos hc hm
  have hK0 : m ≤ K := by simpa using hbound a ⟨le_rfl, by linarith [one_div_pos.mpr hcm]⟩
  have hKpos : 0 < K := hm.trans_le hK0
  set θ : ℝ := 1 - m / (2 * K) with hθ
  have hθ1 : m / (2 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hs : a + θ / (c * m) ∈ Ico a (a + 1 / (c * m)) := by
    have : 0 < m / (2 * K) := by positivity
    refine ⟨le_add_of_nonneg_right (div_nonneg (by linarith) hcm.le), ?_⟩
    gcongr
    linarith
  have h := hbound _ hs
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hcm.ne', hθ, sub_sub_cancel] at h
  rw [div_div_cancel₀ hm.ne'] at h
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The maximum principle for convex sets: if the field `F t` points into the closed convex set `K`
at its boundary, and at a spatial maximum of each linear function `⟪ν, u⟫` its time derivative is
at most `⟪ν, F t u⟫`, then a `V`-valued `u` that starts in `K` stays in `K`. -/
theorem mem_of_convex {K : Set V} (hKne : K.Nonempty) (hKc : IsClosed K) (hKcv : Convex ℝ K)
    {u u' : ℝ → X → V} {F : ℝ → V → V} {a b : ℝ}
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hF : ∀ R : ℝ, ∃ L : NNReal, ∀ t ∈ Ioc a b, LipschitzOnWith L (F t) (Metric.closedBall 0 R))
    (hKF : ∀ t ∈ Ioc a b, ∀ k ∈ K, ∀ ν : V, (∀ z ∈ K, ⟪ν, z - k⟫ ≤ 0) → ⟪ν, F t k⟫ ≤ 0)
    (hmax : ∀ t ∈ Ioc a b, ∀ (ν : V) x, (∀ y, ⟪ν, u t y⟫ ≤ ⟪ν, u t x⟫) →
      ⟪ν, u' t x⟫ ≤ ⟪ν, F t (u t x)⟫)
    (h0 : ∀ x, u a x ∈ K) {t : ℝ} (ht : t ∈ Icc a b) (x : X) : u t x ∈ K := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hu
  obtain ⟨L, hL⟩ := hF (R + 1)
  set E : ℝ → ℝ := fun s => Real.exp ((L + 1) * (s - a)) with hE
  have hEpos : ∀ s, 0 < E s := fun s => Real.exp_pos _
  have hEd : ∀ s, HasDerivAt E (E s * (L + 1)) s := by
    intro s
    simpa using (((hasDerivAt_id s).sub_const a).const_mul ((L : ℝ) + 1)).exp
  have key : ∀ ε, 0 < ε → ε * E b ≤ 1 → Metric.infDist (u t x) K < ε * E t := by
    intro ε hε hεb
    by_contra hcon
    rw [not_lt] at hcon
    have hDc : Continuous fun s => ε * E s := by fun_prop
    set B : Set (ℝ × X) :=
      {p ∈ Icc a b ×ˢ univ | ε * E p.1 ≤ Metric.infDist (uncurry u p) K} with hB
    have hBc : IsCompact B := by
      refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset ?_ fun p hp => hp.1
      exact (isClosed_Icc.prod isClosed_univ).isClosed_le (hDc.comp continuous_fst).continuousOn
        ((Metric.continuous_infDist_pt K).comp_continuousOn hu)
    obtain ⟨⟨t₀, x₀⟩, hp, hmin⟩ :=
      hBc.exists_isMinOn ⟨(t, x), ⟨ht, mem_univ _⟩, hcon⟩ continuous_fst.continuousOn
    obtain ⟨⟨ht₀, -⟩, hle⟩ := hp
    simp only [uncurry_apply_pair] at hle
    have hat : a < t₀ := lt_of_le_of_ne ht₀.1 fun h => by
      subst h
      rw [Metric.infDist_zero_of_mem (h0 x₀)] at hle
      linarith [mul_pos hε (hEpos a)]
    have ht₀' : t₀ ∈ Ioc a b := ⟨hat, ht₀.2⟩
    have hbefore : ∀ s ∈ Ico a t₀, ∀ y, Metric.infDist (u s y) K < ε * E s := by
      intro s hs y
      by_contra h
      exact hs.2.not_ge (hmin (show (s, y) ∈ B from
        ⟨⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, mem_univ _⟩, not_lt.mp h⟩))
    have hge : ∀ y, Metric.infDist (u t₀ y) K ≤ ε * E t₀ := by
      intro y
      have : NeBot (𝓝[Ico a t₀] t₀) := by
        rw [nhdsWithin_Ico_eq_nhdsLT hat]
        infer_instance
      refine le_of_tendsto_of_tendsto ((Metric.continuous_infDist_pt K).continuousAt.tendsto.comp
        ((hu' t₀ ht₀' y).continuousWithinAt.mono Ico_subset_Icc_self))
        hDc.continuousWithinAt ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hbefore s hs y).le
    have heq : Metric.infDist (u t₀ x₀) K = ε * E t₀ := le_antisymm (hge x₀) hle
    have hDpos : 0 < ε * E t₀ := mul_pos hε (hEpos t₀)
    obtain ⟨k, hk, hkd⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKcv
      (u t₀ x₀)
    have hnormal := (norm_eq_iInf_iff_real_inner_le_zero hKcv hk).mp hkd
    have hdist : ‖u t₀ x₀ - k‖ = ε * E t₀ := by
      rw [← heq, Metric.infDist_eq_iInf, hkd]
      simp [dist_eq_norm]
    set ν := u t₀ x₀ - k with hν
    -- the support function of `K` at `k` bounds the distance from below
    have hsupp : ∀ w : V, ⟪ν, w - k⟫ ≤ ‖ν‖ * Metric.infDist w K := by
      intro w
      have hνpos : 0 < ‖ν‖ := hdist ▸ hDpos
      rw [← div_le_iff₀' hνpos, Metric.le_infDist hKne]
      intro z hz
      rw [div_le_iff₀' hνpos, dist_eq_norm]
      calc ⟪ν, w - k⟫ = ⟪ν, w - z⟫ + ⟪ν, z - k⟫ := by
            rw [← inner_add_right, sub_add_sub_cancel]
        _ ≤ ⟪ν, w - z⟫ + 0 := add_le_add le_rfl (hnormal z hz)
        _ ≤ ‖ν‖ * ‖w - z‖ := by
          rw [add_zero]
          exact real_inner_le_norm _ _
    have hxmax : ∀ y, ⟪ν, u t₀ y⟫ ≤ ⟪ν, u t₀ x₀⟫ := by
      intro y
      have h1 := hsupp (u t₀ y)
      have h2 : ‖ν‖ * Metric.infDist (u t₀ y) K ≤ ‖ν‖ * ‖ν‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [hdist]
        exact hge y
      have h3 : ⟪ν, u t₀ x₀ - k⟫ = ‖ν‖ * ‖ν‖ := by rw [← hν, real_inner_self_eq_norm_mul_norm]
      rw [inner_sub_right] at h1 h3
      linarith
    have hub : ‖u t₀ x₀‖ ≤ R := hR (t₀, x₀) ⟨ht₀, mem_univ _⟩
    have hD1 : ε * E t₀ ≤ 1 := by
      refine le_trans ?_ hεb
      have : E t₀ ≤ E b := by
        refine Real.exp_le_exp.mpr ?_
        have : (0 : ℝ) ≤ L := L.coe_nonneg
        nlinarith [ht₀.2]
      nlinarith
    have hkb : ‖k‖ ≤ R + 1 := by
      have : ‖k‖ ≤ ‖u t₀ x₀‖ + ‖ν‖ := by
        calc ‖k‖ = ‖u t₀ x₀ - ν‖ := by rw [hν, sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      linarith [hdist]
    have hFd : ⟪ν, F t₀ (u t₀ x₀)⟫ ≤ L * (‖ν‖ * ‖ν‖) := by
      have hd := (hL t₀ ht₀').dist_le_mul (u t₀ x₀) (mem_closedBall_zero_iff.mpr (by linarith)) k
        (mem_closedBall_zero_iff.mpr hkb)
      rw [dist_eq_norm, dist_eq_norm, ← hν] at hd
      have h1 : ⟪ν, F t₀ (u t₀ x₀) - F t₀ k⟫ ≤ ‖ν‖ * (L * ‖ν‖) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
      rw [inner_sub_right] at h1
      nlinarith [hKF t₀ ht₀' k hk ν hnormal]
    set f : ℝ → ℝ := fun s => ‖ν‖ * (ε * E s) - ⟪ν, u s x₀ - k⟫ with hf
    have hfd : HasDerivWithinAt f (‖ν‖ * (ε * (E t₀ * (L + 1))) - ⟪ν, u' t₀ x₀⟫)
        (Icc a t₀) t₀ := by
      have hin : HasDerivWithinAt (fun s => ⟪ν, u s x₀ - k⟫) ⟪ν, u' t₀ x₀⟫ (Icc a t₀) t₀ :=
        (innerSL ℝ ν).hasFDerivAt.comp_hasDerivWithinAt t₀ ((hu' t₀ ht₀' x₀).sub_const k)
      exact ((((hEd t₀).const_mul ε).const_mul ‖ν‖).hasDerivWithinAt).sub hin
    obtain ⟨s, hs, hneg⟩ := exists_lt_zero_of_hasDerivWithinAt_pos hat hfd
      (by
        have hsq : ‖ν‖ * (ε * (E t₀ * (L + 1))) = ‖ν‖ * ‖ν‖ * (L + 1) := by rw [hdist]; ring
        have hνsq : 0 < ‖ν‖ * ‖ν‖ := hdist ▸ mul_pos hDpos hDpos
        nlinarith [hmax t₀ ht₀' ν x₀ hxmax])
      (by simp only [hf]; rw [← hν, real_inner_self_eq_norm_mul_norm, hdist]; ring)
    have := hsupp (u s x₀)
    have h2 : ‖ν‖ * Metric.infDist (u s x₀) K ≤ ‖ν‖ * (ε * E s) :=
      mul_le_mul_of_nonneg_left (hbefore s hs x₀).le (norm_nonneg _)
    simp only [hf] at hneg
    linarith
  rw [hKc.mem_iff_infDist_zero hKne]
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_) Metric.infDist_nonneg
  set ε := min (η / E t) (1 / E b) with hεdef
  have hε : 0 < ε := lt_min (div_pos hη (hEpos t)) (one_div_pos.mpr (hEpos b))
  have h1 : ε * E t ≤ η := (le_div_iff₀ (hEpos t)).mp (min_le_left _ _)
  have h2 : ε * E b ≤ 1 := (le_div_iff₀ (hEpos b)).mp (min_le_right _ _)
  linarith [key ε hε h2]

end MaximumPrinciple

section SecondDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a local minimum of a function that is twice continuously differentiable, the second
derivative is positive semidefinite. -/
theorem IsLocalMin.fderiv_fderiv_nonneg {f : E → ℝ} {c : E} (hf : ContDiffAt ℝ 2 f c)
    (hmin : IsLocalMin f c) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) c v v := by
  set g : ℝ → ℝ := fun t => -f (c + t • v) with hg
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add c
  have htend : Tendsto (fun t : ℝ => c + t • v) (𝓝 0) (𝓝 c) := by
    simpa using (hline 0).continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g (-(fderiv ℝ f (c + t • v) v)) t := by
    filter_upwards [htend.eventually (hf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).neg
  have hd2 : HasDerivAt (fun t : ℝ => -(fderiv ℝ f (c + t • v) v))
      (-(fderiv ℝ (fderiv ℝ f) c v v)) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) c) c :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (c + t • v)) (fderiv ℝ (fderiv ℝ f) c v) 0 :=
      h1.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h2).neg
  have hmax : IsLocalMax g 0 := by
    filter_upwards [htend.eventually hmin] with t ht
    simpa [hg] using ht
  linarith [(hmax.eq_zero_and_nonpos_of_hasDerivAt hev hd2).2]

/-- At a local minimum the trace of the second derivative against a positive semidefinite matrix
of coefficients, in any finite family of vectors, is nonnegative: an elliptic operator without
zeroth order term is nonnegative there. -/
theorem IsLocalMin.sum_mul_fderiv_fderiv_nonneg {ι : Type*} [Fintype ι] {f : E → ℝ} {c : E}
    (hf : ContDiffAt ℝ 2 f c) (hmin : IsLocalMin f c) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : ι → E) : 0 ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) c (v i) (v j) := by
  obtain ⟨m, w, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have : (∑ i, ∑ j, (∑ k, Matrix.vecMulVec (w k) (star (w k))) i j *
      fderiv ℝ (fderiv ℝ f) c (v i) (v j)) =
      ∑ k, fderiv ℝ (fderiv ℝ f) c (∑ i, w k i • v i) (∑ j, w k j • v j) := by
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact Finset.sum_nonneg fun k _ => hmin.fderiv_fderiv_nonneg hf _

end SecondDerivative
