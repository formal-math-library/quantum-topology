/-
Uniform estimates for periodic functions and periodic curves of class C¹ on the real line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform estimates for periodic curves

A continuous function on the real line with a positive period attains its bounds on one period,
so pointwise positivity becomes a uniform lower bound.  This file collects the statements of this
kind that are used for closed curves given as periodic maps `ℝ → F`:

* `Reidemeister.exists_pos_forall_le_of_isCompact` and its periodic forms in one, two and three
  real variables: a continuous function that is positive on a closed set invariant under the
  period lattice is bounded below by a positive constant there.
* `Reidemeister.exists_modulus_of_periodic`: a continuous periodic function is uniformly
  continuous.
* `Reidemeister.exists_le_norm_deriv`, `Reidemeister.exists_norm_deriv_le`: the speed of a periodic
  curve of class `C¹` with nowhere vanishing derivative is bounded below and above.
* `Reidemeister.norm_sub_sub_smul_deriv_le`: a curve is close to its tangent line, in terms of a
  modulus of continuity of its derivative; `Reidemeister.norm_sub_sub_smul_deriv_le_of_lipschitz`
  and `Reidemeister.le_norm_sub_of_lipschitz` are the same for a Lipschitz-small perturbation of
  the curve.
-/

open Set Filter Topology

namespace Reidemeister

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every real number has a translate by a multiple of the period `T > 0` in `[0, T)`. -/
theorem exists_int_sub_mem_Ico {T : ℝ} (hT : 0 < T) (u : ℝ) : ∃ k : ℤ, u - k * T ∈ Ico 0 T := by
  refine ⟨⌊u / T⌋, ?_, ?_⟩
  · have h2 : (⌊u / T⌋ : ℝ) * T ≤ u := by
      calc (⌊u / T⌋ : ℝ) * T ≤ u / T * T := by gcongr; exact Int.floor_le (u / T)
        _ = u := by field_simp
    linarith
  · have h2 : u < ((⌊u / T⌋ : ℝ) + 1) * T := by
      calc u = u / T * T := by field_simp
        _ < ((⌊u / T⌋ : ℝ) + 1) * T := by gcongr; exact Int.lt_floor_add_one (u / T)
    linarith

/-- A family of properties of a positive real number, indexed by a finite type, each of which
holds for all small enough numbers, holds simultaneously for some positive number. -/
theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] {Q : ι → ℝ → Prop}
    (hQ : ∀ i, ∃ δ > 0, ∀ δ', 0 < δ' → δ' ≤ δ → Q i δ') : ∃ δ > 0, ∀ i, Q i δ := by
  have h1 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q i δ := fun i => by
    obtain ⟨δ, hδ, h⟩ := hQ i
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ' using h δ' hδ'.1 hδ'.2
  obtain ⟨δ, hδ, hpos⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨δ, hpos, hδ⟩

/-- A continuous function that is positive on a closed set `S` is bounded below on `S` by a
positive constant, provided that every point of `S` can be moved into a fixed compact set without
leaving `S` and without changing the value of the function. -/
theorem exists_pos_forall_le_of_isCompact {X : Type*} [TopologicalSpace X] {K S : Set X}
    (hK : IsCompact K) (hS : IsClosed S) {g : X → ℝ} (hg : Continuous g)
    (hpos : ∀ x ∈ S, 0 < g x) (hmove : ∀ x ∈ S, ∃ y ∈ K ∩ S, g y = g x) :
    ∃ c > 0, ∀ x ∈ S, c ≤ g x := by
  rcases (K ∩ S).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    obtain ⟨y, hy, -⟩ := hmove x hx
    rw [h] at hy
    exact absurd hy (Set.notMem_empty y)
  · obtain ⟨y, hy, hmin⟩ := (hK.inter_right hS).exists_isMinOn h hg.continuousOn
    refine ⟨g y, hpos y hy.2, fun x hx => ?_⟩
    obtain ⟨x', hx', hgx⟩ := hmove x hx
    rw [← hgx]
    exact hmin hx'

/-- A continuous positive function on the real line with a positive period is bounded below by a
positive constant. -/
theorem exists_pos_forall_le_of_periodic {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g T) (hpos : ∀ x, 0 < g x) : ∃ c > 0, ∀ x, c ≤ g x := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_le_of_isCompact (S := univ) (isCompact_Icc (a := 0) (b := T))
    isClosed_univ hg (fun x _ => hpos x) (fun x _ => by
      obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT x
      exact ⟨x - k * T, ⟨Ico_subset_Icc_self hk, mem_univ _⟩, hper.sub_int_mul_eq k⟩)
  exact ⟨c, hc, fun x => h x (mem_univ x)⟩

/-- A continuous function of two real variables that is positive on a closed set `S` is bounded
below on `S` by a positive constant, if `S` and the function are invariant under the translations
by multiples of a period `T > 0` in each variable. -/
theorem exists_pos_forall_le_of_periodic₂ {T : ℝ} (hT : 0 < T) {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hpos : ∀ x ∈ S, 0 < g x)
    (hshift : ∀ x ∈ S, ∀ k l : ℤ,
      (x.1 - k * T, x.2 - l * T) ∈ S ∧ g (x.1 - k * T, x.2 - l * T) = g x) :
    ∃ c > 0, ∀ x ∈ S, c ≤ g x := by
  refine exists_pos_forall_le_of_isCompact
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))
    hS hg hpos fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT x.1
  obtain ⟨l, hl⟩ := exists_int_sub_mem_Ico hT x.2
  exact ⟨(x.1 - k * T, x.2 - l * T),
    ⟨⟨Ico_subset_Icc_self hk, Ico_subset_Icc_self hl⟩, (hshift x hx k l).1⟩, (hshift x hx k l).2⟩

/-- A continuous function of three real variables that is positive on a closed set `S` is bounded
below on `S` by a positive constant, if `S` and the function are invariant under the translations
by multiples of a period `T > 0` in each variable. -/
theorem exists_pos_forall_le_of_periodic₃ {T : ℝ} (hT : 0 < T) {S : Set (ℝ × ℝ × ℝ)}
    (hS : IsClosed S) {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) (hpos : ∀ x ∈ S, 0 < g x)
    (hshift : ∀ x ∈ S, ∀ k l m : ℤ, (x.1 - k * T, x.2.1 - l * T, x.2.2 - m * T) ∈ S ∧
      g (x.1 - k * T, x.2.1 - l * T, x.2.2 - m * T) = g x) :
    ∃ c > 0, ∀ x ∈ S, c ≤ g x := by
  refine exists_pos_forall_le_of_isCompact
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T))))
    hS hg hpos fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT x.1
  obtain ⟨l, hl⟩ := exists_int_sub_mem_Ico hT x.2.1
  obtain ⟨m, hm⟩ := exists_int_sub_mem_Ico hT x.2.2
  exact ⟨(x.1 - k * T, x.2.1 - l * T, x.2.2 - m * T),
    ⟨⟨Ico_subset_Icc_self hk, Ico_subset_Icc_self hl, Ico_subset_Icc_self hm⟩,
      (hshift x hx k l m).1⟩, (hshift x hx k l m).2⟩

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → F} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h : (fun y => f (y + T)) = f := funext hper
  rw [← deriv_comp_add_const, h]

/-- A continuous periodic function on the real line is uniformly continuous: for every `ε > 0`
there is `δ > 0` such that the values at two points at distance at most `δ` differ by at most
`ε`. -/
theorem exists_modulus_of_periodic {F : Type*} [NormedAddCommGroup F] {T : ℝ} (hT : 0 < T) {g : ℝ → F} (hg : Continuous g)
    (hper : Function.Periodic g T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, |x - y| ≤ δ → ‖g x - g y‖ ≤ ε := by
  have huc := (isCompact_Icc (a := -T) (b := 2 * T)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
  refine ⟨min δ T, lt_min hδ hT, fun x y hxy => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT x
  have hxy' := abs_le.1 (hxy.trans (min_le_right _ _))
  have h1 : x - k * T ∈ Icc (-T) (2 * T) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have h2 : y - k * T ∈ Icc (-T) (2 * T) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have h3 : dist (x - k * T) (y - k * T) ≤ δ := by
    rw [Real.dist_eq]
    have : x - k * T - (y - k * T) = x - y := by ring
    rw [this]
    exact hxy.trans (min_le_left _ _)
  have := h _ h1 _ h2 h3
  rwa [dist_eq_norm, hper.sub_int_mul_eq, hper.sub_int_mul_eq] at this

/-- The speed of a periodic curve of class `C¹` with nowhere vanishing derivative is bounded below
by a positive constant. -/
theorem exists_le_norm_deriv {T : ℝ} (hT : 0 < T) {f : ℝ → F} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f T) (hne : ∀ t, deriv f t ≠ 0) : ∃ μ > 0, ∀ t, μ ≤ ‖deriv f t‖ :=
  exists_pos_forall_le_of_periodic hT hf.continuous_deriv_one.norm
    (fun x => by simp only [periodic_deriv hper x]) fun t => norm_pos_iff.2 (hne t)

/-- The speed of a periodic curve of class `C¹` is bounded above. -/
theorem exists_norm_deriv_le {T : ℝ} (hT : 0 < T) {f : ℝ → F} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f T) : ∃ M > 0, ∀ t, ‖deriv f t‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hf.continuous_deriv_one.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun t => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT t
  rw [← (periodic_deriv hper).sub_int_mul_eq k]
  exact (hC _ (Ico_subset_Icc_self hk)).trans (le_max_left _ _)

/-- A differentiable curve stays close to its tangent line at `s`: if the derivative varies by at
most `ε` over distances at most `δ`, then for `x`, `y` within `δ` of `s` the chord from `f y` to
`f x` differs from `(x - y) • deriv f s` by at most `ε * |x - y|`. -/
theorem norm_sub_sub_smul_deriv_le {f : ℝ → F} (hf : Differentiable ℝ f) {δ ε : ℝ}
    (hδ : ∀ x y, |x - y| ≤ δ → ‖deriv f x - deriv f y‖ ≤ ε) {s x y : ℝ} (hx : |x - s| ≤ δ)
    (hy : |y - s| ≤ δ) : ‖f x - f y - (x - y) • deriv f s‖ ≤ ε * |x - y| := by
  have hd : ∀ u, HasDerivAt (fun u => f u - u • deriv f s) (deriv f u - deriv f s) u := fun u => by
    have h1 := (hf u).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => u • deriv f s) ((1 : ℝ) • deriv f s) u :=
      (hasDerivAt_id u).smul_const (deriv f s)
    rw [one_smul] at h2
    exact h1.sub h2
  have key := (convex_Icc (s - δ) (s + δ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun u => f u - u • deriv f s) (C := ε) (fun u _ => (hd u).differentiableAt)
    (fun u hu => by
      rw [(hd u).deriv]
      exact hδ u s (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    (x := y) (y := x) ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩
    ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  have e : f x - x • deriv f s - (f y - y • deriv f s) = f x - f y - (x - y) • deriv f s := by
    rw [sub_smul]
    abel
  rwa [e, Real.norm_eq_abs] at key

/-- The tangent line estimate for a perturbation `P` of the curve `f` whose difference from `f`
has Lipschitz constant `ε₁`. -/
theorem norm_sub_sub_smul_deriv_le_of_lipschitz {f P : ℝ → F} (hf : Differentiable ℝ f)
    {δ ε ε₁ : ℝ} (hδ : ∀ x y, |x - y| ≤ δ → ‖deriv f x - deriv f y‖ ≤ ε)
    (hP : ∀ u v, ‖(P u - f u) - (P v - f v)‖ ≤ ε₁ * |u - v|) {s x y : ℝ} (hx : |x - s| ≤ δ)
    (hy : |y - s| ≤ δ) : ‖P x - P y - (x - y) • deriv f s‖ ≤ (ε + ε₁) * |x - y| := by
  have h1 := norm_sub_sub_smul_deriv_le hf hδ hx hy
  have h2 := hP x y
  have e : P x - P y - (x - y) • deriv f s =
      (f x - f y - (x - y) • deriv f s) + ((P x - f x) - (P y - f y)) := by abel
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- A Lipschitz-small perturbation `P` of a curve `f` with speed at least `μ` does not contract
short chords by more than the factor `μ - ε - ε₁`. -/
theorem le_norm_sub_of_lipschitz {f P : ℝ → F} (hf : Differentiable ℝ f) {δ ε ε₁ μ : ℝ}
    (hδ : ∀ x y, |x - y| ≤ δ → ‖deriv f x - deriv f y‖ ≤ ε)
    (hP : ∀ u v, ‖(P u - f u) - (P v - f v)‖ ≤ ε₁ * |u - v|) (hμ : ∀ t, μ ≤ ‖deriv f t‖)
    {x y : ℝ} (hxy : |x - y| ≤ δ) : (μ - ε - ε₁) * |x - y| ≤ ‖P x - P y‖ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hxy
  have h1 := norm_sub_sub_smul_deriv_le_of_lipschitz (s := y) (x := x) (y := y) hf hδ hP hxy
    (by simpa using hδ0)
  have h2 : μ * |x - y| ≤ ‖(x - y) • deriv f y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hμ y) (abs_nonneg _)
  have h3 : ‖(x - y) • deriv f y‖ ≤ ‖P x - P y‖ + ‖P x - P y - (x - y) • deriv f y‖ := by
    have := norm_sub_le (P x - P y) (P x - P y - (x - y) • deriv f y)
    rwa [sub_sub_cancel] at this
  nlinarith

end Reidemeister
