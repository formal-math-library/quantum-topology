/-
Pairs of small depth of a family of space curves near a cusp of the projection.
-/
import Canon.Lemmas.Tangle.DefectFinite

/-!
# Pairs of small depth near a cusp

A pair of depth `h > 0` of a space curve is a pair of parameters `(s, t)` such that the point of
parameter `s` lies at the distance `h` in front of the point of parameter `t`, over the same
point of the `(x, z)`-plane: `γ s = γ t + h • (0, -1, 0)`.

* `TangleB.exists_depth_window`: for a smooth family of space curves whose member of time `e`
  projects with a single cusp, pairs of small depth occur only at times different from `e`, and
  then only with both parameters near the cusp.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

namespace DepthWindow

/-- Two points of which one lies at a positive depth in front of the other have the same
projection and are different. -/
theorem proj_eq_and_ne {p q : ℝ × ℝ × ℝ} {h : ℝ} (hh : 0 < h)
    (hp : p = q + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) : proj p = proj q ∧ p ≠ q := by
  refine ⟨by rw [hp]; simp [proj], fun hpq => ?_⟩
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hpq.symm.trans hp)
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_neg,
    mul_one, left_eq_add, neg_eq_zero] at h2
  exact hh.ne' h2

/-- Near a parameter at which the projected velocity of the curve of time `e` does not vanish,
the curves of the nearby times have no pair of positive depth. -/
theorem eventually_ne_of_deriv_ne_zero {γ : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) {e s : ℝ}
    (h0 : deriv (fun τ => proj (γ e τ)) s ≠ 0) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (e, s, s), ∀ h > (0 : ℝ),
      γ w.1 w.2.1 ≠ γ w.1 w.2.2 + h • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have hproj : ContDiff ℝ 1 fun p : ℝ × ℝ => proj (γ p.1 p.2) :=
    (projL.contDiff.comp hγ).of_le (by simp)
  filter_upwards [eventually_eq_of_deriv_ne_zero (γ := fun u τ => proj (γ u τ)) hproj h0]
    with w hw h hh hp
  obtain ⟨h1, h2⟩ := proj_eq_and_ne hh hp
  exact h2 (by rw [hw h1])

end DepthWindow

/-- WINDOW. A smooth family of space curves, a compact set `P` of pairs of parameters on which
the curve of time `e` is injective, the projection of that curve having its only cusp (on the
diagonal of `P`) at `t₀` and being injective near `t₀`.  Then there is a depth `h₀ > 0` such
that the curve of time `e` has no pair in `P` of depth at most `h₀`, and for every `r > 0` and
all times close to `e` the pairs in `P` of depth at most `h₀` have both parameters within `r`
of `t₀`. -/
theorem exists_depth_window {γ : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) {e t₀ : ℝ} {P : Set (ℝ × ℝ)}
    (hP : IsCompact P) (hinj : ∀ z ∈ P, γ e z.1 = γ e z.2 → z.1 = z.2)
    (hcusp : ∀ s, (s, s) ∈ P → deriv (fun τ => proj (γ e τ)) s = 0 → s = t₀)
    {δ : ℝ} (hδ : 0 < δ) (hwin : InjOn (fun τ => proj (γ e τ)) (Icc (t₀ - δ) (t₀ + δ))) :
    ∃ h₀ > (0 : ℝ), (∀ z ∈ P, ∀ h ∈ Ioc 0 h₀,
        γ e z.1 ≠ γ e z.2 + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∧
      ∀ r > 0, ∀ᶠ u in 𝓝 e, ∀ z ∈ P, ∀ h ∈ Ioc 0 h₀,
        γ u z.1 = γ u z.2 + h • ((0, -1, 0) : ℝ × ℝ × ℝ) →
          |z.1 - t₀| < r ∧ |z.2 - t₀| < r := by
  have hc : ∀ {X : Type} [TopologicalSpace X] {f g : X → ℝ}, Continuous f → Continuous g →
      Continuous fun x => γ (f x) (g x) := fun hf hg => hγ.continuous.comp (hf.prodMk hg)
  -- the time `e`: no pair of small depth
  have key : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ P, 0 < h →
      γ e z.1 ≠ γ e z.2 + h • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
    refine hP.eventually_forall_of_forall_eventually fun z hz => ?_
    by_cases heq : γ e z.1 = γ e z.2
    · have hz12 := hinj z hz heq
      obtain ⟨s, t⟩ := z
      simp only at hz12
      subst hz12
      by_cases h0 : deriv (fun τ => proj (γ e τ)) s = 0
      · have hs := hcusp s hz h0
        have hmem : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), (s, s)),
            w.2.1 ∈ Ioo (t₀ - δ) (t₀ + δ) ∧ w.2.2 ∈ Ioo (t₀ - δ) (t₀ + δ) := by
          have h1 : Continuous fun w : ℝ × ℝ × ℝ => w.2.1 := by fun_prop
          have h2 : Continuous fun w : ℝ × ℝ × ℝ => w.2.2 := by fun_prop
          have hm : s ∈ Ioo (t₀ - δ) (t₀ + δ) := by rw [hs]; constructor <;> linarith
          exact (h1.continuousAt.eventually (isOpen_Ioo.mem_nhds hm)).and
            (h2.continuousAt.eventually (isOpen_Ioo.mem_nhds hm))
        filter_upwards [hmem] with w hw hpos hp
        obtain ⟨h1, h2⟩ := DepthWindow.proj_eq_and_ne hpos hp
        exact h2 (by rw [hwin (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hw.2) h1])
      · have hten : Tendsto (fun w : ℝ × ℝ × ℝ => (e, w.2)) (𝓝 ((0 : ℝ), (s, s)))
            (𝓝 (e, (s, s))) :=
          (show Continuous fun w : ℝ × ℝ × ℝ => (e, w.2) by fun_prop).continuousAt
        filter_upwards [hten.eventually (DepthWindow.eventually_ne_of_deriv_ne_zero hγ h0)]
          with w hw hpos
        exact hw _ hpos
    · have h1 : Continuous fun w : ℝ × ℝ × ℝ => γ e w.2.1 :=
        hc continuous_const (by fun_prop)
      have h2 : Continuous fun w : ℝ × ℝ × ℝ =>
          γ e w.2.2 + w.1 • ((0, -1, 0) : ℝ × ℝ × ℝ) :=
        (hc continuous_const (by fun_prop)).add (by fun_prop)
      have hne : γ e z.1 ≠ γ e z.2 + (0 : ℝ) • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
        rwa [zero_smul, add_zero]
      filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (x := ((0 : ℝ), z)) hne] with w hw _
      exact hw
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 key
  have hstep : ∀ z ∈ P, ∀ h ∈ Ioc 0 (η / 2),
      γ e z.1 ≠ γ e z.2 + h • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
    intro z hz h hh
    refine H ?_ z hz hh.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    linarith [hh.2]
  refine ⟨η / 2, by positivity, hstep, fun r hr => ?_⟩
  -- the nearby times: the pairs of small depth are near the cusp
  have hK : IsCompact (P ×ˢ Icc (0 : ℝ) (η / 2)) := hP.prod isCompact_Icc
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := e)
    (P := fun u y => 0 < y.2 → γ u y.1.1 = γ u y.1.2 + y.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) →
      |y.1.1 - t₀| < r ∧ |y.1.2 - t₀| < r) ?_
  · filter_upwards [hev] with u hu z hz h hh hp
    exact hu (z, h) ⟨hz, hh.1.le, hh.2⟩ hh.1 hp
  · rintro ⟨z, h⟩ ⟨hz, hh⟩
    by_cases hpair : γ e z.1 = γ e z.2 + h • ((0, -1, 0) : ℝ × ℝ × ℝ)
    · have h0 : h = 0 := by
        by_contra hne
        exact hstep z hz h ⟨lt_of_le_of_ne hh.1 (Ne.symm hne), hh.2⟩ hpair
      subst h0
      rw [zero_smul, add_zero] at hpair
      have hz12 := hinj z hz hpair
      obtain ⟨s, t⟩ := z
      simp only at hz12
      subst hz12
      by_cases hd0 : deriv (fun τ => proj (γ e τ)) s = 0
      · have hs := hcusp s hz hd0
        have h1 : Continuous fun w : ℝ × (ℝ × ℝ) × ℝ => |w.2.1.1 - t₀| := by fun_prop
        have h2 : Continuous fun w : ℝ × (ℝ × ℝ) × ℝ => |w.2.1.2 - t₀| := by fun_prop
        have hm : |s - t₀| < r := by rw [hs, sub_self, abs_zero]; exact hr
        filter_upwards [h1.continuousAt.eventually (isOpen_Iio.mem_nhds hm),
          h2.continuousAt.eventually (isOpen_Iio.mem_nhds hm)] with w hw1 hw2 _ _
        exact ⟨hw1, hw2⟩
      · have hten : Tendsto (fun w : ℝ × (ℝ × ℝ) × ℝ => (w.1, w.2.1))
            (𝓝 (e, ((s, s), (0 : ℝ)))) (𝓝 (e, (s, s))) :=
          (show Continuous fun w : ℝ × (ℝ × ℝ) × ℝ => (w.1, w.2.1) by fun_prop).continuousAt
        filter_upwards [hten.eventually (DepthWindow.eventually_ne_of_deriv_ne_zero hγ hd0)]
          with w hw hpos hp
        exact absurd hp (hw w.2.2 hpos)
    · have h1 : Continuous fun w : ℝ × (ℝ × ℝ) × ℝ => γ w.1 w.2.1.1 :=
        hc (by fun_prop) (by fun_prop)
      have h2 : Continuous fun w : ℝ × (ℝ × ℝ) × ℝ =>
          γ w.1 w.2.1.2 + w.2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) :=
        (hc (by fun_prop) (by fun_prop)).add (by fun_prop)
      filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (x := (e, (z, h))) hpair] with w hw _ hp
      exact absurd hp hw

end TangleB
