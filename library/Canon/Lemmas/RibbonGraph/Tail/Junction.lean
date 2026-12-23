/-
Curves spliced by a smooth step, for curves that depend on a parameter.
-/
import Canon.Lemmas.RibbonGraph.Tail.Step
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# Spliced curves that depend on a parameter

Two curves `g x` and `c x` that depend on a parameter `x` of a topological space are spliced by
the smooth step between the times `δ` and `2 * δ` (`RibbonGraphB.spliced`). If the curves, their
velocities and two framings are continuous in the parameter and the time at a parameter `x₀` and
the time `0`, and at `x₀` the two velocities at the time `0` cross a plane in the same
direction, along a second plane that the framings cross, then one window and all small widths
serve all parameters near `x₀`: the spliced curves cross the first plane monotonically in the
window and their spliced framings are not tangent to them
(`RibbonGraphB.eventually_spliced_mono_frame`). The spliced curves stay near the common starting
point (`RibbonGraphB.eventually_dist_spliced_lt`), and curves that miss a point keep a distance
from it (`RibbonGraphB.eventually_forall_le_dist_of_isCompact`,
`RibbonGraphB.eventually_forall_le_dist`, `RibbonGraphB.eventually_forall_eq_of_dist_lt`).
-/

open Set Filter
open scoped Topology

namespace RibbonGraphB

/-- The curves `g` and `c` spliced by the smooth step between the times `δ` and `2 * δ`: the
curve `g` up to the time `δ` and the curve `c` from the time `2 * δ` on. -/
noncomputable def spliced {E : Type*} [AddCommGroup E] [Module ℝ E] (δ : ℝ) (g c : ℝ → E)
    (t : ℝ) : E :=
  g t + smoothStep δ (2 * δ) t • (c t - g t)

/-- From the time `2 * δ` on the spliced curve is the curve `c`. -/
theorem spliced_of_ge {E : Type*} [AddCommGroup E] [Module ℝ E] {δ : ℝ} (hδ : 0 < δ)
    (g c : ℝ → E) {t : ℝ} (ht : 2 * δ ≤ t) : spliced δ g c t = c t := by
  rw [spliced, smoothStep_of_ge (by linarith) ht, one_smul, add_sub_cancel]

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- **One window for the spliced curves of all nearby parameters.** Let the curves `g x`, `c x`
and the framings `gF x`, `cF x` depend on a parameter `x`, and let `φ x`, `ψ x` be linear forms,
such that the values of the forms on the velocities and on the framings are continuous in the
parameter and the time at `(x₀, 0)`. Suppose that at `x₀` and the time `0` the form `φ` takes
one positive value on the two velocities, the form `ψ` vanishes on the two velocities and is
positive on the two framings. Then there is a window `η₁` such that for all parameters `x` near
`x₀` at which the curves are differentiable and start at one point, and all widths `δ` with
`2 * δ ≤ η₁`, the form `φ x` is positive on the velocity of the spliced curve in the window, and
on the arc of the splice the spliced framing is not tangent to the spliced curve. -/
theorem eventually_spliced_mono_frame {g c gF cF : X → ℝ → ℝ × ℝ × ℝ}
    {φ ψ : X → (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (h1 : ContinuousAt (fun z : X × ℝ => φ z.1 (deriv (g z.1) z.2)) (x₀, 0))
    (h2 : ContinuousAt (fun z : X × ℝ => φ z.1 (deriv (c z.1) z.2)) (x₀, 0))
    (h3 : ContinuousAt (fun z : X × ℝ => ψ z.1 (deriv (g z.1) z.2)) (x₀, 0))
    (h4 : ContinuousAt (fun z : X × ℝ => ψ z.1 (deriv (c z.1) z.2)) (x₀, 0))
    (h5 : ContinuousAt (fun z : X × ℝ => ψ z.1 (gF z.1 z.2)) (x₀, 0))
    (h6 : ContinuousAt (fun z : X × ℝ => ψ z.1 (cF z.1 z.2)) (x₀, 0))
    (h7 : ContinuousAt (fun z : X × ℝ => φ z.1 (gF z.1 z.2)) (x₀, 0))
    (h8 : ContinuousAt (fun z : X × ℝ => φ z.1 (cF z.1 z.2)) (x₀, 0))
    (hφg : 0 < φ x₀ (deriv (g x₀) 0)) (hφc : φ x₀ (deriv (c x₀) 0) = φ x₀ (deriv (g x₀) 0))
    (hψg : ψ x₀ (deriv (g x₀) 0) = 0) (hψc : ψ x₀ (deriv (c x₀) 0) = 0)
    (hψgF : 0 < ψ x₀ (gF x₀ 0)) (hψcF : 0 < ψ x₀ (cF x₀ 0)) :
    ∃ η₁ > 0, ∀ᶠ x in 𝓝 x₀, Differentiable ℝ (g x) → Differentiable ℝ (c x) → g x 0 = c x 0 →
      ∀ δ, 0 < δ → 2 * δ ≤ η₁ →
        (∀ t ∈ Icc (-η₁) η₁, 0 < φ x (deriv (spliced δ (g x) (c x)) t)) ∧
        ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ
          ![deriv (spliced δ (g x) (c x)) t, spliced δ (gF x) (cF x) t] := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothStep_le
  -- the constants
  set m : ℝ := φ x₀ (deriv (g x₀) 0) / 4 with hm
  have hm0 : 0 < m := by positivity
  set ψ₀ : ℝ := min (ψ x₀ (gF x₀ 0)) (ψ x₀ (cF x₀ 0)) with hψ₀
  have hψ₀0 : 0 < ψ₀ := lt_min hψgF hψcF
  set F₀ : ℝ := max |φ x₀ (gF x₀ 0)| |φ x₀ (cF x₀ 0)| + 1 with hF₀
  have hF₀0 : 0 < F₀ := by positivity
  set ε₁ : ℝ := ψ₀ * m / (2 * (1 + 4 * M) * F₀) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  -- the window
  have e1 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), 3 * m < φ z.1 (deriv (g z.1) z.2) :=
    h1.tendsto.eventually_const_lt (show 3 * m < φ x₀ (deriv (g x₀) 0) by rw [hm]; linarith)
  have e2 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), 3 * m < φ z.1 (deriv (c z.1) z.2) :=
    h2.tendsto.eventually_const_lt (show 3 * m < φ x₀ (deriv (c x₀) 0) by
      rw [hφc, hm]; linarith)
  have e3 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)),
      |φ z.1 (deriv (c z.1) z.2) - φ z.1 (deriv (g z.1) z.2)| < m / (2 * M) := by
    refine (h2.sub h1).abs.tendsto.eventually_lt_const ?_
    show |φ x₀ (deriv (c x₀) 0) - φ x₀ (deriv (g x₀) 0)| < m / (2 * M)
    rw [hφc, sub_self, abs_zero]
    positivity
  have e4 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), |ψ z.1 (deriv (g z.1) z.2)| < ε₁ := by
    refine h3.abs.tendsto.eventually_lt_const ?_
    show |ψ x₀ (deriv (g x₀) 0)| < ε₁
    rw [hψg, abs_zero]
    exact hε₁0
  have e5 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), |ψ z.1 (deriv (c z.1) z.2)| < ε₁ := by
    refine h4.abs.tendsto.eventually_lt_const ?_
    show |ψ x₀ (deriv (c x₀) 0)| < ε₁
    rw [hψc, abs_zero]
    exact hε₁0
  have e6 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), ψ₀ / 2 < ψ z.1 (gF z.1 z.2) :=
    h5.tendsto.eventually_const_lt (show ψ₀ / 2 < ψ x₀ (gF x₀ 0) from
      lt_of_lt_of_le (half_lt_self hψ₀0) (min_le_left _ _))
  have e7 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), ψ₀ / 2 < ψ z.1 (cF z.1 z.2) :=
    h6.tendsto.eventually_const_lt (show ψ₀ / 2 < ψ x₀ (cF x₀ 0) from
      lt_of_lt_of_le (half_lt_self hψ₀0) (min_le_right _ _))
  have e8 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), |φ z.1 (gF z.1 z.2)| < F₀ := by
    refine h7.abs.tendsto.eventually_lt_const ?_
    show |φ x₀ (gF x₀ 0)| < F₀
    linarith [le_max_left |φ x₀ (gF x₀ 0)| |φ x₀ (cF x₀ 0)|]
  have e9 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), |φ z.1 (cF z.1 z.2)| < F₀ := by
    refine h8.abs.tendsto.eventually_lt_const ?_
    show |φ x₀ (cF x₀ 0)| < F₀
    linarith [le_max_right |φ x₀ (gF x₀ 0)| |φ x₀ (cF x₀ 0)|]
  have hall := e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and e9)))))))
  rw [nhds_prod_eq] at hall
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hall
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨ε / 2, by positivity, ?_⟩
  filter_upwards [hpa] with x hx hgD hcD h00 δ hδ h2δ
  have hwin : ∀ t : ℝ, |t| ≤ ε / 2 →
      3 * m < φ x (deriv (g x) t) ∧ 3 * m < φ x (deriv (c x) t) ∧
      |φ x (deriv (c x) t) - φ x (deriv (g x) t)| < m / (2 * M) ∧
      |ψ x (deriv (g x) t)| < ε₁ ∧ |ψ x (deriv (c x) t)| < ε₁ ∧
      ψ₀ / 2 < ψ x (gF x t) ∧ ψ₀ / 2 < ψ x (cF x t) ∧
      |φ x (gF x t)| < F₀ ∧ |φ x (cF x t)| < F₀ := fun t ht =>
    hab hx (hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith))
  have hS : spliced δ (g x) (c x) =
      fun t => g x t + smoothStep δ (2 * δ) t • (c x t - g x t) := rfl
  have hsub : ∀ s ∈ Icc 0 (2 * δ), |s| ≤ ε / 2 := fun s hs => by
    rw [abs_of_nonneg hs.1]
    linarith [hs.2]
  -- the form `φ` on the velocity of the spliced curve
  have keyφ : ∀ t : ℝ, |t| ≤ ε / 2 → 2 * m ≤ φ x (deriv (spliced δ (g x) (c x)) t) := by
    intro t ht
    have h := abs_form_deriv_spliced_sub_le hM hgD hcD h00 (φ x) hδ (ε := m / (2 * M))
      (fun s hs => (hwin s (hsub s hs)).2.2.1.le) t
    rw [← hS] at h
    have hmix := le_mean (smoothStep_nonneg δ (2 * δ) t) (smoothStep_le_one δ (2 * δ) t)
      (hwin t ht).1.le (hwin t ht).2.1.le
    have e : 2 * M * (m / (2 * M)) = m := by field_simp
    rw [e] at h
    linarith [(abs_le.1 h).1]
  refine ⟨fun t ht => lt_of_lt_of_le (by linarith) (keyφ t (abs_le.2 ht)), fun t ht => ?_⟩
  -- the two forms separate the velocity and the framing
  have htw := hsub t ht
  have hρ0 := smoothStep_nonneg δ (2 * δ) t
  have hρ1 := smoothStep_le_one δ (2 * δ) t
  have hv := keyφ t htw
  have hψv : |ψ x (deriv (spliced δ (g x) (c x)) t)| ≤ (1 + 4 * M) * ε₁ := by
    have h := abs_form_deriv_spliced_sub_le hM hgD hcD h00 (ψ x) hδ (ε := 2 * ε₁)
      (fun s hs => by
        have h4 := (hwin s (hsub s hs)).2.2.2.1
        have h5 := (hwin s (hsub s hs)).2.2.2.2.1
        exact (abs_sub _ _).trans (by linarith)) t
    rw [← hS] at h
    have hmix := abs_mean_le hρ0 hρ1 (hwin t htw).2.2.2.1.le (hwin t htw).2.2.2.2.1.le
    have h3 := abs_sub_abs_le_abs_sub (ψ x (deriv (spliced δ (g x) (c x)) t))
      ((1 - smoothStep δ (2 * δ) t) * ψ x (deriv (g x) t) +
        smoothStep δ (2 * δ) t * ψ x (deriv (c x) t))
    linarith
  have hf : spliced δ (gF x) (cF x) t =
      gF x t + smoothStep δ (2 * δ) t • (cF x t - gF x t) := rfl
  have hψf : ψ₀ / 2 ≤ ψ x (spliced δ (gF x) (cF x) t) := by
    have hmix := le_mean hρ0 hρ1 (hwin t htw).2.2.2.2.2.1.le (hwin t htw).2.2.2.2.2.2.1.le
    rw [hf, map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  have hφf : |φ x (spliced δ (gF x) (cF x) t)| ≤ F₀ := by
    have hmix := abs_mean_le hρ0 hρ1 (hwin t htw).2.2.2.2.2.2.2.1.le
      (hwin t htw).2.2.2.2.2.2.2.2.le
    rw [hf, map_add, map_smul, map_sub, smul_eq_mul]
    have e : φ x (gF x t) + smoothStep δ (2 * δ) t * (φ x (cF x t) - φ x (gF x t)) =
        (1 - smoothStep δ (2 * δ) t) * φ x (gF x t) +
          smoothStep δ (2 * δ) t * φ x (cF x t) := by ring
    rw [e]
    exact hmix
  have hlt : ψ x (deriv (spliced δ (g x) (c x)) t) * φ x (spliced δ (gF x) (cF x) t) <
      ψ x (spliced δ (gF x) (cF x) t) * φ x (deriv (spliced δ (g x) (c x)) t) := by
    have h1 : ψ x (deriv (spliced δ (g x) (c x)) t) * φ x (spliced δ (gF x) (cF x) t) ≤
        (1 + 4 * M) * ε₁ * F₀ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hψv hφf (abs_nonneg _) (by positivity)
    have h2 : (1 + 4 * M) * ε₁ * F₀ = ψ₀ * m / 2 := by
      rw [hε₁]
      field_simp
    have h3 : ψ₀ / 2 * (2 * m) ≤
        ψ x (spliced δ (gF x) (cF x) t) * φ x (deriv (spliced δ (g x) (c x)) t) :=
      mul_le_mul hψf hv (by positivity) (by linarith)
    nlinarith [mul_pos hψ₀0 hm0]
  exact linearIndependent_of_forms (φ x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) (ψ x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    hlt.ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The spliced curves stay near the starting point.** If two curves that depend on a
parameter are continuous in the parameter and the time at `(x₀, 0)`, where both pass through the
point `p`, then for all nearby parameters, all small times and all splicing widths the spliced
curve is near `p`. -/
theorem eventually_dist_spliced_lt {g c : X → ℝ → E} {p : E}
    (hg : ContinuousAt (fun z : X × ℝ => g z.1 z.2) (x₀, 0))
    (hc : ContinuousAt (fun z : X × ℝ => c z.1 z.2) (x₀, 0)) (hg0 : g x₀ 0 = p)
    (hc0 : c x₀ 0 = p) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₂ > 0, ∀ᶠ x in 𝓝 x₀, ∀ δ t : ℝ, |t| ≤ η₂ → dist (spliced δ (g x) (c x) t) p < ε := by
  have e1 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), dist (g z.1 z.2) p < ε := by
    have := hg.tendsto.eventually (Metric.ball_mem_nhds _ hε)
    rw [hg0] at this
    exact this
  have e2 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), dist (c z.1 z.2) p < ε := by
    have := hc.tendsto.eventually (Metric.ball_mem_nhds _ hε)
    rw [hc0] at this
    exact this
  have hall := e1.and e2
  rw [nhds_prod_eq] at hall
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hall
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨η / 2, by positivity, ?_⟩
  filter_upwards [hpa] with x hx δ t ht
  have h12 : dist (g x t) p < ε ∧ dist (c x t) p < ε :=
    hab hx (hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith))
  simp only [dist_eq_norm] at h12 ⊢
  exact lt_of_le_of_lt (norm_spliced_sub_le _ _ _ (smoothStep_nonneg _ _ _)
    (smoothStep_le_one _ _ _)) (max_lt h12.1 h12.2)

section Distance

variable {Y : Type*} [TopologicalSpace Y] {F : Type*} [MetricSpace F]

/-- **Maps that miss a point on a compact set keep a distance from it.** If the maps `f x` are
continuous in the parameter and the point at the parameter `x₀` and the points of a compact set
`K`, and `f x₀` does not take the value `p` on `K`, then the maps of all nearby parameters stay
at a definite distance from `p` on `K`. -/
theorem eventually_forall_le_dist_of_isCompact {f : X → Y → F} {K : Set Y} (hK : IsCompact K)
    {p : F} (hf : ∀ y ∈ K, ContinuousAt (fun z : X × Y => f z.1 z.2) (x₀, y))
    (h : ∀ y ∈ K, f x₀ y ≠ p) : ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ε ≤ dist (f x y) p := by
  have hcont : ContinuousOn (f x₀) K := fun y hy =>
    ((hf y hy).comp (Continuous.prodMk_right x₀).continuousAt).continuousWithinAt
  have hS : IsCompact (f x₀ '' K) := hK.image_of_continuousOn hcont
  have hpS : p ∉ f x₀ '' K := fun ⟨y, hy, he⟩ => h y hy he
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl p hpS
  have hge : ∀ y ∈ K, ε ≤ dist (f x₀ y) p := by
    intro y hy
    by_contra hlt
    exact hsub (Metric.mem_ball.2 (not_le.1 hlt)) ⟨y, hy, rfl⟩
  refine ⟨ε / 2, by positivity, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ε / 2 < dist (f x y) p := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hd : ContinuousAt (fun z : X × Y => dist (f z.1 z.2) p) (x₀, y) :=
      (hf y hy).dist continuousAt_const
    exact hd.tendsto.eventually_const_lt (lt_of_lt_of_le (half_lt_self hε) (hge y hy))
  exact h1.mono fun x hx y hy => (hx y hy).le

/-- **Curves that miss a point keep a distance from it.** If the curves `c x` are continuous in
the parameter and the time at the parameter `x₀`, their lengths `L x` are continuous at `x₀`,
and `c x₀` misses the point `p` between the times `a` and `L x₀`, then the curves of all nearby
parameters stay at a definite distance from `p` between the times `a` and `L x`. -/
theorem eventually_forall_le_dist {c : X → ℝ → F} {L : X → ℝ} {p : F} {a : ℝ}
    (hc : ∀ t ∈ Icc a (L x₀), ContinuousAt (fun z : X × ℝ => c z.1 z.2) (x₀, t))
    (hL : ContinuousAt L x₀) (h : ∀ t ∈ Icc a (L x₀), c x₀ t ≠ p) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a (L x), ε ≤ dist (c x t) p := by
  rcases lt_or_ge (L x₀) a with hlt | hle
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hL.tendsto.eventually_lt_const hlt] with x hx t ht
    exact absurd (ht.1.trans ht.2) (not_le.2 hx)
  · -- the curves stopped at their lengths
    have hmem : ∀ t ∈ Icc a (L x₀ + 1), min t (L x₀) ∈ Icc a (L x₀) := fun t ht =>
      ⟨le_min ht.1 hle, min_le_right _ _⟩
    have hf : ∀ t ∈ Icc a (L x₀ + 1),
        ContinuousAt (fun z : X × ℝ => c z.1 (min z.2 (L z.1))) (x₀, t) := by
      intro t ht
      have h1 : ContinuousAt (fun z : X × ℝ => (z.1, min z.2 (L z.1))) (x₀, t) :=
        continuousAt_fst.prodMk (continuousAt_snd.min (hL.comp continuousAt_fst))
      exact ContinuousAt.comp (f := fun z : X × ℝ => (z.1, min z.2 (L z.1))) (x := (x₀, t))
        (g := fun z : X × ℝ => c z.1 z.2) (hc _ (hmem t ht)) h1
    obtain ⟨ε, hε, hev⟩ := eventually_forall_le_dist_of_isCompact
      (f := fun x t => c x (min t (L x))) isCompact_Icc hf fun t ht => h _ (hmem t ht)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hev, hL.tendsto.eventually_lt_const (lt_add_one (L x₀))] with x hx hx2 t ht
    have := hx t ⟨ht.1, ht.2.trans hx2.le⟩
    rwa [min_eq_left ht.2] at this

/-- **Curves pass near a point only where they did.** Let finitely many curves `S r x` depend
on a parameter, continuously in the parameter and the time at the parameter `x₀` and the times
in `[0, 1]`, and let the curves of `x₀` pass through the point `p` in these times only by the
curve `r₀` at the time `u₀`. Then for all nearby parameters the curves pass near `p` only by
the curve `r₀` at a time near `u₀`. -/
theorem eventually_forall_eq_of_dist_lt {R : Type*} [Finite R] {S : R → X → ℝ → F} {p : F}
    {r₀ : R} {u₀ η : ℝ} (hη : 0 < η)
    (hS : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (fun z : X × ℝ => S r z.1 z.2) (x₀, u))
    (h : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, S r x₀ u = p → r = r₀ ∧ u = u₀) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ q : F, dist q p < ε → ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, S r x u = q →
      r = r₀ ∧ |u - u₀| ≤ η := by
  have hK : ∀ r, IsCompact {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ (r ≠ r₀ ∨ η ≤ |u - u₀|)} := by
    intro r
    have hcl : IsClosed {u : ℝ | r ≠ r₀ ∨ η ≤ |u - u₀|} := by
      by_cases hr : r = r₀
      · have : {u : ℝ | r ≠ r₀ ∨ η ≤ |u - u₀|} = {u : ℝ | η ≤ |u - u₀|} := by
          ext u
          simp [hr]
        rw [this]
        exact isClosed_le continuous_const (by fun_prop)
      · have : {u : ℝ | r ≠ r₀ ∨ η ≤ |u - u₀|} = univ := by
          ext u
          simp [hr]
        rw [this]
        exact isClosed_univ
    exact isCompact_Icc.inter_right hcl
  have hex : ∀ r, ∃ ε > 0, ∀ᶠ x in 𝓝 x₀,
      ∀ u ∈ {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ (r ≠ r₀ ∨ η ≤ |u - u₀|)}, ε ≤ dist (S r x u) p := by
    intro r
    refine eventually_forall_le_dist_of_isCompact (hK r) (fun u hu => hS r u hu.1) ?_
    intro u hu he
    obtain ⟨h1, h2⟩ := h r u hu.1 he
    rcases hu.2 with h3 | h3
    · exact h3 h1
    · rw [h2, sub_self, abs_zero] at h3
      linarith
  choose ε' hε' hev using hex
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ r, ε ≤ ε' r := by
    rcases isEmpty_or_nonempty R with hE | hN
    · exact ⟨1, one_pos, fun r => isEmptyElim r⟩
    · obtain ⟨r₁, hr₁⟩ := Finite.exists_min ε'
      exact ⟨ε' r₁, hε' r₁, hr₁⟩
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_all.2 hev] with x hx q hq r u hu he
  by_contra hcon
  have hmem : u ∈ {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ (r ≠ r₀ ∨ η ≤ |u - u₀|)} := by
    refine ⟨hu, ?_⟩
    by_cases hr : r = r₀
    · exact Or.inr (le_of_lt (not_le.1 fun hle => hcon ⟨hr, hle⟩))
    · exact Or.inl hr
  have := (hle r).trans (hx r u hmem)
  rw [he] at this
  linarith

end Distance

/-- **The spliced curves near their starting point, for all nearby parameters.** In the
situation of `eventually_spliced_mono_frame`, let moreover the curves `g x`, `c x` be continuous
in the parameter and the time at `(x₀, 0)`, where both pass through a point `p` of an open set
`U`, and let finitely many curves `S r x`, continuous in the parameter and the time at `x₀` and
the times in `[0, 1]`, pass through `p` at `x₀` only by the curve `r₀` at the time `u₀`. Then
there is a window `η₀` such that for every smaller window `η`, all parameters `x` near `x₀` at
which the curves are differentiable and start at one point, and all small widths `δ`: the form
`φ x` is positive on the velocity of the spliced curve in the window; the arc of the splice
meets the curves `S r x` only in the curve `r₀` at the times within `η` of `u₀`; on this arc
the spliced framing is not tangent to the spliced curve; and the arc lies in `U`. -/
theorem eventually_spliced_local {R : Type*} [Finite R] {S : R → X → ℝ → ℝ × ℝ × ℝ}
    {g c gF cF : X → ℝ → ℝ × ℝ × ℝ} {φ ψ : X → (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {r₀ : R} {u₀ : ℝ}
    {U : Set (ℝ × ℝ × ℝ)}
    (h1 : ContinuousAt (fun z : X × ℝ => φ z.1 (deriv (g z.1) z.2)) (x₀, 0))
    (h2 : ContinuousAt (fun z : X × ℝ => φ z.1 (deriv (c z.1) z.2)) (x₀, 0))
    (h3 : ContinuousAt (fun z : X × ℝ => ψ z.1 (deriv (g z.1) z.2)) (x₀, 0))
    (h4 : ContinuousAt (fun z : X × ℝ => ψ z.1 (deriv (c z.1) z.2)) (x₀, 0))
    (h5 : ContinuousAt (fun z : X × ℝ => ψ z.1 (gF z.1 z.2)) (x₀, 0))
    (h6 : ContinuousAt (fun z : X × ℝ => ψ z.1 (cF z.1 z.2)) (x₀, 0))
    (h7 : ContinuousAt (fun z : X × ℝ => φ z.1 (gF z.1 z.2)) (x₀, 0))
    (h8 : ContinuousAt (fun z : X × ℝ => φ z.1 (cF z.1 z.2)) (x₀, 0))
    (hφg : 0 < φ x₀ (deriv (g x₀) 0)) (hφc : φ x₀ (deriv (c x₀) 0) = φ x₀ (deriv (g x₀) 0))
    (hψg : ψ x₀ (deriv (g x₀) 0) = 0) (hψc : ψ x₀ (deriv (c x₀) 0) = 0)
    (hψgF : 0 < ψ x₀ (gF x₀ 0)) (hψcF : 0 < ψ x₀ (cF x₀ 0))
    (hg : ContinuousAt (fun z : X × ℝ => g z.1 z.2) (x₀, 0))
    (hc : ContinuousAt (fun z : X × ℝ => c z.1 z.2) (x₀, 0)) (hgc : c x₀ 0 = g x₀ 0)
    (hS : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (fun z : X × ℝ => S r z.1 z.2) (x₀, u))
    (hinj : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, S r x₀ u = g x₀ 0 → r = r₀ ∧ u = u₀)
    (hU : IsOpen U) (hpU : g x₀ 0 ∈ U) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
      Differentiable ℝ (g z.1) → Differentiable ℝ (c z.1) → g z.1 0 = c z.1 0 →
        (∀ t ∈ Icc (-η) η, 0 < φ z.1 (deriv (spliced z.2 (g z.1) (c z.1)) t)) ∧
        (∀ t ∈ Icc 0 (2 * z.2), ∀ r, ∀ u ∈ Icc (0 : ℝ) 1,
          S r z.1 u = spliced z.2 (g z.1) (c z.1) t → r = r₀ ∧ |u - u₀| ≤ η) ∧
        (∀ t ∈ Icc 0 (2 * z.2), LinearIndependent ℝ
          ![deriv (spliced z.2 (g z.1) (c z.1)) t, spliced z.2 (gF z.1) (cF z.1) t]) ∧
        ∀ t ∈ Icc 0 (2 * z.2), spliced z.2 (g z.1) (c z.1) t ∈ U := by
  obtain ⟨η₁, hη₁, hmf⟩ :=
    eventually_spliced_mono_frame h1 h2 h3 h4 h5 h6 h7 h8 hφg hφc hψg hψc hψgF hψcF
  refine ⟨η₁, hη₁, fun η hη hηle => ?_⟩
  obtain ⟨ε₄, hε₄, h4'⟩ := eventually_forall_eq_of_dist_lt hη hS hinj
  obtain ⟨ε₃, hε₃, h3'⟩ := Metric.isOpen_iff.1 hU _ hpU
  obtain ⟨η₂, hη₂, h2'⟩ := eventually_dist_spliced_lt hg hc rfl hgc (lt_min hε₄ hε₃)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (min η η₂ / 2) :=
    Ioc_mem_nhdsGT (half_pos (lt_min hη hη₂))
  filter_upwards [(hmf.and (h4'.and h2')).prod_inl _, hδ.prod_inr _]
    with z hz hzδ hgD hcD h00
  obtain ⟨hmf', hz4, hz2⟩ := hz
  have hδ0 : 0 < z.2 := hzδ.1
  have h2δη : 2 * z.2 ≤ η := by linarith [hzδ.2, min_le_left η η₂]
  have h2δη₂ : 2 * z.2 ≤ η₂ := by linarith [hzδ.2, min_le_right η η₂]
  obtain ⟨hmono, hframe⟩ := hmf' hgD hcD h00 z.2 hδ0 (h2δη.trans hηle)
  have hdist : ∀ t ∈ Icc 0 (2 * z.2),
      dist (spliced z.2 (g z.1) (c z.1) t) (g x₀ 0) < min ε₄ ε₃ := fun t ht =>
    hz2 z.2 t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans h2δη₂)
  exact ⟨fun t ht => hmono t ⟨by linarith [ht.1], ht.2.trans hηle⟩,
    fun t ht r u hu he => hz4 _ ((hdist t ht).trans_le (min_le_left _ _)) r u hu he, hframe,
    fun t ht => h3' (Metric.mem_ball.2 ((hdist t ht).trans_le (min_le_right _ _)))⟩

end RibbonGraphB
