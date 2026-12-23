/-
Radial pushes of compact subsets of a convex body towards its boundary.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Radial pushes towards the boundary of a convex body

Let `Q` be a compact convex neighbourhood of the origin in a finite-dimensional inner product
space and let `N` be an open neighbourhood of its frontier.  A compact set lying in the part
`gauge Q ≥ c` of `Q` is carried into `N` by a family of diffeomorphisms which is supported in the
part `b < gauge Q` of the interior, for any `b < c`.

The gauge is only continuous, so the push is radial for a smooth positively homogeneous function
which approximates it.

## Main results

* `Manifold.exists_supportedFamily_radialPush`.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A smooth strictly increasing function of the line which is the identity outside `[x₀, x₂]`
and is at least `a` on `[x₁, ∞)`. -/
theorem exists_pushProfile {x₀ x₁ a x₂ : ℝ} (h₀₁ : x₀ < x₁) (h₁a : x₁ < a) (ha : a < x₂)
    (hx₂ : x₂ ≤ 1) (hx₀ : 0 ≤ x₀) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ x, 0 < deriv μ x) ∧ (∀ x ≤ x₀, μ x = x) ∧
      (∀ x, x₂ ≤ x → μ x = x) ∧ ∀ x, x₁ ≤ x → a ≤ μ x := by
  let r : ℝ := (a + x₂) / 2
  let ε : ℝ := (r - a) / 2
  have har : a < r := by simp only [r]; linarith
  have hr2 : r < x₂ := by simp only [r]; linarith
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεlt : ε < 1 := by simp only [ε, r]; linarith
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let w : ℝ → ℝ := fun x => σ ((x - x₀) / (x₁ - x₀))
  let v : ℝ → ℝ := fun x => σ ((x - r) / (x₂ - r))
  have hw : ContDiff ℝ ∞ w := hσs.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hv : ContDiff ℝ ∞ v := hσs.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hw0 : ∀ x ≤ x₀, w x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hw1 : ∀ x, x₁ ≤ x → w x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hv0 : ∀ x ≤ r, v x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hv1 : ∀ x, x₂ ≤ x → v x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hwr : ∀ x, w x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hvr : ∀ x, v x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hwm : Monotone w := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hvm : Monotone v := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  let m : ℝ → ℝ := fun x => x + w x * (a + ε * x - x)
  let μ : ℝ → ℝ := fun x => m x + v x * (x - m x)
  have hmc : ContDiff ℝ ∞ m :=
    contDiff_id.add (hw.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_id))
  have hμc : ContDiff ℝ ∞ μ := hmc.add (hv.mul (contDiff_id.sub hmc))
  have hmd : ∀ x, HasDerivAt m (1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1))) x := fun x =>
    (hasDerivAt_id x).add ((hwd x).hasDerivAt.mul
      ((((hasDerivAt_id x).const_mul ε).const_add a).sub (hasDerivAt_id x)))
  have hmpos : ∀ x, 0 < 1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1)) := fun x => by
    have h1 : 0 ≤ deriv w x * (a + ε * x - x) := by
      rcases lt_or_ge x₁ x with hx | hx
      · have : deriv w x = 0 := by
          have heq : w =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds hx] with y hy
            exact hw1 y (le_of_lt hy)
          rw [heq.deriv_eq, deriv_const]
        simp [this]
      · rcases lt_or_ge x x₀ with hx' | hx'
        · have : deriv w x = 0 := by
            have heq : w =ᶠ[𝓝 x] fun _ => 0 := by
              filter_upwards [Iio_mem_nhds hx'] with y hy
              exact hw0 y (le_of_lt hy)
            rw [heq.deriv_eq, deriv_const]
          simp [this]
        · exact mul_nonneg hwm.deriv_nonneg (by nlinarith [mul_nonneg hε.le (hx₀.trans hx')])
    nlinarith [hwr x |>.1, hwr x |>.2, mul_le_mul_of_nonneg_right (hwr x).2 (sub_nonneg.2 hεlt.le)]
  have hμd : ∀ x, HasDerivAt μ
      (1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1)) + (deriv v x * (x - m x) +
        v x * (1 - (1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1)))))) x := fun x =>
    (hmd x).add ((hvd x).hasDerivAt.mul ((hasDerivAt_id x).sub (hmd x)))
  refine ⟨μ, hμc, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(hμd x).deriv]
    have h1 : 0 ≤ deriv v x * (x - m x) := by
      rcases lt_or_ge x r with hx | hx
      · have : deriv v x = 0 := by
          have heq : v =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds hx] with y hy
            exact hv0 y (le_of_lt hy)
          rw [heq.deriv_eq, deriv_const]
        simp [this]
      · rcases lt_or_ge x₂ x with hx' | hx'
        · have : deriv v x = 0 := by
            have heq : v =ᶠ[𝓝 x] fun _ => 1 := by
              filter_upwards [Ioi_mem_nhds hx'] with y hy
              exact hv1 y (le_of_lt hy)
            rw [heq.deriv_eq, deriv_const]
          simp [this]
        · refine mul_nonneg hvm.deriv_nonneg ?_
          simp only [m, hw1 x (by linarith)]
          have : ε * x ≤ ε := mul_le_of_le_one_right hε.le (hx'.trans hx₂)
          simp only [ε] at this ⊢
          linarith
    have h2 := hmpos x
    obtain ⟨h3, h4⟩ := hvr x
    nlinarith [mul_nonneg (sub_nonneg.2 h4) h2.le]
  · simp [μ, m, hw0 x hx, hv0 x (by linarith)]
  · simp [μ, m, hv1 x hx]
  · have hm : a ≤ m x := by
      simp only [m, hw1 x hx]
      nlinarith [mul_nonneg hε.le ((hx₀.trans h₀₁.le).trans hx)]
    rcases le_total x r with hx' | hx'
    · simpa [μ, hv0 x hx'] using hm
    · simp only [μ]
      nlinarith [(hvr x).1, (hvr x).2, mul_le_mul_of_nonneg_left (har.le.trans hx') (hvr x).1,
        mul_le_mul_of_nonneg_left hm (sub_nonneg.2 (hvr x).2)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map with profile `ρ` along the function `p`: the value of `p` at the image of `y`
is `ρ (p y)` if `p` is positively homogeneous. -/
def radialAlong (p : E → ℝ) (ρ : ℝ → ℝ) (y : E) : E :=
  (1 + (ρ (p y) - p y) / p y) • y

section

variable {p : E → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hpeq : ∀ y, p y = 0 → y = 0)
  (hpsmul : ∀ s : ℝ, 0 ≤ s → ∀ y, p (s • y) = s * p y)

include hp0 hpeq hpsmul in
/-- The value of the homogeneous function at the image of a radial map. -/
theorem apply_radialAlong {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hρ : ∀ x, 0 < x → 0 < ρ x) (y : E) :
    p (radialAlong p ρ y) = ρ (p y) := by
  rcases eq_or_ne (p y) 0 with h | h
  · have h' : p (0 : E) = 0 := hpeq y h ▸ h
    rw [hpeq y h, radialAlong, smul_zero, h', hρ0]
  · have hpos : 0 < p y := lt_of_le_of_ne (hp0 y) (Ne.symm h)
    rw [radialAlong, hpsmul _ (by field_simp; linarith [hρ _ hpos])]
    field_simp
    ring

include hp0 hpeq hpsmul in
/-- Radial maps along the same function compose by composing their profiles. -/
theorem radialAlong_radialAlong {ρ ν : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hρ : ∀ x, 0 < x → 0 < ρ x)
    (hνρ : ∀ x, ν (ρ x) = x) (y : E) : radialAlong p ν (radialAlong p ρ y) = y := by
  rcases eq_or_ne (p y) 0 with h | h
  · simp [hpeq y h, radialAlong]
  · have hpos : 0 < p y := lt_of_le_of_ne (hp0 y) (Ne.symm h)
    have hρy : ρ (p y) ≠ 0 := (hρ _ hpos).ne'
    rw [radialAlong, apply_radialAlong hp0 hpeq hpsmul hρ0 hρ, hνρ, radialAlong, smul_smul]
    convert one_smul ℝ y using 2
    field_simp
    ring

end

/-- A family of radial maps is smooth if its profiles fix a neighbourhood of the origin of the
line and the homogeneous function is smooth away from the origin. -/
theorem contDiff_radialAlong {p : E → ℝ} (hp : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ p y)
    (hpc : Continuous p) (hp0 : p 0 = 0) (hpeq : ∀ y, p y = 0 → y = 0) {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ (uncurry ρ)) {x₀ : ℝ} (hx₀ : 0 < x₀) (hρ0 : ∀ t, ∀ x ≤ x₀, ρ t x = x) :
    ContDiff ℝ ∞ (uncurry fun t => radialAlong p (ρ t)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, y⟩
  rcases eq_or_ne y 0 with rfl | hy
  · have heq : (uncurry fun t => radialAlong p (ρ t)) =ᶠ[𝓝 (t, (0 : E))] Prod.snd := by
      have hmem : {q : ℝ × E | p q.2 < x₀} ∈ 𝓝 (t, (0 : E)) :=
        (isOpen_lt (hpc.comp continuous_snd) continuous_const).mem_nhds (by simpa [hp0] using hx₀)
      filter_upwards [hmem] with q hq
      have hq' : ρ q.1 (p q.2) = p q.2 := hρ0 q.1 _ (le_of_lt hq)
      simp [uncurry, radialAlong, hq']
    exact contDiffAt_snd.congr_of_eventuallyEq heq
  · have hpy : ContDiffAt ℝ ∞ (fun q : ℝ × E => p q.2) (t, y) :=
      (hp y hy).comp _ contDiffAt_snd
    have hρy : ContDiffAt ℝ ∞ (fun q : ℝ × E => ρ q.1 (p q.2)) (t, y) :=
      hρ.contDiffAt.comp _ (contDiffAt_fst.prodMk hpy)
    exact (contDiffAt_const.add ((hρy.sub hpy).div hpy fun h => hy (hpeq y h))).smul
      contDiffAt_snd

variable [FiniteDimensional ℝ E]

/-- **Radial push.**  A compact part of a convex body on which the gauge is at least `c` is
carried into any neighbourhood of the frontier by a family supported in the part of the interior
where the gauge exceeds `b < c`. -/
theorem exists_supportedFamily_radialPush {Q N P : Set E} (hQc : IsCompact Q)
    (hQv : Convex ℝ Q) (hQ0 : (0 : E) ∈ interior Q) (hN : IsOpen N) (hQN : frontier Q ⊆ N)
    (hPQ : P ⊆ Q) {b c : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (hbc : b < c)
    (hP : ∀ y ∈ P, c ≤ gauge Q y) :
    ∃ T : ℝ → E → E, IsSupportedFamily (interior Q ∩ {y | b < gauge Q y}) T ∧
      T 1 '' P ⊆ N ∩ Q := by
  have hnhds : Q ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 hQ0
  have hgc : Continuous (gauge Q) := continuous_gauge hQv hnhds
  have habs : Absorbent ℝ Q := absorbent_nhds_zero hnhds
  -- margins
  let c' : ℝ := min c ((b + 1) / 2)
  have hbc' : b < c' := lt_min hbc (by linarith)
  have hc'1 : c' < 1 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨θ, hθ, hθN⟩ : ∃ θ > 0, ∀ y ∈ Q, 1 - θ < gauge Q y → y ∈ N := by
    rcases (Q \ N).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ => by_contra fun h =>
        eq_empty_iff_forall_notMem.1 he y ⟨hy, h⟩⟩
    · obtain ⟨z, hz, hmax⟩ := (hQc.diff hN).exists_isMaxOn hne hgc.continuousOn
      have hz1 : gauge Q z < 1 := by
        refine lt_of_le_of_ne (gauge_le_one_of_mem hz.1) fun h => hz.2 (hQN ?_)
        exact (gauge_eq_one_iff_mem_frontier hQv hnhds).1 h
      refine ⟨1 - gauge Q z, by linarith, fun y hy hgy => by_contra fun h => ?_⟩
      linarith [show gauge Q y ≤ gauge Q z from hmax ⟨hy, h⟩]
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ < θ ∧ 4 * δ < c' - b ∧
      4 * δ < 1 - c' := by
    refine ⟨min (min θ (c' - b)) (1 - c') / 8, ?_, ?_, ?_, ?_⟩
    · have : 0 < min (min θ (c' - b)) (1 - c') := lt_min (lt_min hθ (by linarith)) (by linarith)
      linarith
    all_goals
      have h1 := min_le_left (min θ (c' - b)) (1 - c')
      have h2 := min_le_right (min θ (c' - b)) (1 - c')
      have h3 := min_le_left θ (c' - b)
      have h4 := min_le_right θ (c' - b)
      linarith
  -- a smooth homogeneous approximation `p` of the gauge
  obtain ⟨R, hR, hQR⟩ := hQc.isBounded.subset_closedBall_lt 0 (0 : E)
  have hlow : ∀ y : E, ‖y‖ / R ≤ gauge Q y := fun y =>
    le_gauge_of_subset_closedBall habs hR.le hQR
  obtain ⟨g, hgs, hgd, -⟩ := hgc.exists_contDiff_approx (n := ⊤) (ε := fun _ => δ / R)
    continuous_const fun _ => by positivity
  let p : E → ℝ := fun y => ‖y‖ * g (‖y‖⁻¹ • y)
  have hp0 : p 0 = 0 := by simp [p]
  have hdist : ∀ y, |p y - gauge Q y| ≤ δ * gauge Q y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [p]
    · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
      have h1 : gauge Q y = ‖y‖ * gauge Q (‖y‖⁻¹ • y) := by
        rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hn.ne', one_mul]
      have h2 : |g (‖y‖⁻¹ • y) - gauge Q (‖y‖⁻¹ • y)| < δ / R := by
        simpa [Real.dist_eq] using hgd (‖y‖⁻¹ • y)
      calc |p y - gauge Q y| = ‖y‖ * |g (‖y‖⁻¹ • y) - gauge Q (‖y‖⁻¹ • y)| := by
            rw [h1]; simp only [p]; rw [← mul_sub, abs_mul, abs_of_pos hn]
        _ ≤ ‖y‖ * (δ / R) := by gcongr
        _ = δ * (‖y‖ / R) := by ring
        _ ≤ δ * gauge Q y := by gcongr; exact hlow y
  have hp_lb : ∀ y, (1 - δ) * gauge Q y ≤ p y := fun y => by
    linarith [(abs_le.1 (hdist y)).1]
  have hp_ub : ∀ y, p y ≤ (1 + δ) * gauge Q y := fun y => by
    linarith [(abs_le.1 (hdist y)).2]
  have hpnn : ∀ y, 0 ≤ p y := fun y => le_trans (by
    have := gauge_nonneg (s := Q) y
    nlinarith) (hp_lb y)
  have hpeq : ∀ y, p y = 0 → y = 0 := fun y hy => by
    have h1 : gauge Q y ≤ 0 := by nlinarith [hp_lb y]
    have h2 := (hlow y).trans h1
    rw [div_le_iff₀ hR, zero_mul] at h2
    exact norm_le_zero_iff.1 h2
  have hpsmul : ∀ s : ℝ, 0 ≤ s → ∀ y, p (s • y) = s * p y := fun s hs y => by
    rcases eq_or_lt_of_le hs with rfl | hs
    · simp [p]
    · have h1 : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      have h2 : ‖s • y‖⁻¹ • (s • y) = ‖y‖⁻¹ • y := by
        rw [h1, smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
      simp only [p, h1] at h2 ⊢
      rw [h2]; ring
  have hpdiff : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ p y := fun y hy =>
    (contDiffAt_norm ℝ hy).mul (hgs.contDiffAt.comp y
      (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id))
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · refine Metric.continuousAt_iff.2 fun η hη => ?_
      obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 hgc.continuousAt (η / 2) (by linarith)
      refine ⟨d, hd, fun {y} hy => ?_⟩
      have h := hd' hy
      simp only [Real.dist_eq, gauge_zero, sub_zero, hp0] at h ⊢
      rw [abs_of_nonneg (gauge_nonneg y)] at h
      rw [abs_of_nonneg (hpnn y)]
      nlinarith [hp_ub y, gauge_nonneg (s := Q) y, mul_le_mul_of_nonneg_right
        (show δ ≤ 1 by linarith [show 0 ≤ c' from hb.trans hbc'.le]) (gauge_nonneg (s := Q) y)]
    · exact (hpdiff y hy).continuousAt
  -- the profile
  let x₀ : ℝ := (1 + δ) * ((b + (c' - δ)) / 2)
  let x₁ : ℝ := (1 - δ) * c'
  let a : ℝ := 1 - 3 * δ
  let x₂ : ℝ := 1 - 2 * δ
  have hc'0 : 0 ≤ c' := hb.trans hbc'.le
  have hx₀ : 0 < x₀ := mul_pos (by linarith) (by linarith)
  have h01 : x₀ < x₁ := by simp only [x₀, x₁]; nlinarith
  have h1a : x₁ < a := by simp only [x₁, a]; nlinarith
  have h2 : a < x₂ := by simp only [a, x₂]; linarith
  obtain ⟨μ, hμs, hμd, hμ0, hμ2, hμa⟩ := exists_pushProfile h01 h1a h2
    (by simp only [x₂]; linarith) hx₀.le
  let μt : ℝ → ℝ → ℝ := fun t x => x + Real.smoothTransition t * (μ x - x)
  have hμts : ContDiff ℝ ∞ (uncurry μt) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hμs.comp contDiff_snd).sub contDiff_snd))
  have hμt0 : ∀ t, ∀ x ≤ x₀, μt t x = x := fun t x hx => by simp [μt, hμ0 x hx]
  have hμt2 : ∀ t x, x₂ ≤ x → μt t x = x := fun t x hx => by simp [μt, hμ2 x hx]
  have hμtd : ∀ t x, HasDerivAt (μt t) (1 + Real.smoothTransition t * (deriv μ x - 1)) x :=
    fun t x => (hasDerivAt_id x).add
      ((((hμs.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_id x)).const_mul _)
  have hμtpos : ∀ t x, 0 < 1 + Real.smoothTransition t * (deriv μ x - 1) := fun t x => by
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    nlinarith [hμd x, mul_nonneg h1 (hμd x).le]
  have hμtmono : ∀ t, StrictMono (μt t) := fun t =>
    strictMono_of_hasDerivAt_pos (hμtd t) (hμtpos t)
  have hμtc : ∀ t, Continuous (μt t) := fun t =>
    continuous_iff_continuousAt.2 fun x => (hμtd t x).continuousAt
  have hμtbij : ∀ t, Bijective (μt t) := fun t => by
    refine ⟨(hμtmono t).injective, (hμtc t).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop x₂).mono fun x hx => (hμt2 t x hx).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot x₀).mono fun x hx => (hμt0 t x hx).symm)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hμts hμtbij fun t x =>
    ⟨_, (hμtd t x).hasFDerivAt_equiv (hμtpos t x).ne'⟩
  let νt : ℝ → ℝ → ℝ := fun t x => (G.symm (t, x)).2
  have hinv : ∀ t x, G.symm (t, μt t x) = (t, x) := fun t x => by
    rw [← hG t x, Diffeomorph.symm_apply_apply]
  have hνμ : ∀ t x, νt t (μt t x) = x := fun t x => congrArg Prod.snd (hinv t x)
  have hμν : ∀ t x, μt t (νt t x) = x := fun t x => by
    obtain ⟨z, rfl⟩ := (hμtbij t).2 x
    rw [hνμ]
  have hνts : ContDiff ℝ ∞ (uncurry νt) := by
    obtain ⟨g', hg', hgs'⟩ : ∃ g', (G.symm : ℝ × ℝ → ℝ × ℝ) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs'
    exact contDiff_snd.comp hgs'
  have hνt0 : ∀ t, ∀ x ≤ x₀, νt t x = x := fun t x hx => by
    have h := hνμ t x
    rwa [hμt0 t x hx] at h
  have hνt2 : ∀ t x, x₂ ≤ x → νt t x = x := fun t x hx => by
    have h := hνμ t x
    rwa [hμt2 t x hx] at h
  have hμpos : ∀ t x, 0 < x → 0 < μt t x := fun t x hx => by
    have := hμtmono t hx
    rwa [hμt0 t 0 hx₀.le] at this
  have hνpos : ∀ t x, 0 < x → 0 < νt t x := fun t x hx => by
    by_contra hle
    have := (hμtmono t).monotone (not_lt.1 hle)
    rw [hμν, hμt0 t 0 hx₀.le] at this
    linarith
  -- the support
  let C : Set E := {y | x₀ ≤ p y ∧ p y ≤ x₂}
  have hCsub : C ⊆ interior Q ∩ {y | b < gauge Q y} := fun y hy => by
    refine ⟨(gauge_lt_one_iff_mem_interior hQv hnhds).1 ?_, ?_⟩
    · have : (1 - δ) * gauge Q y ≤ 1 - 2 * δ := (hp_lb y).trans hy.2
      nlinarith
    · have : x₀ ≤ (1 + δ) * gauge Q y := hy.1.trans (hp_ub y)
      have := le_of_mul_le_mul_left this (show (0 : ℝ) < 1 + δ by linarith)
      simp only [mem_ofPred_eq]
      linarith
  have hC : IsCompact C := hQc.of_isClosed_subset
    ((isClosed_le continuous_const hpc).inter (isClosed_le hpc continuous_const))
    fun y hy => interior_subset (hCsub hy).1
  have hout : ∀ (ρ : ℝ → ℝ), (∀ x ≤ x₀, ρ x = x) → (∀ x, x₂ ≤ x → ρ x = x) → ∀ y ∉ C,
      radialAlong p ρ y = y := fun ρ h0 h2 y hy => by
    have : ρ (p y) = p y := by
      rcases le_total (p y) x₀ with h | h
      · exact h0 _ h
      · exact h2 _ (le_of_not_ge fun h' => hy ⟨h, h'⟩)
    simp [radialAlong, this]
  refine ⟨fun t => radialAlong p (μt t), ⟨contDiff_radialAlong hpdiff hpc hp0 hpeq hμts hx₀ hμt0,
    fun y => by simp [radialAlong, μt, Real.smoothTransition.zero], ⟨fun t => radialAlong p (νt t),
      contDiff_radialAlong hpdiff hpc hp0 hpeq hνts hx₀ hνt0, fun t y => ⟨?_, ?_⟩⟩,
    C, hC, hCsub, fun t => hout _ (hμt0 t) (hμt2 t)⟩, ?_⟩
  · exact radialAlong_radialAlong hpnn hpeq hpsmul (hμt0 t 0 hx₀.le) (hμpos t) (hνμ t) y
  · exact radialAlong_radialAlong hpnn hpeq hpsmul (hνt0 t 0 hx₀.le) (hνpos t) (hμν t) y
  rintro _ ⟨y, hy, rfl⟩
  have hge : a ≤ p (radialAlong p (μt 1) y) := by
    rw [apply_radialAlong hpnn hpeq hpsmul (hμt0 1 0 hx₀.le) (hμpos 1)]
    simp only [μt, Real.smoothTransition.one, one_mul, add_sub_cancel]
    refine hμa _ (le_trans ?_ (hp_lb y))
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hP y hy)) (by linarith)
  have hQ : radialAlong p (μt 1) y ∈ Q := by
    by_cases hyC : y ∈ C
    · have hC' : radialAlong p (μt 1) y ∈ C := by
        refine ⟨?_, ?_⟩ <;> rw [apply_radialAlong hpnn hpeq hpsmul (hμt0 1 0 hx₀.le) (hμpos 1)]
        · simpa [hμt0 1 x₀ le_rfl] using (hμtmono 1).monotone hyC.1
        · simpa [hμt2 1 x₂ le_rfl] using (hμtmono 1).monotone hyC.2
      exact interior_subset (hCsub hC').1
    · rw [hout _ (hμt0 1) (hμt2 1) y hyC]
      exact hPQ hy
  refine ⟨hθN _ hQ ?_, hQ⟩
  have h := hge.trans (hp_ub _)
  simp only [a] at h
  nlinarith [gauge_le_one_of_mem hQ]

end Manifold
