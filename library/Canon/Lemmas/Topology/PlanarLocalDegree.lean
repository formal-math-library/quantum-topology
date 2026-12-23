/-
The local degree of a map of the complex plane as a winding number; the power maps.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Orientation-preserving maps of the plane: winding numbers and power maps

If a map `g : ℂ → ℂ` preserves orientation at `x` in the sense of `IsOrientationPreservingAt`
(local degree one), then on every small circle around `x` the loop `u ↦ g (x + r u) - g x` winds
once around the origin: its direction is a self-map of the circle homotopic to the identity.
This characterises the maps of the plane that preserve orientation at a point.  Consequently the
power map `w ↦ w ^ n`, whose loops around `0` wind `n` times, preserves orientation at `0` only
for `n = 1`, while at every other point it does so as soon as `n ≠ 0`.

## Main results

* `IsOrientationPreservingAt.exists_homotopic_id_circle`: the winding number of a planar map
  that preserves orientation at a point is one.
* `Complex.isOrientationPreservingAt_iff`: a map of the plane preserves orientation at `x` if and
  only if it is continuous near `x`, takes the value `g x` only at `x` near `x`, and has winding
  number one on the small circles around `x`.
* `Complex.isOrientationPreservingAt_of_hasDerivAt`: complex differentiable maps with non-zero
  derivative preserve orientation.
* `Complex.isOrientationPreservingAt_pow_iff`: the map `w ↦ w ^ n` preserves orientation at `z`
  exactly when `n = 1`, or `n ≠ 0` and `z ≠ 0`.
-/

open Metric Filter Topology

/-- **Local degree one is winding number one.** If `g : ℂ → ℂ` preserves orientation at `x`, then
for every small radius `r` the loop `u ↦ g (x + r u) - g x` on the unit circle has no zero, and
its direction `f`, a self-map of the circle, is homotopic to the identity. -/
theorem IsOrientationPreservingAt.exists_homotopic_id_circle {g : ℂ → ℂ} {x : ℂ}
    (h : IsOrientationPreservingAt g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      (∀ u : Circle, g (x + r * u) ≠ g x) ∧
      ∃ f : C(Circle, Circle), (∀ u : Circle,
        g (x + r * u) - g x = ‖g (x + r * u) - g x‖ * f u) ∧
        f.Homotopic (ContinuousMap.id Circle) := by
  obtain ⟨ε, hε, hr⟩ := h.exists_sphere_homotopy
  refine ⟨ε, hε, fun r hr0 hrε => ?_⟩
  obtain ⟨F, hF, hne, h0, h1⟩ := hr r hr0 hrε
  -- the unit circle as the unit sphere of `ℂ`
  let ι : Circle → sphere (0 : ℂ) 1 := fun u => ⟨(u : ℂ), u.2⟩
  have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have h0' : ∀ u : Circle, F (0, ι u) = g (x + r * u) - g x := fun u => by
    rw [h0]
    simp [ι]
  have h1' : ∀ u : Circle, F (1, ι u) = r * u := fun u => by
    rw [h1]
    simp [ι]
  have hnorm : ∀ w : ℂ, w ≠ 0 → w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun w hw =>
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)])
  -- the directions of the loops of the homotopy
  let H : unitInterval × Circle → Circle := fun p =>
    ⟨F (p.1, ι p.2) / (‖F (p.1, ι p.2)‖ : ℂ), hnorm _ (hne _)⟩
  have hH : Continuous H := by
    have hc : Continuous fun p : unitInterval × Circle => F (p.1, ι p.2) :=
      hF.comp (continuous_fst.prodMk (hι.comp continuous_snd))
    refine Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hc.norm) fun p => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _))
  have hne0 : ∀ u : Circle, g (x + r * u) ≠ g x := fun u hu => by
    have := hne (0, ι u)
    rw [h0', hu, sub_self] at this
    exact this rfl
  refine ⟨hne0, ⟨fun u => H (0, u), hH.comp (Continuous.prodMk_right 0)⟩, fun u => ?_, ?_⟩
  · show g (x + r * u) - g x = ‖g (x + r * u) - g x‖ * (F (0, ι u) / (‖F (0, ι u)‖ : ℂ))
    rw [h0', mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne0 u)))
  · refine ⟨⟨⟨H, hH⟩, fun u => rfl, fun u => ?_⟩⟩
    refine Circle.ext ?_
    show F (1, ι u) / (‖F (1, ι u)‖ : ℂ) = u
    rw [h1', norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one,
      mul_div_cancel_left₀]
    exact Complex.ofReal_ne_zero.2 hr0.ne'

namespace Complex

/-- A map of the plane that is continuous on a disc around `x`, takes the value `g x` only at `x`
there, and whose loop `u ↦ g (x + r u) - g x` on one circle of the disc has a direction homotopic
to the identity of the circle, preserves orientation at `x`. -/
theorem isOrientationPreservingAt_of_homotopic_id_circle {g : ℂ → ℂ} {x : ℂ} {ε r : ℝ}
    (hr : 0 < r) (hrε : r < ε) (hg : ContinuousOn g (ball x ε))
    (hne : ∀ y ∈ ball x ε \ {x}, g y ≠ g x) {f : C(Circle, Circle)}
    (hf : ∀ u : Circle, g (x + r * u) - g x = ‖g (x + r * u) - g x‖ * f u)
    (hhom : f.Homotopic (ContinuousMap.id Circle)) : IsOrientationPreservingAt g x := by
  have hε : 0 < ε := hr.trans hrε
  -- the direction of a point of the punctured disc seen from `x`
  have hsub : ∀ y : {y : ℂ // y ∈ ball x ε \ {x}}, (y : ℂ) - x ≠ 0 := fun y =>
    sub_ne_zero.2 y.2.2
  have hnorm : ∀ w : ℂ, w ≠ 0 → w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun w hw =>
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)])
  let dir : C({y : ℂ // y ∈ ball x ε \ {x}}, Circle) :=
    ⟨fun y => ⟨((y : ℂ) - x) / (‖(y : ℂ) - x‖ : ℂ), hnorm _ (hsub y)⟩,
      Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
        fun y => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hsub y))) _⟩
  have hdir : ∀ y : {y : ℂ // y ∈ ball x ε \ {x}},
      (‖(y : ℂ) - x‖ : ℂ) * (dir y : ℂ) = (y : ℂ) - x := fun y =>
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hsub y)))
  let emb : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun u => ⟨(u : ℂ), u.coe_ne_zero⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  -- the points `x + ρ • dir y` of the punctured disc
  have hmem : ∀ (ρ : ℝ) (u : Circle), 0 < ρ → ρ < ε → x + (ρ : ℂ) * u ∈ ball x ε \ {x} := by
    intro ρ u hρ hρε
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, Circle.norm_coe, mul_one]
      exact hρε
    · rw [Set.mem_singleton_iff, add_eq_left, mul_eq_zero]
      rintro (h0 | h0)
      · exact hρ.ne' (Complex.ofReal_eq_zero.1 h0)
      · exact u.coe_ne_zero h0
  have hρ : ∀ (t : unitInterval) (y : {y : ℂ // y ∈ ball x ε \ {x}}),
      0 < (1 - (t : ℝ)) * ‖(y : ℂ) - x‖ + t * r ∧ (1 - (t : ℝ)) * ‖(y : ℂ) - x‖ + t * r < ε := by
    intro t y
    have hy0 : 0 < ‖(y : ℂ) - x‖ := norm_pos_iff.2 (hsub y)
    have hyε : ‖(y : ℂ) - x‖ < ε := by
      have := y.2.1
      rwa [mem_ball, dist_eq_norm] at this
    have ht0 := t.2.1
    have ht1 := t.2.2
    constructor
    · rcases eq_or_lt_of_le ht0 with h0 | h0
      · rw [← h0]
        simpa using hy0
      · have : 0 ≤ (1 - (t : ℝ)) * ‖(y : ℂ) - x‖ :=
          mul_nonneg (by linarith) hy0.le
        have : 0 < (t : ℝ) * r := mul_pos h0 hr
        linarith
    · have hm : 0 < min (ε - ‖(y : ℂ) - x‖) (ε - r) := lt_min (by linarith) (by linarith)
      have h1 : (1 - (t : ℝ)) * min (ε - ‖(y : ℂ) - x‖) (ε - r) ≤
          (1 - (t : ℝ)) * (ε - ‖(y : ℂ) - x‖) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : (t : ℝ) * min (ε - ‖(y : ℂ) - x‖) (ε - r) ≤ (t : ℝ) * (ε - r) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      nlinarith [h1, h2, hm]
  -- the four maps of the deformation
  let φ₀ : C({y : ℂ // y ∈ ball x ε \ {x}}, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨g y - g x, sub_ne_zero.2 (hne y y.2)⟩,
      Continuous.subtype_mk (((hg.mono Set.sdiff_subset).domRestrict).sub continuous_const) _⟩
  let φ₄ : C({y : ℂ // y ∈ ball x ε \ {x}}, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨(y : ℂ) - x, hsub y⟩, Continuous.subtype_mk (by fun_prop) _⟩
  -- radial deformation onto the circle of radius `r`
  have hrad : Continuous fun p : unitInterval × {y : ℂ // y ∈ ball x ε \ {x}} =>
      g (x + (((1 - (p.1 : ℝ)) * ‖(p.2 : ℂ) - x‖ + p.1 * r : ℝ) : ℂ) * dir p.2) := by
    refine hg.comp_continuous ?_ fun p => (hmem _ _ (hρ p.1 p.2).1 (hρ p.1 p.2).2).1
    have hd : Continuous fun p : unitInterval × {y : ℂ // y ∈ ball x ε \ {x}} =>
        ((dir p.2 : Circle) : ℂ) :=
      continuous_subtype_val.comp (dir.continuous.comp continuous_snd)
    exact continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul hd)
  have h01 : φ₀.Homotopic ((emb.comp f).comp dir) := by
    have h1 : φ₀.Homotopic
        ⟨fun y => ⟨g (x + (r : ℂ) * dir y) - g x,
          sub_ne_zero.2 (hne _ (hmem r (dir y) hr hrε))⟩,
          Continuous.subtype_mk ((hg.comp_continuous (by fun_prop)
            fun y => (hmem r (dir y) hr hrε).1).sub continuous_const) _⟩ := by
      refine ⟨⟨⟨fun p => ⟨g (x + (((1 - (p.1 : ℝ)) * ‖(p.2 : ℂ) - x‖ + p.1 * r : ℝ) : ℂ) *
        dir p.2) - g x, sub_ne_zero.2 (hne _ (hmem _ _ (hρ p.1 p.2).1 (hρ p.1 p.2).2))⟩,
        Continuous.subtype_mk (hrad.sub continuous_const) _⟩, fun y => Subtype.ext ?_,
        fun y => Subtype.ext ?_⟩⟩
      · show g (x + (((1 - ((0 : unitInterval) : ℝ)) * ‖(y : ℂ) - x‖ +
          ((0 : unitInterval) : ℝ) * r : ℝ) : ℂ) * dir y) - g x = g y - g x
        simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        rw [hdir, add_sub_cancel]
      · show g (x + (((1 - ((1 : unitInterval) : ℝ)) * ‖(y : ℂ) - x‖ +
          ((1 : unitInterval) : ℝ) * r : ℝ) : ℂ) * dir y) - g x = g (x + (r : ℂ) * dir y) - g x
        simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    refine h1.trans (NonvanishingHomotopy.homotopic_of_segment fun t ht y => ?_)
    show (1 - t) • (g (x + (r : ℂ) * dir y) - g x) + t • ((f (dir y) : Circle) : ℂ) ≠ 0
    have hG : g (x + (r : ℂ) * dir y) - g x ≠ 0 :=
      sub_ne_zero.2 (hne _ (hmem r (dir y) hr hrε))
    rw [hf (dir y), Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul]
    refine mul_ne_zero ?_ (f (dir y)).coe_ne_zero
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have h1 : 0 < ‖g (x + (r : ℂ) * dir y) - g x‖ := norm_pos_iff.2 hG
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      simpa using h1.ne'
    · have : 0 ≤ (1 - t) * ‖g (x + (r : ℂ) * dir y) - g x‖ :=
        mul_nonneg (by linarith [ht.2]) h1.le
      linarith
  have h23 : ((emb.comp f).comp dir).Homotopic (emb.comp dir) := by
    have := (ContinuousMap.Homotopic.refl emb).comp hhom
    exact ContinuousMap.Homotopic.comp this (ContinuousMap.Homotopic.refl dir)
  have h34 : (emb.comp dir).Homotopic φ₄ := by
    refine NonvanishingHomotopy.homotopic_of_segment fun t ht y => ?_
    show (1 - t) • ((dir y : Circle) : ℂ) + t • ((y : ℂ) - x) ≠ 0
    rw [← hdir y, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul]
    refine mul_ne_zero ?_ (dir y).coe_ne_zero
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have h1 : 0 < ‖(y : ℂ) - x‖ := norm_pos_iff.2 (hsub y)
    rcases eq_or_lt_of_le ht.2 with h0 | h0
    · rw [h0]
      simpa using h1.ne'
    · have : 0 ≤ t * ‖(y : ℂ) - x‖ := mul_nonneg ht.1 h1.le
      linarith
  exact ⟨hg.continuousAt (ball_mem_nhds x hε), ε, hε, φ₀, φ₄, fun y => rfl, fun y => rfl,
    h01.trans (h23.trans h34)⟩

/-- **Orientation-preserving maps of the plane.** A map `g` of the complex plane preserves
orientation at `x` if and only if, on some disc around `x`, it is continuous, takes the value
`g x` only at `x`, and on every circle of the disc around `x` the loop `u ↦ g (x + r u) - g x` has
a direction `f` that is homotopic to the identity of the circle: its winding number is one. -/
theorem isOrientationPreservingAt_iff {g : ℂ → ℂ} {x : ℂ} :
    IsOrientationPreservingAt g x ↔ ∃ ε : ℝ, 0 < ε ∧ ContinuousOn g (ball x ε) ∧
      (∀ y ∈ ball x ε \ {x}, g y ≠ g x) ∧ ∀ r : ℝ, 0 < r → r < ε →
        ∃ f : C(Circle, Circle), (∀ u : Circle,
          g (x + r * u) - g x = ‖g (x + r * u) - g x‖ * f u) ∧
          f.Homotopic (ContinuousMap.id Circle) := by
  constructor
  · intro h
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 h.eventually_continuousAt
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 h.eventually_ne)
    obtain ⟨δ₃, hδ₃, h₃⟩ := h.exists_homotopic_id_circle
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun y hy => ?_, fun y hy => ?_,
      fun r hr hrε => (h₃ r hr (hrε.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2⟩
    · exact (h₁ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))).continuousWithinAt
    · exact h₂ (lt_of_lt_of_le (mem_ball.1 hy.1) ((min_le_right _ _).trans (min_le_left _ _)))
        hy.2
  · rintro ⟨ε, hε, hg, hne, hr⟩
    obtain ⟨f, hf, hhom⟩ := hr (ε / 2) (half_pos hε) (half_lt_self hε)
    exact isOrientationPreservingAt_of_homotopic_id_circle (half_pos hε) (half_lt_self hε) hg hne
      hf hhom

/-- **Holomorphic maps preserve orientation.** A map of the complex plane that is continuous near
`z` and complex differentiable at `z` with non-zero derivative preserves orientation at `z`: its
real derivative, the multiplication by `c`, has determinant `|c|²`. -/
theorem isOrientationPreservingAt_of_hasDerivAt {g : ℂ → ℂ} {c z : ℂ} (hg : HasDerivAt g c z)
    (hc : c ≠ 0) (hcont : ∀ᶠ y in 𝓝 z, ContinuousAt g y) : IsOrientationPreservingAt g z := by
  refine isOrientationPreservingAt_of_hasFDerivAt (hg.hasFDerivAt.restrictScalars ℝ) hcont ?_
  have : 0 < Complex.normSq c := Complex.normSq_pos.2 hc
  simpa [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq] using this

/-- A complex power map preserves orientation away from the origin. -/
theorem isOrientationPreservingAt_pow_of_ne_zero {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    IsOrientationPreservingAt (fun w : ℂ => w ^ n) z :=
  isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_pow n z)
    (mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ hz))
    (Filter.Eventually.of_forall fun _ => (continuous_pow n).continuousAt)

/-- **Power maps.** The map `w ↦ w ^ n` of the complex plane preserves orientation at `z` exactly
when it is the identity (`n = 1`), or it is not constant (`n ≠ 0`) and `z` is not the branch
point `0`: at the origin its local degree is `n`. -/
theorem isOrientationPreservingAt_pow_iff (n : ℕ) (z : ℂ) :
    IsOrientationPreservingAt (fun w : ℂ => w ^ n) z ↔ n = 1 ∨ (n ≠ 0 ∧ z ≠ 0) := by
  constructor
  · intro h
    have hn : n ≠ 0 := by
      rintro rfl
      refine not_isOrientationPreservingAt_of_eventually_add_smul (g := fun w : ℂ => w ^ 0)
        (x := z) one_ne_zero (Filter.Eventually.of_forall fun t => ?_) h
      simp
    by_cases hz : z = 0
    · left
      subst hz
      obtain ⟨ε, hε, hr⟩ := h.exists_homotopic_id_circle
      obtain ⟨-, f, hf, hhom⟩ := hr (ε / 2) (half_pos hε) (half_lt_self hε)
      have hdeg : Circle.degree f = 1 := by
        rw [Circle.degree_eq_of_homotopic hhom, Circle.degree_id]
      have hf' : f = ⟨fun u : Circle => u ^ (n : ℤ), continuous_zpow (n : ℤ)⟩ := by
        refine ContinuousMap.ext fun u => Circle.ext ?_
        have h2 := hf u
        have hr0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε).ne'
        simp only [zero_add, zero_pow hn, sub_zero, mul_pow, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le, Circle.norm_coe, one_pow,
          mul_one] at h2
        have h3 : ((ε / 2 : ℝ) : ℂ) ^ n * (u : ℂ) ^ n = ((ε / 2 : ℝ) : ℂ) ^ n * f u := by
          rw [h2]
          push_cast
          ring
        have h4 := mul_left_cancel₀ (pow_ne_zero n hr0) h3
        show (f u : ℂ) = ((u ^ (n : ℤ) : Circle) : ℂ)
        rw [← h4, zpow_natCast, Circle.coe_pow]
      rw [hf', Circle.degree_zpow] at hdeg
      exact_mod_cast hdeg
    · exact Or.inr ⟨hn, hz⟩
  · rintro (rfl | ⟨hn, hz⟩)
    · have e : (fun w : ℂ => w ^ 1) = id := funext fun w => pow_one w
      rw [e]
      exact isOrientationPreservingAt_id z
    · exact isOrientationPreservingAt_pow_of_ne_zero hn hz

end Complex
