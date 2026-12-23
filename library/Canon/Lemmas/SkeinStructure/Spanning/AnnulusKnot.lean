/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.Heights
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.SkeinStructure.Spanning.AnnulusCoordinates
import Canon.Lemmas.SkeinStructure.Spanning.HelixKnot
import Canon.Lemmas.SkeinStructure.Spanning.WindingHeight

/-!
# Knots over diagrams of the annulus

Over a diagram of one curve of winding number `k` in the annulus there is a knot isotopic to the
helix with `k` turns.  Put the parameter `0` at a point where the distance across the annulus is
largest, let the height increase on a short interval around it and decrease on the rest of the
curve: then two points of the knot with one height and one place around the annulus have different
places across it, and the curve can be straightened.

## Main results

* `SkeinStructure.Spanning.exists_window`: the short interval.
* `SkeinStructure.Spanning.exists_heights_mem_of_helixClass_mem`: heights on a diagram of one
  curve over which the knot lies in every submodule which contains the helix.
-/

open Set Function Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Skein.Fibred Homfly

/-- A function which grows by `k` over a period grows by `m k` over `m` periods. -/
theorem apply_add_intCast_mul {x : ℝ → ℝ} {k : ℤ} (hk : ∀ s, x (s + 1) = x s + k) (m : ℤ) (s : ℝ) :
    x (s + m) = x s + m * k := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hk, ih]; ring
  | pred n ih =>
    have h := hk (s + ((-n - 1 : ℤ) : ℝ))
    rw [show s + ((-n - 1 : ℤ) : ℝ) + 1 = s + ((-n : ℤ) : ℝ) by push_cast; ring, ih] at h
    push_cast at h ⊢
    linarith

variable {x y : ℝ → ℝ} {k : ℤ}

/-- **The short interval around a maximum.** -/
theorem exists_window (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hk : ∀ s, x (s + 1) = x s + k) (hv : ∀ s, deriv y s = 0 → deriv x s ≠ 0)
    (htr : ∀ s t, y s = y t → (∃ n : ℤ, x t = x s + n) → deriv y s = 0 → deriv y t = 0 →
      ∃ m : ℤ, t = s + m)
    (hmax : ∀ t, y t ≤ y 0) (hx0 : x 0 = 0) :
    ∃ η, 0 < η ∧ η < 4⁻¹ ∧ deriv x η ≠ 0 ∧ deriv x (-η) ≠ 0 ∧
      ∀ a ∈ Icc (-η) η, ∀ b ∈ Icc η (1 - η), (∃ n : ℤ, x b = x a + n) →
        (∃ m : ℤ, b = a + m) ∨ y b < y a ∧ cos (2 * π * b) < cos (2 * π * a) := by
  have hd0 : ∀ t, y t = y 0 → deriv y t = 0 := fun t ht =>
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun u => ht ▸ hmax u)
  have hdx : ContinuousAt (deriv x) 0 := (hx.continuous_deriv (by simp)).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hdx.eventually_ne (hv 0 (hd0 0 rfl))).and
      ((hx.continuous.continuousAt (x := (0 : ℝ))).eventually_mem
          (show Ioo (-2⁻¹ : ℝ) 2⁻¹ ∈ 𝓝 (x 0) by
        rw [hx0]; exact Ioo_mem_nhds (by norm_num) (by norm_num))))
  set η₀ := min (ε / 2) 8⁻¹
  have hη₀ : 0 < η₀ := lt_min (half_pos hε) (by norm_num)
  have hη₀' : η₀ ≤ 8⁻¹ := min_le_right _ _
  have hwin : ∀ t ∈ Icc (-η₀) η₀, deriv x t ≠ 0 ∧ x t ∈ Ioo (-2⁻¹ : ℝ) 2⁻¹ := fun t ht =>
    hball (by
      rw [Real.dist_0_eq_abs]
      exact (abs_le.2 ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
  have hinj : ∀ p ∈ Icc (-η₀) η₀, ∀ q ∈ Icc (-η₀) η₀, (∃ n : ℤ, x q = x p + n) → q = p := by
    rintro p hp q hq ⟨n, hn⟩
    have hp' := (hwin p hp).2
    have hq' := (hwin q hq).2
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hp'.2, hq'.1], by linarith [hp'.1, hq'.2]⟩
      exact_mod_cast this)
    rw [hn0, Int.cast_zero, add_zero] at hn
    by_contra hpq
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt hx.continuous.continuousOn hn
      exact (hwin c ⟨hq.1.trans hc.1.le, hc.2.le.trans hp.2⟩).1 hc0
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt hx.continuous.continuousOn hn.symm
      exact (hwin c ⟨hp.1.trans hc.1.le, hc.2.le.trans hq.2⟩).1 hc0
  set f : ℝ → ℝ := fun t => y t + cos (2 * π * x t)
  have hf : Continuous f := hy.continuous.add (by fun_prop)
  obtain ⟨b₀, hb₀, hb₀max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show η₀ ≤ 1 - η₀ by linarith)) hf.continuousOn
  have hlt : f b₀ < f 0 := by
    have h0 : f 0 = y 0 + 1 := by simp [f, hx0]
    have hle : f b₀ ≤ f 0 := by rw [h0]; exact add_le_add (hmax b₀) (cos_le_one _)
    refine hle.lt_of_ne fun he => ?_
    have hy0 : y b₀ = y 0 := by linarith [hmax b₀, cos_le_one (2 * π * x b₀)]
    have hc1 : cos (2 * π * x b₀) = 1 := by
      rw [h0] at he
      simp only [f] at he
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc1
    obtain ⟨m, hm⟩ := htr 0 b₀ hy0.symm ⟨n, by
      rw [hx0, zero_add]; exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩ (hd0 0 rfl)
      (hd0 b₀ hy0)
    rw [zero_add] at hm
    have h1 : (0 : ℤ) < m := by exact_mod_cast hm ▸ hη₀.trans_le hb₀.1
    have h2 : m < 1 := by exact_mod_cast hm ▸ hb₀.2.trans_lt (by linarith : 1 - η₀ < (1 : ℝ))
    omega
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1
    (hf.continuousAt.eventually_mem (Ioi_mem_nhds hlt))
  set η := min (ε' / 2) η₀
  have hη : 0 < η := lt_min (half_pos hε') hη₀
  have hle : η ≤ η₀ := min_le_right _ _
  refine ⟨η, hη, by linarith, (hwin η ⟨by linarith, hle⟩).1,
    (hwin (-η) ⟨by linarith, by linarith⟩).1, fun a ha b hb hab => ?_⟩
  have ha₀ : a ∈ Icc (-η₀) η₀ := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨n, hn⟩ := hab
  rcases le_or_gt b η₀ with h1 | h1
  · exact Or.inl ⟨0, by simp [hinj a ha₀ b ⟨by linarith [hb.1], h1⟩ ⟨n, hn⟩]⟩
  rcases le_or_gt (1 - η₀) b with h2 | h2
  · refine Or.inl ⟨1, ?_⟩
    have := hinj a ha₀ (b - 1) ⟨by linarith, by linarith [hb.2]⟩ ⟨n - k, by
      have := hk (b - 1)
      rw [sub_add_cancel] at this
      push_cast
      linarith⟩
    push_cast
    linarith
  refine Or.inr ⟨?_, ?_⟩
  · have hfb : f b ≤ f b₀ := hb₀max ⟨h1.le, h2.le⟩
    have hfa : f b₀ < f a := hball' (by
      rw [Real.dist_0_eq_abs]
      exact (abs_le.2 ha).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε')))
    have hcos : cos (2 * π * x b) = cos (2 * π * x a) := by
      rw [hn, mul_add, show 2 * π * (n : ℝ) = n * (2 * π) by ring, cos_add_int_mul_two_pi]
    simp only [f] at hfb hfa
    linarith
  · refine (cos_lt_cos_two_pi_mul hη₀ h1 h2).trans_le ?_
    rw [← cos_abs (2 * π * a), abs_mul, abs_of_pos two_pi_pos]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (mul_le_mul_of_nonneg_left (abs_le.2 ha₀) two_pi_pos.le)

/-- The curve lifted by the winding height, pulled straight across the annulus. -/
theorem isCoreFamily_straighten (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hk : ∀ s, x (s + 1) = x s + k) (hyp : Periodic y 1) {η σ : ℝ} (hσ : σ ≠ 0) (hη : 0 < η)
    (hη' : η < 4⁻¹) (hdp : deriv x η ≠ 0) (hdn : deriv x (-η) ≠ 0)
    (hwin : ∀ a ∈ Icc (-η) η, ∀ b ∈ Icc η (1 - η), (∃ n : ℤ, x b = x a + n) →
      (∃ m : ℤ, b = a + m) ∨ y b < y a ∧ cos (2 * π * b) < cos (2 * π * a)) :
    IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u => annulusCurve x
      (fun s => (1 - u) * y s + u * cos (2 * π * s))
      (fun s => σ * windingHeight (cos (2 * π * η)) s) := by
  have hr := abs_cos_two_pi_mul_lt_one hη hη'
  have hcosm : ∀ (m : ℤ) (s : ℝ), cos (2 * π * (s + m)) = cos (2 * π * s) := fun m s => by
    rw [mul_add, mul_comm (2 * π) (m : ℝ), cos_add_int_mul_two_pi]
  have hym : ∀ (m : ℤ) (s : ℝ), y (s + m) = y s := fun m s => by
    simpa using hyp.int_mul m s
  refine isCoreFamily_annulusCurve (k := k) (by fun_prop) (by fun_prop)
    (contDiff_const.mul (contDiff_windingHeight contDiff_const fun _ => hr))
    (fun _ => hk) (fun u s => ?_) (fun u => fun s => by simp only [windingHeight_periodic _ s])
    (fun u _ s _ hh => ?_) (fun u hu s s' hy' hh hxs => ?_)
  · simp only [hyp s, show cos (2 * π * (s + 1)) = cos (2 * π * s) by simpa using hcosm 1 s]
  · rw [deriv_const_mul_field, mul_eq_zero] at hh
    have hc := (deriv_windingHeight_eq_zero hr).1 (hh.resolve_left hσ)
    obtain ⟨m, hm⟩ := cos_eq_cos_iff.1 hc
    have hper : ∀ t : ℝ, deriv x (t + m) = deriv x t := fun t => by
      rw [← deriv_comp_add_const, show (fun u => x (u + (m : ℝ))) = fun u => x u + m * k from
        funext fun u => apply_add_intCast_mul hk m u, deriv_add_const]
    rcases hm with hm | hm
    · have e : η = s + m := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      rwa [e, hper] at hdp
    · have e : s = -η + m := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      rwa [e, hper]
  · obtain ⟨n, hn⟩ := hxs
    rcases windingHeight_eq_windingHeight hη hη' (mul_left_cancel₀ hσ hh) with
      h | ⟨a, b, ha, hb, hab⟩
    · exact h
    have key : ∀ p q : ℝ, (∃ m : ℤ, a = p + m) → (∃ m : ℤ, b = q + m) →
        (1 - u) * y p + u * cos (2 * π * p) = (1 - u) * y q + u * cos (2 * π * q) →
        (∃ n : ℤ, x q = x p + n) → ∃ m : ℤ, q = p + m := by
      rintro p q ⟨m, rfl⟩ ⟨m', rfl⟩ he ⟨n', hn'⟩
      rcases hwin _ ha _ hb ⟨n' + (m' - m) * k, by
          rw [apply_add_intCast_mul hk, apply_add_intCast_mul hk, hn']; push_cast; ring⟩ with
        ⟨j, hj⟩ | ⟨h1, h2⟩
      · exact ⟨m + j - m', by push_cast; linarith⟩
      · rw [hcosm, hcosm] at h2
        rw [hym, hym] at h1
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0] at he; linarith
        · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h1).le]
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key s s' h1 h2 hy' ⟨n, hn⟩
    · obtain ⟨m, hm⟩ := key s' s h1 h2 hy'.symm ⟨-n, by push_cast; linarith⟩
      exact ⟨-m, by push_cast; linarith⟩

/-- The straight curve lifted by the winding height, turned into the helix. -/
theorem isCoreFamily_turn (hx : ContDiff ℝ ∞ x) (hk : ∀ s, x (s + 1) = x s + k) {r σ : ℝ}
    (hσ : σ ≠ 0) (hr : |r| < 1) :
    IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u => annulusCurve
      (fun s => (1 - u) * x s + u * (k * s)) (fun s => cos (2 * π * s))
      (fun s => σ * windingHeight (r * cos (π / 2 * u)) s) := by
  have hru : ∀ u, |r * cos (π / 2 * u)| < 1 := fun u => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one _)).trans_lt hr
  refine isCoreFamily_annulusCurve (k := k) (by fun_prop) (by fun_prop)
    (contDiff_const.mul (contDiff_windingHeight (by fun_prop) hru))
    (fun u s => by rw [hk]; ring) (fun u s => by simp [mul_add])
    (fun u => fun s => by simp only [windingHeight_periodic _ s])
    (fun u _ s hy' hh => ?_) (fun u _ s s' hy' hh _ => ?_)
  · exfalso
    have hdc : HasDerivAt (fun t => cos (2 * π * t)) (-sin (2 * π * s) * (2 * π * 1)) s :=
      ((hasDerivAt_id s).const_mul (2 * π)).cos
    rw [hdc.deriv] at hy'
    rw [deriv_const_mul_field, mul_eq_zero] at hh
    have hc := (deriv_windingHeight_eq_zero (hru u)).1 (hh.resolve_left hσ)
    simp [pi_ne_zero] at hy'
    have h3 := sin_sq_add_cos_sq (2 * π * s)
    rw [hy', hc] at h3
    have h4 := hru u
    rw [abs_lt] at h4
    nlinarith
  · have hh' := mul_left_cancel₀ hσ hh
    rw [windingHeight, windingHeight, hy',
      div_left_inj' (windingHeight_den_pos (hru u) s').ne'] at hh'
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hy'.symm hh'.symm)
    exact ⟨m, by nlinarith [pi_pos]⟩

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **A knot over a diagram of one curve in the annulus which is a helix.**  Let the framing
parameter be a unit.  On a diagram of one curve there are heights over which every lift lies in
the submodules which contain the helix of the same winding number. -/
theorem exists_heights_mem_of_helixClass_mem (ha : IsUnit a) {γ : Fin 1 → ℝ → Circle × ℝ}
    (h : IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) γ) :
    ∃ (k : ℤ) (g : Fin 1 → ℝ → ℝ) (hg : IsHeights γ g),
      ∀ (r : ℝ) (hr : IsGap γ g r)
        (S : Submodule R (FramedSkeinAlgebra annulusOrientation a z δ)),
        helixClass a z δ k ∈ S →
          FramedSkein.mk _ a z δ _ (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  obtain ⟨X, Y, k, hX, hY, hXk, hYp, hγ, hv, htr⟩ := exists_annulus_coordinates h
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hY.continuous.continuousOn
  have hmax : ∀ t, Y t ≤ Y t₀ := fun t => by
    have h1 := ht₀ (show Int.fract t ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
    have h2 : Y (Int.fract t) = Y t := by
      rw [← Int.self_sub_floor]; simpa using hYp.sub_int_mul_eq (x := t) ⌊t⌋
    simpa [h2] using h1
  -- put the maximum at the parameter `0` and at the place `0` around the annulus
  set x : ℝ → ℝ := fun s => X (s + t₀) - X t₀ with hxdef
  set y : ℝ → ℝ := fun s => Y (s + t₀) with hydef
  have hx : ContDiff ℝ ∞ x := by fun_prop
  have hy : ContDiff ℝ ∞ y := by fun_prop
  have hxk : ∀ s, x (s + 1) = x s + k := fun s => by
    simp only [hxdef, show s + 1 + t₀ = s + t₀ + 1 by ring, hXk]; ring
  have hyp : Periodic y 1 := fun s => by
    simp only [hydef, show s + 1 + t₀ = s + t₀ + 1 by ring]; exact hYp _
  have hdx : ∀ s, deriv x s = deriv X (s + t₀) := fun s => by
    rw [hxdef, deriv_sub_const_fun, deriv_comp_add_const]
  have hdy : ∀ s, deriv y s = deriv Y (s + t₀) := fun s => by rw [hydef, deriv_comp_add_const]
  obtain ⟨η, hη, hη', hdp, hdn, hwin⟩ := exists_window hx hy hxk
    (fun s h0 => by rw [hdx]; exact hv _ (hdy s ▸ h0))
    (fun s t h1 ⟨n, hn⟩ h2 h3 => by
      obtain ⟨m, hm⟩ := htr (s + t₀) (t + t₀) h1 ⟨n, by simp only [hxdef] at hn; linarith⟩
        (hdy s ▸ h2) (hdy t ▸ h3)
      exact ⟨m, by linarith⟩)
    (fun t => by simpa [hydef] using hmax (t + t₀)) (by simp [hxdef])
  set σ := helixSign k
  have hσ : σ ≠ 0 := fun h0 => by
    have := helixSign_mul_self k
    simp [σ] at h0
    simp [h0] at this
  set G : ℝ → ℝ := fun s => σ * windingHeight (cos (2 * π * η)) s with hGdef
  have hr₀ := abs_cos_two_pi_mul_lt_one hη hη'
  have hA := isCoreFamily_straighten hx hy hxk hyp hσ hη hη' hdp hdn hwin
  have hB := isCoreFamily_turn hx hxk (r := cos (2 * π * η)) hσ hr₀
  have hA0 := hA.2 0 (left_mem_Icc.2 zero_le_one)
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_const.mul ((contDiff_windingHeight contDiff_const fun _ => hr₀).comp
      (contDiff_const.prodMk contDiff_id) (g := fun q : ℝ × ℝ => windingHeight _ q.2)
      (f := fun s => ((0 : ℝ), s)))
  have hGp : Periodic G 1 := fun s => by simp only [hGdef, windingHeight_periodic _ s]
  -- moving the parameter and the rotation back
  have hS : IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u => annulusCurve
      (fun s => x (s + (u - 1) * t₀) + (1 - u) * X t₀) (fun s => y (s + (u - 1) * t₀))
      (fun s => G (s + (u - 1) * t₀)) := by
    refine isCoreFamily_annulusCurve (k := k) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun u s => ?_) (fun u s => ?_) (fun u s => ?_)
      (fun u _ s h1 h2 => ?_) (fun u _ s s' h1 h2 ⟨n, hn⟩ => ?_)
    · rw [show s + 1 + (u - 1) * t₀ = s + (u - 1) * t₀ + 1 by ring, hxk]; ring
    · simp only [show s + 1 + (u - 1) * t₀ = s + (u - 1) * t₀ + 1 by ring, hyp _]
    · simp only [show s + 1 + (u - 1) * t₀ = s + (u - 1) * t₀ + 1 by ring, hGp _]
    · rw [deriv_comp_add_const] at h1 h2
      rw [deriv_add_const, deriv_comp_add_const]
      intro h3
      rw [hGdef, deriv_const_mul_field, mul_eq_zero] at h2
      exact hv _ (hdy _ ▸ h1) (hdx _ ▸ h3)
    · have he : annulusCurve x y G 0 (s + (u - 1) * t₀) =
          annulusCurve x y G 0 (s' + (u - 1) * t₀) := by
        simp only [annulusCurve, h1, h2]
        rw [show x (s + (u - 1) * t₀) = x (s' + (u - 1) * t₀) - n by linarith]
        refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨-n, ?_⟩) rfl) rfl
        push_cast
        ring
      have hA0' : IsCoreSystem (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (annulusCurve x y G) := by
        convert hA0 using 2
        simp
      obtain ⟨m, hm⟩ := (hA0'.2.2.2.1 0 0 (s + (u - 1) * t₀) (s' + (u - 1) * t₀) he).2
      exact ⟨m, by linarith⟩
  have hS0 := hS.2 0 (left_mem_Icc.2 zero_le_one)
  have hcore : ∀ i s, (γ i s, G (s - t₀)) = annulusCurve
      (fun s => x (s + (0 - 1) * t₀) + (1 - 0) * X t₀) (fun s => y (s + (0 - 1) * t₀))
      (fun s => G (s + (0 - 1) * t₀)) i s := fun i s => by
    simp [annulusCurve, hγ, hxdef, hydef, sub_eq_add_neg]
  have hg : IsHeights γ fun _ s => G (s - t₀) := by
    refine ⟨fun _ => hGs.comp (contDiff_id.sub contDiff_const), fun _ s => ?_,
      fun i t j t' heq hne he => hne ?_⟩
    · simp only [show s + 1 - t₀ = s - t₀ + 1 by ring, hGp _]
    · exact hS0.2.2.2.1 i j t t' (by simp only; rw [← hcore, ← hcore, heq, he])
  refine ⟨k, fun _ s => G (s - t₀), hg, fun r hr S hk' => ?_⟩
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := by simp
  obtain ⟨b₁, hb₁, hb₁c⟩ := (hA.2 0 (left_mem_Icc.2 zero_le_one)).exists_isBandFamily (by simp)
  obtain ⟨b₂, hb₂, hb₂c⟩ := (hA.2 1 (right_mem_Icc.2 zero_le_one)).exists_isBandFamily (by simp)
  rw [mk_mem_iff_of_isCoreFamily S hE ha hS _ hb₁ (fun i s => ?_) (fun i s => ?_),
    mk_mem_iff_of_isCoreFamily S hE ha hA hb₁ hb₂ hb₁c hb₂c,
    mk_mem_iff_of_isCoreFamily S hE ha hB hb₂ (isBandFamily_helixBand k) (fun i s => ?_)
      (fun i s => ?_)]
  · exact hk'
  · rw [hb₂c]
    simp [annulusCurve]
  · rw [helixBand_core]
    simp [annulusCurve, σ]
  · rw [← hcore]
    simp [liftBands_apply]
  · rw [hb₁c]
    simp [annulusCurve, hGdef]

end SkeinStructure.Spanning
