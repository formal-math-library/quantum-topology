import Canon.Lemmas.Manifold3.AxisGerm.Interpolate
import Canon.Lemmas.Manifold3.AxisGerm.Proofs.ClosedTube

/-!
# A germ along a line as that of a bounded homeomorphism

A homeomorphism near a segment of the axis of `ℂ × ℝ` that fixes the axis is near `0`, up to a
reflection, a homeomorphism of `ℂ × ℝ` that fixes the axis, is the identity from the radius one on
and moves points a bounded distance.

Route: made periodic the germ closes up to a tube about the core of the solid torus; the
homeomorphism that this tube has by `exists_homeomorph_eventuallyEq` is lifted to `ℂ × ℝ`.

## Main results

* `Manifold3.AxisGerm.exists_bounded`
-/

noncomputable section

open Set Metric Topology Real Filter

namespace Manifold3.AxisGerm

open Canon.CoreStraightening

/-- A bounded homeomorphism of the infinite cylinder that covers a power map of the core, `a` being
a unit, covers the identity of the core. -/
theorem apply_axis {H : ℂ × ℝ ≃ₜ ℂ × ℝ} {C : ℝ} (hC : ∀ p, ‖H p - p‖ ≤ C) {a : ℤ}
    (ha : a = 1 ∨ a = -1)
    (hH : ∀ t : ℝ, unroll (H (0, t)) = (Circle.exp (2 * π * t) ^ a, 0)) :
    a = 1 ∧ Circle.exp (2 * π * (H 0).2) = 1 ∧ ∀ t : ℝ, H (0, t) = (0, t + (H 0).2) := by
  have h0 : Circle.exp (2 * π * (H 0).2) = 1 := by
    have h := congrArg Prod.fst (hH 0)
    rwa [mul_zero, Circle.exp_zero, one_zpow] at h
  have key : ∀ t : ℝ, (H (0, t)).2 = a * t + (H 0).2 := fun t => by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : ℝ => 2 * π * (H (0, t)).2) (g₂ := fun t : ℝ => 2 * π * (a * t + (H 0).2))
      (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 (by simp [← Prod.zero_eq_mk])
    · exact mul_left_cancel₀ two_pi_pos.ne' (congrFun h t)
    · have h1 : Circle.exp (2 * π * (H (0, t)).2) = Circle.exp (2 * π * t) ^ a :=
        congrArg Prod.fst (hH t)
      simp only [Function.comp_apply]
      rw [h1, mul_add, Circle.exp_add, h0, mul_one, ← Circle.exp_intCast_mul]
      congr 1
      ring
  have ha1 : a = 1 := by
    refine ha.resolve_right fun h => ?_
    set t := C + |(H 0).2| + 1
    have h1 : |(H (0, t) - (0, t)).2| ≤ C := (norm_snd_le _).trans (hC (0, t))
    have h2 := (norm_nonneg _).trans (hC 0)
    rw [Prod.snd_sub, key, h] at h1
    push_cast at h1
    linarith [neg_le_of_abs_le h1, le_abs_self (H 0).2, abs_nonneg (H 0).2]
  subst ha1
  exact ⟨rfl, h0, fun t => Prod.ext (congrArg Prod.snd (hH t)) (by rw [key, Int.cast_one, one_mul])⟩

/-- Conjugation or the identity of the plane, over the line. -/
def mirror (c : ℤ) : ℂ × ℝ ≃ₜ ℂ × ℝ := (signConj c).toHomeomorph.prodCongr (Homeomorph.refl ℝ)

theorem mirror_apply (c : ℤ) (p : ℂ × ℝ) : mirror c p = (signConj c p.1, p.2) := rfl

theorem mirror_mirror (c : ℤ) (p : ℂ × ℝ) : mirror c (mirror c p) = p :=
  Prod.ext (signConj_signConj c _) rfl

/-- A germ along a segment of the axis that fixes the axis is near `0`, up to a reflection, that of
a homeomorphism that fixes the axis, is the identity from the radius one on and moves points a
bounded distance. -/
theorem exists_bounded (g : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (hg : ∀ t ∈ Icc (-1 : ℝ) 2, ((0 : ℂ), t) ∈ g.source ∧ g (0, t) = (0, t)) :
    ∃ (H : ℂ × ℝ ≃ₜ ℂ × ℝ) (C : ℝ) (c : ℤ), (∀ p, 1 ≤ ‖p.1‖ → H p = p) ∧ (∀ p, ‖H p - p‖ ≤ C) ∧
      (∀ t, H (0, t) = (0, t)) ∧ ∀ᶠ p in 𝓝 0, H p = g (mirror c p) := by
  obtain ⟨G, hG, hper, hGg⟩ := exists_periodic g hg
  obtain ⟨β, hβ, hβ0, hβG⟩ := exists_closed G hG hper
  obtain ⟨h, a, b, c, ha, hh, hhβ⟩ := exists_homeomorph_eventuallyEq hβ hβ0
  obtain ⟨H, C, hHh, hH1, hHC⟩ := exists_lift h hh
  obtain ⟨rfl, hk, hH0⟩ := apply_axis hHC ha fun t => by
    rw [hHh, unroll, hhβ.self_of_nhds, turn_apply, map_zero, mul_zero, hβ0]
  set k := (H 0).2
  -- the shift and the turn that are still needed
  let ν : ℂ → ℝ := fun w => min 1 (max 0 (2 - 2 * ‖w‖))
  have hν : Continuous ν := by fun_prop
  have hν1 : ∀ w, ‖w‖ ≤ 1 / 2 → ν w = 1 := fun w hw =>
    min_eq_left (le_max_of_le_right (by linarith))
  have hν0 : ∀ w, 1 ≤ ‖w‖ → ν w = 0 := fun w hw => by
    show min 1 (max 0 _) = (0 : ℝ)
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hνn : ∀ (u : Circle) (w : ℂ), ν (u * w) = ν w := fun u w =>
    congrArg (fun r => min 1 (max 0 (2 - 2 * r))) (by rw [norm_mul, Circle.norm_coe, one_mul])
  let S : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun p => (p.1, p.2 - k * ν p.1)
      invFun := fun p => (p.1, p.2 + k * ν p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Y : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun p => (Circle.exp (-(2 * π * p.2) * b * ν p.1) * p.1, p.2)
      invFun := fun p => (Circle.exp (2 * π * p.2 * b * ν p.1) * p.1, p.2)
      left_inv := fun p => Prod.ext (by
        simp only [hνn]
        rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
        simp) rfl
      right_inv := fun p => Prod.ext (by
        simp only [hνn]
        rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
        simp) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Y' := (mirror c).trans (Y.trans (mirror c))
  have hYn : ∀ p, ‖(Y' p).1‖ = ‖p.1‖ := fun p => by
    show ‖signConj c (Circle.exp _ * signConj c p.1)‖ = _
    rw [norm_signConj, norm_mul, Circle.norm_coe, one_mul, norm_signConj]
  have hY2 : ∀ p, (Y' p).2 = p.2 := fun p => rfl
  have hY1 : ∀ p, 1 ≤ ‖p.1‖ → Y' p = p := fun p hp => by
    have e : Y (mirror c p) = mirror c p := Prod.ext (by
      show (Circle.exp (_ * ν (signConj c p.1)) : ℂ) * _ = _
      rw [hν0 _ (by rwa [norm_signConj]), mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]) rfl
    show mirror c (Y (mirror c p)) = p
    rw [e, mirror_mirror]
  have hY0 : ∀ t, Y' (0, t) = (0, t) := fun t => Prod.ext (norm_eq_zero.1 (by
    rw [hYn, norm_zero])) rfl
  -- the germ at the origin
  have hf0 : mirror c 0 = 0 := Prod.ext (map_zero (signConj c)) rfl
  have hgf : Tendsto (fun p => g (mirror c p)) (𝓝 0) (𝓝 0) := by
    have h0 := hg 0 (by norm_num)
    have h1 : Tendsto (mirror c) (𝓝 0) (𝓝 0) := by simpa [hf0] using (mirror c).continuous.tendsto 0
    have h2 : Tendsto g (𝓝 0) (𝓝 0) := by
      have := (g.continuousAt h0.1).tendsto
      rwa [h0.2] at this
    exact h2.comp h1
  have hHg : ∀ᶠ p in 𝓝 0, H (Y' p) = ((g (mirror c p)).1, (g (mirror c p)).2 + k) := by
    obtain ⟨e, he, hue⟩ := isLocalHomeomorph_unroll (0, k)
    have hY : Tendsto Y' (𝓝 0) (𝓝 0) := by
      have h := Y'.continuous.tendsto (0, 0)
      rwa [hY0] at h
    have hf : Tendsto (mirror c) (𝓝 0) (𝓝 0) := by simpa [hf0] using (mirror c).continuous.tendsto 0
    have h1 : Tendsto (fun p => H (Y' p)) (𝓝 0) (𝓝 (0, k)) := by
      have h2 := H.continuous.tendsto (0, 0)
      rw [hH0, zero_add] at h2
      exact h2.comp hY
    have h2 : Tendsto (fun p => ((g (mirror c p)).1, (g (mirror c p)).2 + k)) (𝓝 0) (𝓝 (0, k)) := by
      simpa using hgf.fst_nhds.prodMk_nhds (hgf.snd_nhds.add_const k)
    filter_upwards [h1.eventually (e.open_source.mem_nhds he),
      h2.eventually (e.open_source.mem_nhds he), hY.fst_nhds.eventually hhβ, hf.eventually hβG,
      hf.eventually hGg, hf.fst_nhds.eventually (closedBall_mem_nhds 0 one_half_pos)]
      with p hp1 hp2 hp3 hp4 hp5 hp6
    refine e.injOn hp1 hp2 ?_
    rw [← hue, hHh]
    have e1 : turn ha b c (unroll (Y' p)) = unroll (mirror c p) := by
      rw [turn_apply]
      refine Prod.ext (zpow_one _) ?_
      show ((Circle.exp (2 * π * p.2) ^ b : Circle) : ℂ) * signConj c (signConj c
        (Circle.exp (-(2 * π * p.2) * b * ν (signConj c p.1)) * signConj c p.1)) = signConj c p.1
      rw [signConj_signConj, hν1 (signConj c p.1) (mem_closedBall_zero_iff.1 hp6), ← mul_assoc,
        ← Circle.coe_mul,
        ← Circle.exp_intCast_mul, ← Circle.exp_add]
      ring_nf
      simp
    have e2 : unroll ((g (mirror c p)).1, (g (mirror c p)).2 + k) = unroll (g (mirror c p)) :=
      Prod.ext (by simp [unroll, mul_add, Circle.exp_add, hk]) rfl
    rw [e2, ← hp5, ← hp4, ← e1]
    exact hp3 _
  refine ⟨Y'.trans (H.trans S), |k| + C + 2, c, fun p hp => ?_, fun p => ?_, fun t => ?_, ?_⟩
  · show S (H (Y' p)) = p
    rw [hY1 p hp, hH1 p hp]
    exact Prod.ext rfl (by simp [S, hν0 _ hp])
  · have h1 : ‖S (H (Y' p)) - H (Y' p)‖ ≤ |k| := by
      have e : S (H (Y' p)) - H (Y' p) = (0, -(k * ν (H (Y' p)).1)) :=
        Prod.ext (sub_self _) (by simp [S])
      rw [e, Prod.norm_mk, norm_zero, norm_neg, norm_mul, max_eq_right (by positivity)]
      exact mul_le_of_le_one_right (abs_nonneg k) (by
        rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _)
    have h2 : ‖Y' p - p‖ ≤ 2 := by
      rcases le_total 1 ‖p.1‖ with hp | hp
      · simp [hY1 p hp]
      · refine max_le ((norm_sub_le _ _).trans ?_) ?_
        · linarith [hYn p]
        · simp [hY2]
    calc ‖S (H (Y' p)) - p‖ = ‖(S (H (Y' p)) - H (Y' p)) + (H (Y' p) - Y' p) + (Y' p - p)‖ := by
          congr 1; abel
      _ ≤ |k| + C + 2 := norm_add₃_le.trans (add_le_add (add_le_add h1 (hHC _)) h2)
  · show S (H (Y' (0, t))) = (0, t)
    rw [hY0, hH0]
    exact Prod.ext rfl (by simp [S, hν1])
  · filter_upwards [hHg, hgf.fst_nhds.eventually (closedBall_mem_nhds 0 one_half_pos)] with p hp hp'
    show S (H (Y' p)) = _
    rw [hp]
    exact Prod.ext rfl (by simp [S, hν1 _ (mem_closedBall_zero_iff.1 hp')])

end Manifold3.AxisGerm

end
