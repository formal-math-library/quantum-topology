import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftAcross
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Angles along closed curves

Along a closed curve a map to the circle has an angle, and it has a lift on the curve exactly when
the angle is periodic. Between two consecutive points at which the map is one the angle changes by
half a turn times the sum of the directions of crossing there.

## Main results

* `Canon.Sutured.angle_sub_eq_of_crossings`
* `Canon.Sutured.hasLiftOn_iff_periodic`
-/

noncomputable section

open Set Filter Topology Function
open scoped Real

namespace Canon.Sutured

/-- Between consecutive full turns of an angle it changes by `(a + b) * π`, where `a` and `b` are
the directions in which it passes them. -/
theorem angle_sub_eq_of_crossings {θ : ℝ → ℝ} (hθ : Continuous θ) {u w : ℝ} (huw : u < w)
    {k : ℤ} (hu : θ u = k * (2 * π)) {l : ℤ} (hw : θ w = l * (2 * π))
    (hnone : ∀ s ∈ Ioo u w, ∀ m : ℤ, θ s ≠ m * (2 * π)) {a b : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hua : ∀ᶠ v in 𝓝[≠] u, 0 < a * ((θ v - θ u) * (v - u)))
    (hwb : ∀ᶠ v in 𝓝[≠] w, 0 < b * ((θ v - θ w) * (v - w))) :
    θ w - θ u = (a + b) * π := by
  have hπ := Real.two_pi_pos
  have hau : ∀ᶠ v in 𝓝[>] u, 0 < a * (θ v - θ u) := by
    filter_upwards [hua.filter_mono (nhdsWithin_mono u fun v (hv : u < v) => hv.ne'),
      self_mem_nhdsWithin] with v hv (hvu : u < v)
    rw [← mul_assoc] at hv
    exact (pos_iff_pos_of_mul_pos hv).2 (sub_pos.2 hvu)
  have hbw : ∀ᶠ v in 𝓝[<] w, 0 < b * (θ w - θ v) := by
    filter_upwards [hwb.filter_mono (nhdsWithin_mono w fun v (hv : v < w) => hv.ne),
      self_mem_nhdsWithin] with v hv (hvw : v < w)
    nlinarith
  -- just after the first the angle is in the next turn on its side
  obtain ⟨s₀, hs₀, hs₀a, hs₀π⟩ : ∃ s ∈ Ioo u w, 0 < a * (θ s - θ u) ∧ |θ s - θ u| < 2 * π := by
    have h1 : ∀ᶠ v in 𝓝 u, |θ v - θ u| < 2 * π :=
      (isOpen_lt (continuous_abs.comp (hθ.sub continuous_const)) continuous_const).mem_nhds
        (show |θ u - θ u| < 2 * π by rwa [sub_self, abs_zero])
    obtain ⟨s, hs, h2, h3⟩ :=
      ((eventually_mem_set.2 (Ioo_mem_nhdsGT huw)).and
        (hau.and (mem_nhdsWithin_of_mem_nhds h1))).exists
    exact ⟨s, hs, h2, h3⟩
  have hside : ∀ s ∈ Ioo u w, 0 < a * (θ s - θ u) ∧ |θ s - θ u| < 2 * π := by
    intro s hs
    have hi : (θ '' Ioo u w).OrdConnected :=
      (isPreconnected_Ioo.image θ hθ.continuousOn).ordConnected
    have hnot : ∀ m : ℤ, (m : ℝ) * (2 * π) ∉ θ '' Ioo u w := fun m ⟨z, hz, hzm⟩ =>
      hnone z hz m hzm
    have hms := mem_image_of_mem θ hs
    have hm₀ := mem_image_of_mem θ hs₀
    rw [abs_lt] at hs₀π ⊢
    rcases ha with rfl | rfl
    · refine ⟨?_, ⟨?_, ?_⟩⟩
      · by_contra h
        exact hnot k (hi.out hms hm₀ ⟨by linarith, by linarith⟩)
      · by_contra h
        exact hnot k (hi.out hms hm₀ ⟨by linarith, by linarith⟩)
      · by_contra h
        exact hnot (k + 1) (hi.out hm₀ hms ⟨by push_cast; linarith, by push_cast; linarith⟩)
    · refine ⟨?_, ⟨?_, ?_⟩⟩
      · by_contra h
        exact hnot k (hi.out hm₀ hms ⟨by linarith, by linarith⟩)
      · by_contra h
        exact hnot (k - 1) (hi.out hms hm₀ ⟨by push_cast; linarith, by push_cast; linarith⟩)
      · by_contra h
        exact hnot k (hi.out hm₀ hms ⟨by linarith, by linarith⟩)
  have hcl : w ∈ closure (Ioo u w) := by
    rw [closure_Ioo huw.ne]
    exact right_mem_Icc.2 huw.le
  have hle : 0 ≤ a * (θ w - θ u) ∧ |θ w - θ u| ≤ 2 * π :=
    closure_minimal (t := {s | 0 ≤ a * (θ s - θ u) ∧ |θ s - θ u| ≤ 2 * π})
      (fun s hs => ⟨(hside s hs).1.le, (hside s hs).2.le⟩)
      ((isClosed_le continuous_const (continuous_const.mul (hθ.sub continuous_const))).inter
        (isClosed_le (continuous_abs.comp (hθ.sub continuous_const)) continuous_const)) hcl
  obtain ⟨s, hs, hsb⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT huw)).and hbw).exists
  obtain ⟨h1, h2⟩ := hside s hs
  rw [abs_lt] at h2
  rw [abs_le] at hle
  have hd : θ w - θ u = ((l - k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have hlk : (-1 : ℝ) ≤ (l - k : ℤ) ∧ ((l - k : ℤ) : ℝ) ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have hlk' : -1 ≤ l - k ∧ l - k ≤ 1 := ⟨by exact_mod_cast hlk.1, by exact_mod_cast hlk.2⟩
  obtain h | h | h : l - k = -1 ∨ l - k = 0 ∨ l - k = 1 := by omega
  all_goals rw [h] at hd; push_cast at hd
  all_goals rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith

variable {N : Type*} [TopologicalSpace N] {g : N → Circle} {C : Set N}

/-- On a closed curve a map to the circle has a lift exactly when its angle along a parameter is
periodic. -/
theorem hasLiftOn_iff_periodic (c : C ≃ₜ Circle) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθg : ∀ u, Circle.exp (θ u) = g (c.symm (Circle.exp u))) :
    HasLiftOn g C ↔ Periodic θ (2 * π) := by
  have hper : ∀ u, Circle.exp (u + 2 * π) = Circle.exp u := fun u =>
    Circle.exp_eq_exp.2 ⟨1, by simp⟩
  refine ⟨fun ⟨L, hL, hLg⟩ u => ?_, fun h => ?_⟩
  · have hcont : Continuous fun u : ℝ => L (c.symm (Circle.exp u)) :=
      hL.comp_continuous
        (continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous))
        fun u => (c.symm (Circle.exp u)).2
    obtain ⟨a, ha⟩ :=
      exists_sub_eq_const_of_circleLift (g := fun u : ℝ => g (c.symm (Circle.exp u)))
      isPreconnected_univ hθ.continuousOn hcont.continuousOn (fun u _ => hθg u)
      fun u _ => hLg _ (c.symm (Circle.exp u)).2
    have h1 := ha (u + 2 * π) (mem_univ _)
    have h2 := ha u (mem_univ _)
    simp only [hper] at h1
    linarith
  · have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
      isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective
    set Λ : Circle → ℝ := fun z => θ (Complex.arg z)
    have hΛ : ∀ u, Λ (Circle.exp u) = θ u := fun u => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
      show θ (Complex.arg (Circle.exp u : ℂ)) = θ u
      rw [hm]
      exact h.int_mul m u
    have hΛc : Continuous Λ := hq.continuous_iff.2 (by simpa [comp_def, hΛ] using hθ)
    classical
    refine ⟨fun x => if hx : x ∈ C then Λ (c ⟨x, hx⟩) else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hΛc.comp c.continuous).congr fun x => by simp
    · obtain ⟨u, hu⟩ := Circle.exp_surjective (c ⟨x, hx⟩)
      simp only [dif_pos hx]
      rw [← hu, hΛ, hθg, hu, c.symm_apply_apply]

end Canon.Sutured

end
