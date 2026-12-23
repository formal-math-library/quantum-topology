import Canon.Lemmas.TwoBridgeCover.CrossingSense
import Canon.Lemmas.TwoBridgeCover.SlopeArcs

/-!
# Links that run along both bridges alike

A link of the 3-sphere lies on two chords above the equator, the bridges, and on two arcs of some
slope beneath it.  If it runs along both bridges from the ends with positive first coordinate to the
others, then it passes the equator by the rule `CrossesLikePlat`, and every component meets the
equator.

## Main definitions and results

* `Knot.TwoBridgeCover.bridge`
* `Knot.TwoBridgeCover.crossesLikePlat_of_bridge`
-/

open Metric Set Filter
open scoped Topology Manifold

noncomputable section

namespace Knot.TwoBridgeCover

/-! ### The bridges -/

/-- The point of the bridge over the segment from `(0, ε)` to `(1, ε)` at the time `t`. -/
def bridge (ε t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  upper (innerPillow (Circle.exp (Real.pi * t), Circle.exp (Real.pi * ε)))

variable {ε t : ℝ}

/-- The first coordinate falls along a bridge. -/
theorem bridge_apply_zero : (bridge ε t).1 0 = (√2)⁻¹ * Real.cos (Real.pi * t) := by
  rw [bridge, coe_hemisphere_innerPillow]
  rfl

/-- The second coordinate tells the bridges apart. -/
theorem bridge_apply_one : (bridge ε t).1 1 = (√2)⁻¹ * Real.cos (Real.pi * ε) := by
  rw [bridge, coe_hemisphere_innerPillow]
  rfl

/-- The height of a bridge. -/
theorem bridge_apply_two (hε : ε ∈ ({0, 1} : Set ℝ)) (ht : t ∈ Icc (0 : ℝ) 1) :
    (bridge ε t).1 2 = (√2)⁻¹ * Real.sin (Real.pi * t) := by
  have h1 : Real.cos (Real.pi * ε) ^ 2 = 1 := by rcases hε with rfl | rfl <;> simp
  have h2 : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  rw [bridge, coe_hemisphere_innerPillow]
  change (√2)⁻¹ * (1 * √_) = _
  rw [one_mul, mul_pow, h1, mul_one, ← Real.sin_sq, Real.sqrt_sq h2]

/-- The chords of the upper half of the sphere are the bridges. -/
theorem exists_bridge_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ upper '' ballChords) :
    ∃ ε ∈ ({0, 1} : Set ℝ), ∃ t ∈ Icc (0 : ℝ) 1, bridge ε t = x := by
  rw [← slopeArcs_one_zero] at hx
  obtain ⟨_, ⟨t, ht, ε, hε, rfl⟩, rfl⟩ := hx
  exact ⟨ε, hε, t, ht, by simp [bridge]⟩

/-- The link on the bridges and on two arcs beneath the equator passes the equator at the ends of
the bridges. -/
theorem exists_bridge_end {a c : ℤ} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ upper '' ballChords ∪ lower '' slopeArcs a c) (h2 : x.1 2 = 0) :
    ∃ ε ∈ ({0, 1} : Set ℝ), ∃ e ∈ ({0, 1} : Set ℝ), bridge ε e = x := by
  rcases hx with hx | ⟨_, ⟨t, -, ε, -, rfl⟩, rfl⟩
  · obtain ⟨ε, hε, t, ht, rfl⟩ := exists_bridge_eq hx
    refine ⟨ε, hε, t, ?_, rfl⟩
    rw [bridge_apply_two hε ht, mul_eq_zero, or_iff_right (by positivity)] at h2
    by_contra h
    rw [mem_insert_iff, mem_singleton_iff, not_or] at h
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne ht.1 (Ne.symm h.1)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne ht.2 h.2))).ne' h2
  · set z := (Circle.exp (Real.pi * (a * t)), Circle.exp (Real.pi * (c * t + ε)))
    have hn : ‖(innerPillow z).1‖ = 1 := by
      have h1 := mem_closedBall_zero_iff.1 (innerPillow z).2
      rw [hemisphere_apply_two, mul_eq_zero, or_iff_right (by norm_num), Real.sqrt_eq_zero
        (by nlinarith [norm_nonneg (innerPillow z).1])] at h2
      nlinarith [norm_nonneg (innerPillow z).1]
    have hz : pillow z ∈ corners := by
      rw [← pillowDepth_eq_one_iff]
      rwa [coe_innerPillow, norm_smul, mem_sphere_zero_iff_norm.1 (pillow z).2, mul_one,
        Real.norm_of_nonneg (pillowDepth_pos _).le] at hn
    have hsq : ∀ w : Circle, w ^ 2 = 1 → ∃ e ∈ ({0, 1} : Set ℝ), Circle.exp (Real.pi * e) = w := by
      intro w hw
      have h : (w : ℂ) * w = 1 := by rw [← Circle.coe_mul, ← sq, hw, Circle.coe_one]
      rcases mul_self_eq_one_iff.1 h with h | h
      · exact ⟨0, by simp, Circle.ext (by simp [h])⟩
      · exact ⟨1, by simp, Circle.ext (by simp [h])⟩
    obtain ⟨h1, h2⟩ := (pillow_mem_corners_iff z).1 hz
    obtain ⟨e, he, h1⟩ := hsq _ h1
    obtain ⟨ε', hε', h2⟩ := hsq _ h2
    refine ⟨ε', hε', e, he, ?_⟩
    rw [bridge, h1, h2]
    exact (hemisphere_of_norm_eq_one (p := ⟨_, mem_sphere_zero_iff_norm.2 hn⟩) _ rfl).trans
      (hemisphere_of_norm_eq_one _ rfl).symm

/-! ### The direction at the equator -/

variable {k : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {a c : ℤ}

/-- A link on the bridges and on two arcs beneath the equator that runs along both bridges from the
ends with positive first coordinate to the others follows the rule of a plat, and every component
meets the equator. -/
theorem crossesLikePlat_of_bridge
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hK : g '' K.carrier = upper '' ballChords ∪ lower '' slopeArcs a c)
    (hb : ∀ ε ∈ ({0, 1} : Set ℝ), ∃ (i : Fin k) (θ : ℝ ≃o ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      g (K i (θ t)) = bridge ε t) :
    (CrossesLikePlat fun i t => g (K i t)) ∧ ∀ i, ∃ t, (g (K i t)).1 2 = 0 := by
  have hmem : ∀ i t, g (K i t) ∈ upper '' ballChords ∪ lower '' slopeArcs a c := fun i t =>
    hK ▸ mem_image_of_mem g (Link.apply_mem_carrier K i t)
  have h2π : 0 < 2 * Real.pi := by positivity
  have hr2 : 0 < (√2)⁻¹ := by positivity
  have h01 : ∀ e ∈ ({0, 1} : Set ℝ), e ∈ Icc (0 : ℝ) 1 := by
    rintro e (rfl | rfl) <;> simp
  -- the link leaves a bridge downwards
  have hbelow : ∀ (i : Fin k) (θ : ℝ ≃o ℝ), ∀ ε ∈ ({0, 1} : Set ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, g (K i (θ t)) = bridge ε t) → ∀ s,
      0 < Real.cos (Real.pi * ε) * (g (K i s)).1 1 →
      θ 1 - 2 * Real.pi < s ∧ s < θ 0 ∨ θ 1 < s ∧ s < θ 0 + 2 * Real.pi →
      (g (K i s)).1 2 < 0 := by
    intro i θ ε hε hθ s hs1 hs
    by_contra h
    obtain ⟨ε', hε', t, ht, hx⟩ : ∃ ε' ∈ ({0, 1} : Set ℝ), ∃ t ∈ Icc (0 : ℝ) 1,
        bridge ε' t = g (K i s) := by
      rcases hmem i s with hx | hx
      · exact exists_bridge_eq hx
      · obtain ⟨y, -, hy⟩ := id hx
        have h2 : (g (K i s)).1 2 = 0 := le_antisymm (by
          rw [← hy, hemisphere_apply_two]
          linarith [Real.sqrt_nonneg (1 - ‖y.1‖ ^ 2)]) (not_lt.1 h)
        obtain ⟨ε', hε', e, he, hx⟩ := exists_bridge_end (Or.inr hx) h2
        exact ⟨ε', hε', e, h01 e he, hx⟩
    obtain rfl : ε' = ε := by
      rw [← hx, bridge_apply_one] at hs1
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
      · rfl
      · simp at hs1
        linarith [Real.sqrt_nonneg 2]
      · simp at hs1
        linarith [Real.sqrt_nonneg 2]
      · rfl
    obtain ⟨-, m, hm⟩ := K.injective (g.injective (hx.symm.trans (hθ t ht).symm))
    have h0 : θ 0 ≤ θ t := θ.monotone ht.1
    have h1 : θ t ≤ θ 1 := θ.monotone ht.2
    have hlt : |s - θ t| < 2 * Real.pi := by
      rw [abs_lt]
      rcases hs with hs | hs <;> constructor <;> linarith
    have hm0 : m = 0 := by
      rw [hm, abs_mul, abs_of_pos h2π, mul_lt_iff_lt_one_left h2π] at hlt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hm0, Int.cast_zero, zero_mul] at hm
    rcases hs with hs | hs <;> linarith
  -- the link follows the rule at the ends of a bridge
  have hrule : ∀ (i : Fin k) (θ : ℝ ≃o ℝ), ∀ ε ∈ ({0, 1} : Set ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, g (K i (θ t)) = bridge ε t) → ∀ e ∈ ({0, 1} : Set ℝ),
      (∀ᶠ s in 𝓝[>] (θ e), 0 < (g (K i (θ e))).1 0 * (g (K i s)).1 2) ∧
        ∀ᶠ s in 𝓝[<] (θ e), (g (K i (θ e))).1 0 * (g (K i s)).1 2 < 0 := by
    intro i θ ε hε hθ e he
    have hspan : θ 1 < θ 0 + 2 * Real.pi := by
      by_contra h
      set r := θ.symm (θ 0 + 2 * Real.pi) with hr
      have hr0 : 0 < r := by
        rw [hr, θ.lt_symm_apply]
        linarith
      have hr1 : r ≤ 1 := by
        rw [hr, θ.symm_apply_le]
        exact not_lt.1 h
      have e1 := hθ r ⟨hr0.le, hr1⟩
      rw [hr, θ.apply_symm_apply, K.periodic i (θ 0), hθ 0 ⟨le_rfl, zero_le_one⟩, ← hr] at e1
      have e2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0) e1
      simp only [bridge_apply_zero] at e2
      have e3 := Real.injOn_cos ⟨by simp, by simp [Real.pi_pos.le]⟩
        ⟨mul_nonneg Real.pi_pos.le hr0.le, mul_le_of_le_one_right Real.pi_pos.le hr1⟩
        (mul_left_cancel₀ hr2.ne' e2)
      rw [mul_zero] at e3
      exact (mul_pos Real.pi_pos hr0).ne e3
    have hcont : Continuous fun s => Real.cos (Real.pi * ε) * (g (K i s)).1 1 :=
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).comp
        (continuous_subtype_val.comp (g.continuous.comp (K.contMDiff i).continuous)))
    have hsign : ∀ᶠ s in 𝓝 (θ e), 0 < Real.cos (Real.pi * ε) * (g (K i s)).1 1 := by
      refine hcont.tendsto (θ e) |>.eventually_const_lt ?_
      rw [hθ e (h01 e he), bridge_apply_one]
      rcases hε with rfl | rfl <;> simp
    have hup : ∀ s ∈ Ioo (θ 0) (θ 1), 0 < (g (K i s)).1 2 := fun s hs => by
      obtain ⟨r, rfl⟩ := θ.surjective s
      have h0 : 0 < r := θ.lt_iff_lt.1 hs.1
      have h1 : r < 1 := θ.lt_iff_lt.1 hs.2
      rw [hθ r ⟨h0.le, h1.le⟩, bridge_apply_two hε ⟨h0.le, h1.le⟩]
      exact mul_pos hr2 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
        (mul_lt_of_lt_one_right Real.pi_pos h1))
    have hlt : θ 0 < θ 1 := θ.strictMono one_pos
    rw [hθ e (h01 e he), bridge_apply_zero]
    rcases he with rfl | rfl
    · simp only [mul_zero, Real.cos_zero, mul_one]
      refine ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
        exact mul_pos hr2 (hup s hs)
      · filter_upwards [Ioo_mem_nhdsLT (show θ 1 - 2 * Real.pi < θ 0 by linarith),
          hsign.filter_mono nhdsWithin_le_nhds] with s hs hs'
        exact mul_neg_of_pos_of_neg hr2 (hbelow i θ ε hε hθ s hs' (Or.inl hs))
    · simp only [mul_one, Real.cos_pi, mul_neg, neg_mul]
      refine ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT hspan, hsign.filter_mono nhdsWithin_le_nhds] with s hs hs'
        exact neg_pos.2 (mul_neg_of_pos_of_neg hr2 (hbelow i θ ε hε hθ s hs' (Or.inr hs)))
      · filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        exact neg_neg_of_pos (mul_pos hr2 (hup s hs))
  refine ⟨fun i t ht => ?_, fun i => ?_⟩
  · obtain ⟨ε, hε, e, he, hx⟩ := exists_bridge_end (hmem i t) ht
    obtain ⟨j, θ, hθ⟩ := hb ε hε
    obtain ⟨rfl, m, hm⟩ := K.injective (g.injective ((hθ e (h01 e he)).trans hx))
    obtain ⟨hr, hl⟩ := hrule j θ ε hε hθ e he
    have hper : ∀ s, K j (OrderIso.addRight (m * (2 * Real.pi)) s) = K j s :=
      (K.periodic j).int_mul m
    have ht : θ e = OrderIso.addRight (m * (2 * Real.pi)) t := by
      rw [OrderIso.addRight_apply]
      linarith
    rw [ht, hper] at hr hl
    obtain ⟨hTr, hTl⟩ := tendsto_orderIso_nhdsWithin (OrderIso.addRight (m * (2 * Real.pi))) t
    exact ⟨(hTr.eventually hr).mono fun s hs => by rwa [hper] at hs,
      (hTl.eventually hl).mono fun s hs => by rwa [hper] at hs⟩
  · rcases hmem i 0 with hx | ⟨_, ⟨t, ht, ε, hε, rfl⟩, hx⟩
    · obtain ⟨ε, hε, r, hr, hx⟩ := exists_bridge_eq hx
      obtain ⟨j, θ, hθ⟩ := hb ε hε
      obtain ⟨rfl, -⟩ := K.injective (g.injective ((hθ r hr).trans hx))
      refine ⟨θ 0, ?_⟩
      rw [hθ 0 (h01 0 (by simp)), bridge_apply_two hε (h01 0 (by simp)), mul_zero, Real.sin_zero,
        mul_zero]
    · set l : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun r =>
        lower (innerPillow (Circle.exp (Real.pi * (a * r)), Circle.exp (Real.pi * (c * r + ε))))
      have hl : Continuous l :=
        (continuous_hemisphere neg_one_sq).comp (continuous_innerPillow.comp (by fun_prop))
      obtain ⟨j, hj⟩ := K.exists_subset_range_of_subset_carrier
        (S := (fun r => g.symm (l r)) '' Icc 0 1)
        (isPreconnected_Icc.image _ (g.symm.continuous.comp hl).continuousOn)
        ((nonempty_Icc.2 zero_le_one).image _) (by
          rintro _ ⟨r, hr, rfl⟩
          obtain ⟨y, hy, e⟩ : l r ∈ g '' K.carrier :=
            hK ▸ Or.inr ⟨_, ⟨r, hr, ε, hε, rfl⟩, rfl⟩
          show g.symm (l r) ∈ _
          rwa [← e, g.symm_apply_apply])
      obtain ⟨u, hu⟩ := hj ⟨t, ht, rfl⟩
      obtain ⟨rfl, -⟩ := K.injective (i := j) (j := i) (s := u) (t := 0) (by
        rw [hu]
        exact g.symm_apply_eq.2 hx)
      obtain ⟨v, hv⟩ := hj ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      refine ⟨v, ?_⟩
      rw [hv]
      show (g (g.symm (l 0))).1 2 = 0
      rw [g.apply_symm_apply, coe_hemisphere_innerPillow]
      show (√2)⁻¹ * (-1 * √(1 - (Real.cos _ * Real.cos _) ^ 2)) = 0
      rcases hε with rfl | rfl <;> simp

end Knot.TwoBridgeCover
