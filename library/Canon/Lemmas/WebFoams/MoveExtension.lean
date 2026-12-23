/-
Moves of foams with dots on the line times the 3-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.WebFoams.Extend
import Canon.Lemmas.WebFoams.Move
import Canon.FurtherTheorems.DottedFoams.DottedCobordism

/-!
# Moves on the line times the 3-sphere

A path of balls at infinity for a foam may be taken as small as one likes away from the ends.  So a
move of foams extends to the line times the 3-sphere and keeps the balls of such a path.

## Main results

* `WebFoams.exists_small_isBallPath`: small paths of balls.
* `WebFoams.IsMove.exists_diffeomorph`: the extension of a move.
-/

open scoped Manifold ContDiff
open Set Metric InstantonWeb FurtherTheorems.DottedFoams SphereModel

noncomputable section

namespace WebFoams

variable {K₀ K₁ : Web} {r₀ r₁ : ℝ}

/-- **Paths of small balls.**  The balls may be taken as small as one likes away from the ends. -/
theorem exists_small_isBallPath {F : Foam K₀ K₁} {ρ : ℝ → ℝ} (h : IsBallPath F r₀ r₁ ρ) {ε m : ℝ}
    (hε : 0 < ε) (hm : 0 < m) : ∃ σ, IsBallPath F r₀ r₁ σ ∧ ∀ t ∈ Icc ε (1 - ε), σ t ≤ m := by
  obtain ⟨hs, hp, h0, h1, hF⟩ := h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hs.continuous.continuousOn
    (s := Icc (0 : ℝ) 1))
  have hC0 : 0 < C := (norm_pos_iff.2 (hp 0).ne').trans_le (hC 0 ⟨le_rfl, zero_le_one⟩)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (t / ε) * Real.smoothTransition ((1 - t) / ε)
  have hb : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hb0 : ∀ t, 0 ≤ b t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hb1 : ∀ t, b t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  let η : ℝ := min 1 (m / C)
  have hη : 0 < η := lt_min one_pos (div_pos hm hC0)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hc : ∀ t, 0 < 1 - (1 - η) * b t ∧ 1 - (1 - η) * b t ≤ 1 := fun t =>
    ⟨by nlinarith [hb0 t, hb1 t], by nlinarith [hb0 t, hb1 t]⟩
  refine ⟨fun t => ρ t * (1 - (1 - η) * b t), ⟨hs.mul (contDiff_const.sub (contDiff_const.mul hb)),
    fun t => mul_pos (hp t) (hc t).1, fun t ht => ?_, fun t ht => ?_, fun t x hx => ?_⟩,
    fun t ht => ?_⟩
  · have : b t = 0 := by
      simp [b, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le)]
    simp [this, h0 t ht]
  · have : b t = 0 := by
      simp [b, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hε.le)]
    simp [this, h1 t ht]
  · exact fun h' => hF t x hx (image_mono (closedBall_subset_closedBall
      (mul_le_of_le_one_right (hp t).le (hc t).2)) h')
  · have hbt : b t = 1 := by
      simp only [b]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).2 ht.1),
        Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [ht.2])), mul_one]
    have hρ : ρ t ≤ C := (le_abs_self _).trans (hC t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    calc ρ t * (1 - (1 - η) * b t) = ρ t * η := by rw [hbt]; ring
      _ ≤ C * (m / C) := mul_le_mul hρ (min_le_right _ _) hη.le hC0.le
      _ = m := mul_div_cancel₀ m hC0.ne'

/-- A bijection that fixes the points of a set keeps the set. -/
theorem mem_iff_of_fixed {α : Type*} {f : α → α} (hf : Function.Injective f) {s : Set α}
    (hs : ∀ p ∈ s, f p = p) (p : α) : f p ∈ s ↔ p ∈ s :=
  ⟨fun h => hf (hs _ h) ▸ h, fun h => by rwa [hs p h]⟩

private theorem toSphere_injective : Function.Injective toSphere :=
  GaugeAnalysis.WebAtlas.signedPoint_true ▸ GaugeAnalysis.WebAtlas.signedPoint_injective _

private theorem mem_range_point {F : DottedFoam K₀ K₁} {q : SpaceTime} :
    (q.1, toSphere q.2) ∈ range F.point ↔ q ∈ F.dots := by
  refine ⟨?_, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  rintro ⟨⟨r, hr⟩, e⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rwa [← show r = q from Prod.ext e1 (toSphere_injective e2)]

/-- The arc lies in the ball. -/
theorem norm_le_of_mem_hopfSegment {r : ℝ} (hr : 0 < r) {y : Space}
    (hy : y ∈ hopfSegment r) : ‖y‖ ≤ r := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  rw [← sq_le_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **Moves extend to the line times the 3-sphere:** there they keep a path of small balls with the
links and arcs in them. -/
theorem IsMove.exists_diffeomorph {F F' : DottedFoam K₀ K₁} {h k : SpaceTime → SpaceTime}
    (H : IsMove F F' h k) {ρ : ℝ → ℝ} (hρ : IsBallPath F.foam r₀ r₁ ρ) :
    ∃ (σ : ℝ → ℝ)
      (φ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace),
      IsBallPath F.foam r₀ r₁ σ ∧ IsBallPath F'.foam r₀ r₁ σ ∧ (∀ p, p.1 ∉ Ioo 0 1 → φ p = p) ∧
        (∀ p, φ p ∈ range F'.point ↔ p ∈ range F.point) ∧
        (∀ p, φ p ∈ foamSharpSet F'.foam σ ↔ p ∈ foamSharpSet F.foam σ) ∧
        (∀ p, φ p ∈ markedTube σ ↔ p ∈ markedTube σ) ∧
        ∀ p, φ p ∈ hopfBand σ ↔ p ∈ hopfBand σ := by
  obtain ⟨h, k, H, ε, hε, hfix⟩ := H.exists_fixed_near_ends
  obtain ⟨R, hR⟩ := H.exists_radius
  have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨σ, hσ, hσε⟩ := exists_small_isBallPath hρ hε (inv_pos.2 hR0)
  obtain ⟨φ, hφ, hφ'⟩ := exists_extension (standardSigns true) H.contDiff H.contDiff_inv H.left_inv
    H.right_inv hR
  rw [GaugeAnalysis.WebAtlas.signedPoint_true] at hφ hφ'
  -- the balls lie where the move is the identity
  have hball : ∀ (t : ℝ) (x y : Space), ‖y‖ ≤ σ t → toSphere x = fromInfinity y →
      h (t, x) = (t, x) := by
    intro t x y hy hxy
    by_cases ht : t ∈ Ioo ε (1 - ε)
    · refine hR _ ((le_max_left R 1).trans ?_)
      have e := GaugeAnalysis.WebAtlas.norm_mul_norm_eq_one hxy
      have hy' := hy.trans (hσε t (Ioo_subset_Icc_self ht))
      have hx : ‖y‖ = ‖x‖⁻¹ := eq_inv_of_mul_eq_one_right e
      have hx0 : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne fun h0 => by simp [← h0] at e
      rw [hx] at hy'
      exact (inv_le_inv₀ hx0 hR0).1 hy'
    · exact hfix _ ht
  have hfixed : ∀ (t : ℝ) (y : Space), ‖y‖ ≤ σ t →
      φ (t, fromInfinity y) = (t, fromInfinity y) := by
    intro t y hy
    by_cases hx : fromInfinity y ∈ range toSphere
    · obtain ⟨x, hx⟩ := hx
      have := hφ (t, x)
      rwa [hball t x y hy hx, hx] at this
    · exact hφ' _ hx
  have hpoint : ∀ p : CylinderSpace,
      φ p = p ∧ p.2 ∉ range toSphere ∨ ∃ q : SpaceTime, p = (q.1, toSphere q.2) := by
    rintro ⟨t, y⟩
    by_cases hy : y ∈ range toSphere
    · obtain ⟨x, rfl⟩ := hy
      exact Or.inr ⟨(t, x), rfl⟩
    · exact Or.inl ⟨hφ' _ hy, hy⟩
  refine ⟨σ, φ, hσ, ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, ?_⟩, fun p hp => ?_, fun p => ?_,
    fun p => ?_, mem_iff_of_fixed φ.injective ?_, mem_iff_of_fixed φ.injective ?_⟩
  · rintro t x hx ⟨y, hy, e⟩
    have := hball t x y (mem_closedBall_zero_iff.1 hy) e.symm
    exact hσ.2.2.2.2 t x ((H.carrier_iff _).1 (by rwa [this])) ⟨y, hy, e⟩
  · obtain ⟨e, -⟩ | ⟨q, rfl⟩ := hpoint p
    · exact e
    · rw [hφ, H.fixed_of_time q hp]
  · obtain ⟨e, hp⟩ | ⟨q, rfl⟩ := hpoint p
    · rw [e]
      exact iff_of_false (fun ⟨r, hr⟩ => hp ⟨_, congrArg Prod.snd hr⟩)
        fun ⟨r, hr⟩ => hp ⟨_, congrArg Prod.snd hr⟩
    · rw [hφ, mem_range_point, mem_range_point, H.dots_iff]
  · refine or_congr ?_ (mem_iff_of_fixed φ.injective
      (s := {p | p.2 ∈ fromInfinity '' hopfLink (σ p.1)}) ?_ p)
    · obtain ⟨e, hp⟩ | ⟨q, rfl⟩ := hpoint p
      · rw [e]
        exact iff_of_false (fun h => hp (image_subset_range _ _ h))
          fun h => hp (image_subset_range _ _ h)
      · rw [hφ, toSphere_injective.mem_set_image, toSphere_injective.mem_set_image]
        refine or_congr (H.carrier_iff q) ?_
        by_cases hq : q.1 ∈ Ioo 0 1
        · have := H.time_mem hq
          exact iff_of_false (by rintro (h | h) <;> linarith [h.1, this.1, this.2])
            (by rintro (h | h) <;> linarith [h.1, hq.1, hq.2])
        · rw [H.fixed_of_time q hq]
    · rintro ⟨t, _⟩ ⟨y, hy, rfl⟩
      have := GaugeAnalysis.WebAtlas.norm_le_of_mem_hopfWeb (hσ.2.1 t) hy
      exact hfixed t y (by linarith [hσ.2.1 t])
  · rintro ⟨t, _⟩ ⟨y, hy, rfl⟩
    exact hfixed t y (mem_ball_zero_iff.1 hy).le
  · rintro ⟨t, _⟩ ⟨y, hy, rfl⟩
    exact hfixed t y (norm_le_of_mem_hopfSegment (hσ.2.1 t) hy)

end WebFoams
