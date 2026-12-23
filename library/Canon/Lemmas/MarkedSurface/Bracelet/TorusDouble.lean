/-
The loop that runs twice around the first factor of the torus is a second bracelet of the loop
`Circle × {1}`.
-/
import Canon.Lemmas.MarkedSurface.Band.TorusTwo
import Canon.Lemmas.MarkedSurface.Bracelet.FibreMap
import Canon.Lemmas.MarkedSurface.Bracelet.Isotopy

/-!
# The double loop of the torus is a second bracelet

On the torus without marked points the set `torusDouble`, in the angles `x`, `y` of the two
factors the set `|y| = min |x| 2`, is a second bracelet of the loop `Circle × {1}` in the sense
of `MarkedSurface.IsBracelet`: the image of the curve with the standard profile of period `2`
in an annulus around the loop, for an identification of the annulus `|y| ≤ 3` with
`Circle × [-1, 1]` that is adapted to the curve.  Over the point `ζ` of the circle the curve
with the standard profile has two heights, of opposite signs; the identification turns the
circle by a quarter and stretches each fibre `{ζ} × [-1, 1]` piecewise linearly, so that these
two heights go to `± min |x| 2 / 3`, where `x` is the angle of `i ζ`.

* `MarkedSurface.IsAnnularNeighbourhood.comp_fibre`: an annular neighbourhood reparametrised
  along the fibres is an annular neighbourhood.
* `MarkedSurface.braceletProfile_two_branches`: the two heights of the standard profile.
* `MarkedSurface.isBracelet_torusDouble`: the double loop is a second bracelet.
-/

open Set Topology
open scoped Real

namespace MarkedSurface

section Fibre

variable {S : Type*} [TopologicalSpace S]

/-- An annular neighbourhood stays one when its annulus is reparametrised along the fibres: by a
continuous bijection `ρ` of the circle and, over each point `ζ` of the circle, by a strictly
increasing map `r ↦ ψ (ζ, r)` of `[-1, 1]` that fixes `-1`, `0` and `1`, continuous in
`(ζ, r)`. -/
theorem IsAnnularNeighbourhood.comp_fibre {M L : Set S} {c : Circle × ℝ → S}
    (hc : IsAnnularNeighbourhood M L c) {ρ : Circle → Circle} (hρ : Continuous ρ)
    (hρb : Function.Bijective ρ) {ψ : Circle × ℝ → ℝ} (hψ : Continuous ψ)
    (hmono : ∀ ζ, StrictMonoOn (fun r => ψ (ζ, r)) (Icc (-1 : ℝ) 1))
    (hm1 : ∀ ζ, ψ (ζ, -1) = -1) (h1 : ∀ ζ, ψ (ζ, 1) = 1) (h0 : ∀ ζ, ψ (ζ, 0) = 0) :
    IsAnnularNeighbourhood M L fun x => c (ρ x.1, ψ x) := by
  obtain ⟨hemb, hopen, hM, hcore⟩ := hc
  have hm1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the reparametrisation maps the closed annulus into itself
  have hmem : ∀ x ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1,
      (ρ x.1, ψ x) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨ζ, r⟩ ⟨-, hr⟩
    refine ⟨mem_univ _, ?_, ?_⟩
    · have := (hmono ζ).monotoneOn hm1I hr hr.1
      simpa [hm1] using this
    · have := (hmono ζ).monotoneOn hr h1I hr.2
      simpa [h1] using this
  -- and the open annulus onto itself
  have himg : (fun x : Circle × ℝ => (ρ x.1, ψ x)) '' (univ ×ˢ Ioo (-1 : ℝ) 1) =
      univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨ζ', y⟩
    constructor
    · rintro ⟨⟨ζ, r⟩, ⟨-, hr⟩, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      refine ⟨mem_univ _, ?_, ?_⟩
      · have := hmono ζ hm1I (Ioo_subset_Icc_self hr) hr.1
        simpa [hm1] using this
      · have := hmono ζ (Ioo_subset_Icc_self hr) h1I hr.2
        simpa [h1] using this
    · rintro ⟨-, hy⟩
      obtain ⟨ζ, rfl⟩ := hρb.2 ζ'
      have hcont : ContinuousOn (fun r => ψ (ζ, r)) (Icc (-1 : ℝ) 1) :=
        (hψ.comp (by fun_prop : Continuous fun r : ℝ => (ζ, r))).continuousOn
      obtain ⟨r, hr, hry⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
        (show y ∈ Icc (ψ (ζ, -1)) (ψ (ζ, 1)) by rw [hm1, h1]; exact Ioo_subset_Icc_self hy)
      have hry : ψ (ζ, r) = y := hry
      have hr1 : r ≠ -1 := fun h => by
        rw [h, hm1] at hry
        exact hy.1.ne hry
      have hr2 : r ≠ 1 := fun h => by
        rw [h, h1] at hry
        exact hy.2.ne hry.symm
      exact ⟨(ζ, r), ⟨mem_univ _, lt_of_le_of_ne hr.1 (Ne.symm hr1), lt_of_le_of_ne hr.2 hr2⟩,
        Prod.ext rfl hry⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the embedding
    let σ : ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) → ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
      fun x => ⟨(ρ x.1.1, ψ x.1), hmem x.1 x.2⟩
    have hσc : Continuous σ := by
      refine Continuous.subtype_mk ?_ _
      exact ((hρ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hψ.comp continuous_subtype_val))
    have hσi : Function.Injective σ := by
      rintro ⟨⟨ζ, r⟩, hx⟩ ⟨⟨ζ', r'⟩, hx'⟩ h
      have h2 : (ρ ζ, ψ (ζ, r)) = (ρ ζ', ψ (ζ', r')) := congrArg Subtype.val h
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      have h5 : ζ = ζ' := hρb.1 h3
      subst h5
      have h6 : r = r' := (hmono ζ).injOn hx.2 hx'.2 h4
      subst h6
      rfl
    have : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
    exact hemb.comp (hσc.isClosedEmbedding hσi).isEmbedding
  · have h2 : (fun x : Circle × ℝ => c (ρ x.1, ψ x)) '' (univ ×ˢ Ioo (-1 : ℝ) 1) =
        c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
      rw [← image_image c fun x : Circle × ℝ => (ρ x.1, ψ x), himg]
    rw [h2]
    exact hopen
  · refine hM.mono_left ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hmem x hx, rfl⟩
  · rw [← hcore]
    ext s
    constructor
    · rintro ⟨⟨ζ, r⟩, ⟨-, hr⟩, rfl⟩
      rw [mem_singleton_iff] at hr
      subst hr
      exact ⟨(ρ ζ, 0), ⟨mem_univ _, rfl⟩, by simp [h0]⟩
    · rintro ⟨⟨ζ', r⟩, ⟨-, hr⟩, rfl⟩
      rw [mem_singleton_iff] at hr
      subst hr
      obtain ⟨ζ, rfl⟩ := hρb.2 ζ'
      exact ⟨(ζ, 0), ⟨mem_univ _, rfl⟩, by simp [h0]⟩

end Fibre

/-- The standard profile of period `2` has the sign of `-(sin (π t) + cos (π t))`: it is that
number divided by four times the positive denominator of the profile. -/
theorem braceletProfile_two_mul (t : ℝ) :
    braceletProfile 2 t * (4 * (Real.sin (π * t / (2 : ℕ)) ^ 2 +
      Real.sin (π * (t + 1 / 2) / (2 : ℕ)) ^ 2)) = -(Real.sin (π * t) + Real.cos (π * t)) := by
  have hD := braceletProfile_denom_pos two_pos t
  have h1 : π * (t + 1 / 2) / (2 : ℕ) = π * t / (2 : ℕ) + π / 4 := by push_cast; ring
  have h2 : π * t = 2 * (π * t / (2 : ℕ)) := by push_cast; ring
  have hs : Real.sin (π * t) = 2 * Real.sin (π * t / (2 : ℕ)) * Real.cos (π * t / (2 : ℕ)) := by
    rw [← Real.sin_two_mul, ← h2]
  have hc : Real.cos (π * t) = 2 * Real.cos (π * t / (2 : ℕ)) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, ← h2]
  have h3 : Real.sin (π * t / (2 : ℕ) + π / 4) ^ 2 =
      (Real.sin (π * t / (2 : ℕ)) + Real.cos (π * t / (2 : ℕ))) ^ 2 / 2 := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h4 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h4]
    ring
  have h5 := Real.sin_sq_add_cos_sq (π * t / (2 : ℕ))
  unfold braceletProfile
  rw [h1] at hD ⊢
  rw [hs, hc, h3]
  rw [h3] at hD
  generalize Real.sin (π * t / (2 : ℕ)) = u at *
  generalize Real.cos (π * t / (2 : ℕ)) = v at *
  have key : ∀ D B : ℝ, D ≠ 0 → (1 / 2 - B / D) * (4 * D) = 2 * D - 4 * B := by
    intro D B hD
    field_simp
    ring
  rw [key _ _ hD.ne']
  linear_combination h5

/-- The two values of the standard profile of period `2` over a point of the circle, at `t` and
at `t + 1`, have opposite signs: the larger one is not negative, the smaller one is not
positive, and each of them vanishes exactly when `t + 1/4` is an integer. -/
theorem braceletProfile_two_branches (t : ℝ) :
    0 ≤ max (braceletProfile 2 t) (braceletProfile 2 (t + 1)) ∧
      min (braceletProfile 2 t) (braceletProfile 2 (t + 1)) ≤ 0 ∧
      (max (braceletProfile 2 t) (braceletProfile 2 (t + 1)) = 0 ↔ ∃ n : ℤ, t + 1 / 4 = n) ∧
      (min (braceletProfile 2 t) (braceletProfile 2 (t + 1)) = 0 ↔ ∃ n : ℤ, t + 1 / 4 = n) := by
  have hD : ∀ t : ℝ, 0 < 4 * (Real.sin (π * t / (2 : ℕ)) ^ 2 +
      Real.sin (π * (t + 1 / 2) / (2 : ℕ)) ^ 2) := fun t =>
    mul_pos (by norm_num) (braceletProfile_denom_pos two_pos t)
  have hsign : ∀ t : ℝ, (0 ≤ braceletProfile 2 t ↔
      Real.sin (π * t) + Real.cos (π * t) ≤ 0) ∧
      (braceletProfile 2 t ≤ 0 ↔ 0 ≤ Real.sin (π * t) + Real.cos (π * t)) := by
    intro t
    have h := braceletProfile_two_mul t
    have hc := hD t
    refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have := mul_nonneg h' hc.le
      linarith
    · by_contra hcon
      have := mul_neg_of_neg_of_pos (not_le.1 hcon) hc
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg h' hc.le
      linarith
    · by_contra hcon
      have := mul_pos (not_le.1 hcon) hc
      linarith
  have hshift : Real.sin (π * (t + 1)) + Real.cos (π * (t + 1)) =
      -(Real.sin (π * t) + Real.cos (π * t)) := by
    rw [mul_add, mul_one, Real.sin_add_pi, Real.cos_add_pi]
    ring
  obtain ⟨h1, h2⟩ := hsign t
  obtain ⟨h3, h4⟩ := hsign (t + 1)
  rw [hshift] at h3 h4
  set s := Real.sin (π * t) + Real.cos (π * t) with hs
  have hzero : s = 0 ↔ ∃ n : ℤ, t + 1 / 4 = n := by
    have h5 : Real.sin (π * t + π / 4) = √2 / 2 * s := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, hs]
      ring
    have h6 : (0 : ℝ) < √2 / 2 := by positivity
    have h7 : s = 0 ↔ Real.sin (π * t + π / 4) = 0 := by
      rw [h5]
      constructor
      · intro h
        rw [h, mul_zero]
      · intro h
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h h6.ne'
        · exact h
    rw [h7, Real.sin_eq_zero_iff]
    refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
    · have h8 : π * (t + 1 / 4) = π * n := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero h8
    · rw [← h]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total s 0 with h | h
    · exact le_max_of_le_left (h1.2 h)
    · exact le_max_of_le_right (h3.2 (by linarith))
  · rcases le_total s 0 with h | h
    · exact min_le_of_right_le (h4.2 (by linarith))
    · exact min_le_of_left_le (h2.2 h)
  · rw [← hzero]
    constructor
    · intro h
      have h5 := h2.1 (h ▸ le_max_left _ _)
      have h6 := h4.1 (h ▸ le_max_right _ _)
      linarith
    · intro h
      have h5 : braceletProfile 2 t = 0 :=
        le_antisymm (h2.2 h.ge) (h1.2 h.le)
      have h6 : braceletProfile 2 (t + 1) = 0 :=
        le_antisymm (h4.2 (by linarith)) (h3.2 (by linarith))
      rw [h5, h6, max_self]
  · rw [← hzero]
    constructor
    · intro h
      have h5 := h1.1 (h ▸ min_le_left _ _)
      have h6 := h3.1 (h ▸ min_le_right _ _)
      linarith
    · intro h
      have h5 : braceletProfile 2 t = 0 :=
        le_antisymm (h2.2 h.ge) (h1.2 h.le)
      have h6 : braceletProfile 2 (t + 1) = 0 :=
        le_antisymm (h4.2 (by linarith)) (h3.2 (by linarith))
      rw [h5, h6, min_self]

/-- **The double loop is a second bracelet.**  On the torus without marked points the loop
`|y| = min |x| 2` that runs twice around the first factor is a second bracelet of the loop
`Circle × {1}`: it is the image of the curve with the standard profile of period `2` under an
identification of the annulus `|y| ≤ 3` with `Circle × [-1, 1]`. -/
theorem isBracelet_torusDouble :
    IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2 torusDouble := by
  have hprof : IsBraceletProfile 2 (braceletProfile 2) :=
    ⟨contDiff_braceletProfile two_pos, periodic_braceletProfile two_pos,
      braceletProfile_mem_Ioo two_pos, fun _ ht => deriv_braceletProfile_pos two_pos ht,
      fun _ ht => deriv_braceletProfile_neg two_pos ht⟩
  have hcont : Continuous (braceletProfile 2) := hprof.1.continuous
  have hper2 : ∀ t, braceletProfile 2 (t + 1 + 1) = braceletProfile 2 t := fun t => by
    have h := hprof.2.1 t
    rw [Nat.cast_ofNat] at h
    rw [add_assoc, one_add_one_eq_two, h]
  -- the two heights over the points of the circle
  obtain ⟨p, hp, hpt⟩ := exists_circle_lift
    (h := fun t => max (braceletProfile 2 t) (braceletProfile 2 (t + 1))) (by fun_prop)
    (fun t => by
      change max (braceletProfile 2 (t + 1)) (braceletProfile 2 (t + 1 + 1)) = _
      rw [hper2, max_comm])
  obtain ⟨q, hq, hqt⟩ := exists_circle_lift
    (h := fun t => -min (braceletProfile 2 t) (braceletProfile 2 (t + 1))) (by fun_prop)
    (fun t => by
      change -min (braceletProfile 2 (t + 1)) (braceletProfile 2 (t + 1 + 1)) = _
      rw [hper2, min_comm])
  have hsurj : ∀ ζ : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = ζ := fun ζ => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    exact ⟨θ / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  -- the target heights
  have hd : Continuous fun ζ : Circle => cutAngle (Circle.exp (π / 2) * ζ) / 3 :=
    (continuous_cutAngle.comp (continuous_const.mul continuous_id)).div_const 3
  have hd0 : ∀ ζ : Circle, 0 ≤ cutAngle (Circle.exp (π / 2) * ζ) / 3 ∧
      cutAngle (Circle.exp (π / 2) * ζ) / 3 < 1 := fun ζ => by
    have h1 := cutAngle_nonneg (Circle.exp (π / 2) * ζ)
    have h2 : cutAngle (Circle.exp (π / 2) * ζ) ≤ 2 := min_le_right _ _
    constructor
    · positivity
    · linarith
  have hdzero : ∀ t : ℝ, cutAngle (Circle.exp (π / 2) * Circle.exp (2 * π * t)) / 3 = 0 ↔
      ∃ n : ℤ, t + 1 / 4 = n := by
    intro t
    have h1 : Circle.exp (π / 2) * Circle.exp (2 * π * t) = Circle.exp (2 * π * (t + 1 / 4)) := by
      rw [← Circle.exp_add]
      congr 1
      ring
    have h2 : cutAngle (Circle.exp (2 * π * (t + 1 / 4))) = 0 ↔
        Circle.exp (2 * π * (t + 1 / 4)) = Circle.exp (2 * π * 0) := by
      have h3 : (0 : ℝ) < 2 := two_pos
      unfold cutAngle
      rw [mul_zero, Circle.exp_zero]
      constructor
      · intro h
        have h4 : |((Circle.exp (2 * π * (t + 1 / 4)) : Circle) : ℂ).arg| = 0 := by
          rcases min_choice |((Circle.exp (2 * π * (t + 1 / 4)) : Circle) : ℂ).arg| 2 with h5 | h5
          · rw [← h5]
            exact h
          · rw [h5] at h
            exact absurd h h3.ne'
        rcases (abs_arg_eq_iff le_rfl Real.pi_pos).1 h4 with h5 | h5
        · rw [h5, Circle.exp_zero]
        · rw [h5, neg_zero, Circle.exp_zero]
      · intro h
        rw [h]
        simp
    rw [h1, div_eq_zero_iff, or_iff_left (by norm_num : (3 : ℝ) ≠ 0), h2, exp_two_pi_eq_iff]
    simp
  have hp0 : ∀ ζ, 0 ≤ p ζ ∧ p ζ < 1 := fun ζ => by
    obtain ⟨t, rfl⟩ := hsurj ζ
    rw [hpt]
    exact ⟨(braceletProfile_two_branches t).1,
      max_lt (braceletProfile_mem_Ioo two_pos t).2 (braceletProfile_mem_Ioo two_pos (t + 1)).2⟩
  have hq0 : ∀ ζ, 0 ≤ q ζ ∧ q ζ < 1 := fun ζ => by
    obtain ⟨t, rfl⟩ := hsurj ζ
    rw [hqt]
    have h1 := (braceletProfile_two_branches t).2.1
    have h2 := lt_min (braceletProfile_mem_Ioo two_pos t).1
      (braceletProfile_mem_Ioo two_pos (t + 1)).1
    constructor <;> linarith
  have hpd : ∀ ζ, p ζ = 0 ↔ cutAngle (Circle.exp (π / 2) * ζ) / 3 = 0 := fun ζ => by
    obtain ⟨t, rfl⟩ := hsurj ζ
    rw [hpt, hdzero, (braceletProfile_two_branches t).2.2.1]
  have hqd : ∀ ζ, q ζ = 0 ↔ cutAngle (Circle.exp (π / 2) * ζ) / 3 = 0 := fun ζ => by
    obtain ⟨t, rfl⟩ := hsurj ζ
    rw [hqt, hdzero, neg_eq_zero, (braceletProfile_two_branches t).2.2.2]
  -- the identification of the annulus
  obtain ⟨ψ, hψ, hmono, hm1, h1, h0, hψp, hψq⟩ :=
    exists_fibreMap_nodes hp hq hd hp0 hq0 hd0 hpd hqd
  have hann := isAnnularNeighbourhood_torusWideAnnulus.comp_fibre
    (ρ := fun ζ : Circle => Circle.exp (π / 2) * ζ) (continuous_const.mul continuous_id)
    (Group.mulLeft_bijective _) hψ hmono hm1 h1 h0
  refine ⟨two_pos, _, braceletProfile 2, hann, hprof, ?_⟩
  -- the point of the curve at the time `t`
  have hpoint : ∀ t : ℝ,
      (braceletProfile 2 (t + 1) ≤ braceletProfile 2 t →
        torusWideAnnulus (Circle.exp (π / 2) * Circle.exp (2 * π * t),
          ψ (Circle.exp (2 * π * t), braceletProfile 2 t)) =
        (Circle.exp (π / 2) * Circle.exp (2 * π * t),
          Circle.exp (cutAngle (Circle.exp (π / 2) * Circle.exp (2 * π * t))))) ∧
      (braceletProfile 2 t ≤ braceletProfile 2 (t + 1) →
        torusWideAnnulus (Circle.exp (π / 2) * Circle.exp (2 * π * t),
          ψ (Circle.exp (2 * π * t), braceletProfile 2 t)) =
        (Circle.exp (π / 2) * Circle.exp (2 * π * t),
          Circle.exp (-cutAngle (Circle.exp (π / 2) * Circle.exp (2 * π * t))))) := by
    intro t
    constructor
    · intro h
      have h2 : braceletProfile 2 t = p (Circle.exp (2 * π * t)) := by
        rw [hpt, max_eq_left h]
      rw [h2, hψp]
      change (_, Circle.exp (3 * _)) = _
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    · intro h
      have h2 : braceletProfile 2 t = -q (Circle.exp (2 * π * t)) := by
        rw [hqt, neg_neg, min_eq_left h]
      rw [h2, hψq]
      change (_, Circle.exp (3 * _)) = _
      rw [mul_neg, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hexp1 : ∀ t : ℝ, Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := fun t => by
    have h := exp_two_pi_add_int t 1
    rwa [Int.cast_one] at h
  ext x
  have hT : x ∈ torusDouble ↔
      x.2 = Circle.exp (cutAngle x.1) ∨ x.2 = Circle.exp (-cutAngle x.1) :=
    abs_arg_eq_iff (cutAngle_nonneg _) (cutAngle_lt_pi _)
  rw [hT]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := hsurj (Circle.exp (-(π / 2)) * x.1)
    have hx1 : Circle.exp (π / 2) * Circle.exp (2 * π * t) = x.1 := by
      rw [ht, ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
    rcases hx with hx | hx
    · -- the upper branch: the larger of the two heights
      rcases le_total (braceletProfile 2 (t + 1)) (braceletProfile 2 t) with h | h
      · refine ⟨t, ?_⟩
        change torusWideAnnulus _ = x
        rw [(hpoint t).1 h, hx1]
        exact Prod.ext rfl hx.symm
      · refine ⟨t + 1, ?_⟩
        change torusWideAnnulus _ = x
        rw [hexp1, ← hexp1 t, (hpoint (t + 1)).1 (by rw [hper2]; exact h), hexp1, hx1]
        exact Prod.ext rfl hx.symm
    · -- the lower branch: the smaller of the two heights
      rcases le_total (braceletProfile 2 t) (braceletProfile 2 (t + 1)) with h | h
      · refine ⟨t, ?_⟩
        change torusWideAnnulus _ = x
        rw [(hpoint t).2 h, hx1]
        exact Prod.ext rfl hx.symm
      · refine ⟨t + 1, ?_⟩
        change torusWideAnnulus _ = x
        rw [hexp1, ← hexp1 t, (hpoint (t + 1)).2 (by rw [hper2]; exact h), hexp1, hx1]
        exact Prod.ext rfl hx.symm
  · rintro ⟨t, rfl⟩
    beta_reduce
    rcases le_total (braceletProfile 2 (t + 1)) (braceletProfile 2 t) with h | h
    · left
      rw [(hpoint t).1 h]
    · right
      rw [(hpoint t).2 h]

end MarkedSurface
