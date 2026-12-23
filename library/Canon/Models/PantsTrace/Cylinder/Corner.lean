import Canon.Models.PantsTrace.Cylinder.Lift

open Set Function

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace PantsTrace

/-- On the hole, off its corner `γ = 1`, the top edge lies strictly beyond the corner
direction: `(a - cos 1) sin γ < sin 1 (a - cos γ)` for `γ ∈ (1, π]`. -/
theorem hole_dir_lt {γ : ℝ} (h1 : 1 < γ) (h2 : γ ≤ Real.pi) :
    (a - Real.cos 1) * Real.sin γ < Real.sin 1 * (a - Real.cos γ) := by
  set u := (γ - 1) / 2 with hu
  have hγ : γ = 1 + 2 * u := by rw [hu]; ring
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u < Real.pi / 2 := by rw [hu]; linarith [Real.pi_gt_three]
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu1⟩
  have hS := sin_one_pos
  have hac := a_cos_one_lt
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hpos : 0 < 2 * Real.sin u * (a * Real.sin 1 * Real.sin u +
      Real.cos u * (1 - a * Real.cos 1)) :=
    mul_pos (mul_pos two_pos hsu)
      (add_pos (mul_pos (mul_pos ha hS) hsu) (mul_pos hcu (by linarith)))
  have hsin : Real.sin γ = Real.sin 1 * (2 * Real.cos u ^ 2 - 1) +
      Real.cos 1 * (2 * Real.sin u * Real.cos u) := by
    rw [hγ, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hcos : Real.cos γ = Real.cos 1 * (2 * Real.cos u ^ 2 - 1) -
      Real.sin 1 * (2 * Real.sin u * Real.cos u) := by
    rw [hγ, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
  have key : Real.sin 1 * (a - Real.cos γ) - (a - Real.cos 1) * Real.sin γ =
      2 * Real.sin u * (a * Real.sin 1 * Real.sin u + Real.cos u * (1 - a * Real.cos 1)) := by
    rw [hsin, hcos]
    linear_combination (2 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq 1 -
      (2 * a * Real.sin 1) * Real.sin_sq_add_cos_sq u
  linarith

/-- The corner-direction test is invariant under a half-turn. -/
theorem corner_test_add_int_mul (φ : ℝ) (m : ℤ) :
    (Real.sin 1 * |Real.cos (φ + m * Real.pi)| = (a - Real.cos 1) * |Real.sin (φ + m * Real.pi)|)
      ↔ Real.sin 1 * |Real.cos φ| = (a - Real.cos 1) * |Real.sin φ| := by
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, abs_mul, abs_mul, abs_neg_one_zpow,
    one_mul, one_mul]

/-- The polar coordinates of the top edge. -/
theorem top_coords (θ : ℝ) :
    ρK (ψK θ) * Real.cos (ψK θ) = cylTopAmb (circPt θ) 0 ∧
      ρK (ψK θ) * Real.sin (ψK θ) = cylTopAmb (circPt θ) 1 := by
  rw [cylTopAmb_polar, pt_zero, pt_one]
  exact ⟨rfl, rfl⟩

/-- Off the corner angles, the direction of the top edge is not a corner direction. -/
theorem corner_dir {θ : ℝ} (hθ : θ ∉ cornerSet) :
    Real.sin 1 * |Real.cos (ψK θ)| ≠ (a - Real.cos 1) * |Real.sin (ψK θ)| := by
  obtain ⟨m, hm⟩ := exists_shift θ
  have hθ' : θ + m * Real.pi ∉ cornerSet := by
    rintro ⟨k, hk⟩
    refine hθ ⟨k - m, ?_⟩
    push_cast
    rcases hk with h | h
    · left; linear_combination h
    · right; linear_combination h
  intro heq
  rw [← corner_test_add_int_mul _ m, ← ψK_add_int_mul] at heq
  set x := θ + m * Real.pi with hx
  have hS := sin_one_pos
  have hA := band_pos
  have hρ := ρK_pos (ψK x)
  obtain ⟨c0, c1⟩ := top_coords x
  have e : Real.sin 1 * |ρK (ψK x) * Real.cos (ψK x)| =
      (a - Real.cos 1) * |ρK (ψK x) * Real.sin (ψK x)| := by
    rw [abs_mul, abs_mul, abs_of_pos hρ]
    linear_combination ρK (ψK x) * heq
  rw [c0, c1] at e
  have hne1 : x ≠ -(1 / 2) := fun h => hθ' ⟨0, Or.inr (by rw [h]; push_cast; ring)⟩
  have hne2 : x ≠ 1 / 2 := fun h => hθ' ⟨0, Or.inl (by rw [h]; push_cast; ring)⟩
  rcases lt_or_ge x (1 / 2) with hlt | hge
  · have hb := cylTopAmb_band ⟨hm.1, hlt.le⟩
    rw [hb, pt_zero, pt_one, abs_neg, abs_of_pos hS, abs_mul, abs_mul,
      abs_of_pos hA, abs_of_pos (two_pos : (0 : ℝ) < 2)] at e
    have hx1 : |x| < 1 / 2 := abs_lt.2 ⟨lt_of_le_of_ne hm.1 hne1.symm, hlt⟩
    nlinarith [mul_pos hS hA]
  · have hx2 : 1 / 2 < x := lt_of_le_of_ne hge hne2.symm
    have hh := cylTopAmb_hole ⟨hge, hm.2.le⟩
    rw [hh, pt_zero, pt_one, abs_neg] at e
    have hγ1 : 1 < 2 * x := by linarith
    have hγ2 : 2 * x < 2 * Real.pi - 1 := by linarith [hm.2]
    have hcpos : 0 < a - Real.cos (2 * x) := by
      have := Real.cos_le_one (2 * x); norm_num [a]; linarith
    rw [abs_of_pos hcpos] at e
    rcases le_or_gt (2 * x) Real.pi with hle | hgt
    · have hs0 : 0 ≤ Real.sin (2 * x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
      rw [abs_of_nonneg hs0] at e
      linarith [hole_dir_lt hγ1 hle]
    · have hs' : Real.sin (2 * Real.pi - 2 * x) = -Real.sin (2 * x) := by
        rw [Real.sin_two_pi_sub]
      have hc' : Real.cos (2 * Real.pi - 2 * x) = Real.cos (2 * x) := by
        rw [Real.cos_two_pi_sub]
      have hs0 : 0 ≤ Real.sin (2 * Real.pi - 2 * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hl := hole_dir_lt (γ := 2 * Real.pi - 2 * x) (by linarith) (by linarith)
      rw [hs', hc'] at hl
      rw [hs'] at hs0
      rw [abs_of_nonpos (by linarith)] at e
      linarith

end PantsTrace
