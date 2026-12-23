import Canon.Lemmas.Topology.Conical.Folds.Speed

/-!
# The points on the rays of an open mapping cylinder

In a chart of a fold every point of the open mapping cylinder near the wall lies on one ray.  Its
distance from the wall is at most the time along the ray.

## Main results

* `Topology.Fold.IsPolar.exists_ray_eq`: the points of a chart lie on its rays.
* `Topology.Fold.IsPolar.abs_height_le`: the height is at most the time.
-/

open Set

noncomputable section

namespace Topology.Fold

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {U A : Set V} {p : V → V'}
  {s₀ Q : Set ℤˣ} {δ₀ δ η ρ l t r : ℝ} {c₀ : E × ℝ → V'} {C : Chart E V} {S : E × ℝ × ℝ → ℝ} {u : E}
  {ε : ℤˣ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The polar height has the sign of the coordinate. -/
theorem pos_mul_polarHeight_iff {g : E × ℝ → ℝ} (ht : 0 < t) :
    0 < (ε : ℤ) * polarHeight g ((u, r), t) ↔ 0 < (ε : ℤ) * r := by
  rw [polarHeight, ← mul_assoc]
  exact mul_pos_iff_of_pos_right (by positivity)

omit [NormedSpace ℝ E] in
/-- A point of a chart lies on the sides of the chart. -/
theorem mem_sides_of_mem_sideBox {s : Set ℤˣ} (h : (u, r) ∈ sideBox E s δ)
    (hr : 0 < (ε : ℤ) * r) : ε ∈ s := by
  obtain ⟨h₁, h₂⟩ := OpenCone.mem_range_height_iff.1 h.2
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h₁.resolve_right (by simpa using hr)
  · exact h₂.resolve_right (by simpa using hr)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The coordinates of the points of the rays. -/
theorem IsPolar.ray_eq (hS : IsPolar C Q S η δ) (hl : l ∈ labels C.sides Q δ) (hu : ‖u‖ < η)
    (hρ : 0 < ρ) (hρη : ρ < η) : ∃ r, (u, r) ∈ sideBox E C.sides δ ∧
      ray C Q S ((u, ρ), l) = (C.param (u, r), ρ * speed Q l) ∧
        polarHeight C.height ((u, r), ρ * speed Q l) = l * (ρ * speed Q l) :=
  have h := hS.mem _ (mem_region hl hu hρ hρη)
  ⟨_, h.1, rfl, h.2⟩

omit [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- The points of a chart lie on its rays. -/
theorem IsPolar.exists_ray_eq (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) (hS : IsPolar C Q S η δ)
    (hr : (u, r) ∈ sideBox E C.sides δ) (hu : ‖u‖ < η) (ht : 0 < t)
    (h : (2 + δ ^ 2) * t ^ 2 + C.height (u, r) ^ 2 < η ^ 2) :
    ∃ l ∈ labels C.sides Q δ, ∃ ρ, 0 < ρ ∧ ρ < η ∧
      ρ ^ 2 ≤ (2 + δ ^ 2) * t ^ 2 + C.height (u, r) ^ 2 ∧ l * t = polarHeight C.height ((u, r), t) ∧
        ray C Q S ((u, ρ), l) = (C.param (u, r), t) := by
  have h0 : C.height (u, 0) = 0 := hC.height_zero u hr.1.1
  set l := polarHeight C.height ((u, r), t) / t with hl
  have hlt : l * t = polarHeight C.height ((u, r), t) := div_mul_cancel₀ _ ht.ne'
  have hsq : (l * t) ^ 2 = C.height (u, r) ^ 2 + r ^ 2 * t ^ 2 := hlt ▸ polarHeight_sq h0
  have hsign (ε : ℤˣ) : 0 < (ε : ℤ) * l ↔ 0 < (ε : ℤ) * r := by
    rw [← pos_mul_polarHeight_iff (g := C.height) (u := u) (r := r) ht, ← hlt, ← mul_assoc]
    exact (mul_pos_iff_of_pos_right ht).symm
  have hlab : l ∈ labels C.sides Q δ := by
    refine fun ε hε => ⟨mem_sides_of_mem_sideBox hr ((hsign ε).1 hε), fun hQ => ?_⟩
    have hs := mem_sides_of_mem_sideBox hr ((hsign ε).1 hε)
    rw [hS.height_eq ε ⟨hs, hQ⟩ _ hr ((hsign ε).1 hε), zero_pow two_ne_zero, zero_add,
      ← mul_pow, sq_eq_sq_iff_abs_eq_abs, abs_mul, abs_mul] at hsq
    rw [mul_right_cancel₀ (abs_pos.2 ht.ne').ne' hsq]
    exact hr.1.2
  have hs := speed_pos Q l
  have hρ : (t / speed Q l) ^ 2 ≤ (2 + δ ^ 2) * t ^ 2 + C.height (u, r) ^ 2 := by
    have h₁ : (speed Q l)⁻¹ ^ 2 ≤ 1 + l ^ 2 := by
      obtain ⟨ε, hε⟩ := exists_nonneg l
      have h₀ : 0 ≤ Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε :=
        indicator_nonneg (fun _ _ => sq_nonneg _) ε
      rw [speed_eq_of_nonneg hε, inv_inv, Real.sq_sqrt (by linarith)]
      refine add_le_add_right ((indicator_le_self' (fun _ _ => sq_nonneg _) ε).trans ?_) 1
      rw [← sq_abs l, abs_eq_of_nonneg hε]
      exact pow_le_pow_left₀ (mul_nonneg hε (Real.smoothTransition.nonneg _))
        (mul_le_of_le_one_right hε (Real.smoothTransition.le_one _)) 2
    have h₂ : r ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_lt.1 hr.1.2).1.le (abs_lt.1 hr.1.2).2.le
    rw [div_eq_mul_inv, mul_pow]
    nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg t)]
  have hη : t / speed Q l < η :=
    lt_of_pow_lt_pow_left₀ 2 hS.pos.le (hρ.trans_lt h)
  have hts : t / speed Q l * speed Q l = t := div_mul_cancel₀ _ hs.ne'
  refine ⟨l, hlab, t / speed Q l, div_pos ht hs, hη, hρ, hlt, ?_⟩
  have hm := mem_region hlab hu (div_pos ht hs) hη
  rw [hts, hlt] at hm
  rw [ray, hts]
  exact Prod.ext (congrArg C.param (Prod.ext rfl (hlt ▸ hS.eq u r t hr hm))) rfl

omit [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- The height of a point of a ray is at most the time. -/
theorem IsPolar.abs_height_le (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) (hS : IsPolar C Q S η δ)
    (hρ : 0 < ρ) (hr : (u, r) ∈ sideBox E C.sides δ)
    (h : polarHeight C.height ((u, r), ρ * speed Q l) = l * (ρ * speed Q l)) :
    |C.height (u, r)| ≤ ρ := by
  have hs := mul_pos hρ (speed_pos Q l)
  have hsq := polarHeight_sq (x := ((u, r), ρ * speed Q l)) (hC.height_zero u hr.1.1)
  rw [h] at hsq
  obtain ⟨ε, hε⟩ := exists_nonneg l
  rcases hε.eq_or_lt with h0 | hl
  · obtain rfl : l = 0 := by simpa using h0.symm
    have : C.height (u, r) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (r * (ρ * speed Q 0))]
    rw [pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (sq_nonneg _)), abs_zero]
    exact hρ.le
  · by_cases hQ : ε ∈ Q
    · refine (abs_le_of_sq_le_sq (b := |l| * (ρ * speed Q l)) ?_ (by positivity)).trans ?_
      · rw [mul_pow, sq_abs, ← mul_pow, hsq]
        nlinarith [sq_nonneg (r * (ρ * speed Q l))]
      · nlinarith [abs_mul_speed_lt_one hQ hl]
    · have hr' : 0 < (ε : ℤ) * r := by
        rw [← pos_mul_polarHeight_iff (g := C.height) (u := u) hs, h, ← mul_assoc]
        exact mul_pos hl hs
      rw [hS.height_eq ε ⟨mem_sides_of_mem_sideBox hr hr', hQ⟩ _ hr hr', abs_zero]
      exact hρ.le

end Topology.Fold

end
