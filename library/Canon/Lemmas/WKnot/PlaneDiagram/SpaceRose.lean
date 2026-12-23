import Canon.Lemmas.GaussDiagram.Goussarov.Drawing
import Canon.Lemmas.WKnot.PlaneDiagram.LongRose

/-!
# A long rose in space

The long rose is lifted to space by a height function that may take any values at its passages
through the origin.  The curve meets itself where two passages have one height.

## Main results

* `WKnot.LongRose.exists_curve`
-/

open Real Set Diagram Knot
open scoped ContDiff Topology

noncomputable section

namespace WKnot.LongRose

/-- **A long curve with prescribed double points.**  A long curve in space runs through the
vertical axis at the half integers between `0` and `n + 1 / 2`, with horizontal velocity and at
prescribed heights, and has no other self-intersection.  The sense of the turn from one of these
directions to a later one depends on the parity of the number of half integers between them. -/
theorem exists_curve (n : ℕ) (c : ℝ → ℝ) : ∃ f : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ f ∧
    (∀ t, deriv f t ≠ 0) ∧ (∃ R : ℝ, ∀ t, R ≤ |t| → f t = LongKnot.line t) ∧
    (∀ t t', t ≠ t' → (f t = f t' ↔
      ∃ k < 2 * n + 2, ∃ k' < 2 * n + 2, t = (k : ℝ) / 2 ∧ t' = (k' : ℝ) / 2 ∧ c t = c t')) ∧
    (∀ k < 2 * n + 2, deriv f ((k : ℝ) / 2) 2 = 0) ∧
    ∀ k < 2 * n + 2, ∀ k' < 2 * n + 2, k < k' → 0 < (-1) ^ (k + k') *
      planeDet (vertProj (deriv f ((k : ℝ) / 2))) (vertProj (deriv f ((k' : ℝ) / 2))) := by
  obtain ⟨h, hh, hS, R, hR⟩ := GaussWord.exists_smooth_interpolation
    ((Finset.range (2 * n + 2)).image fun k : ℕ => (k : ℝ) / 2) c
  let g (t : ℝ) : ℝ := t - sin (4 * π * t) / (4 * π)
  have hg (k : ℕ) : g (k / 2) = k / 2 := by
    simp only [g]
    rw [show 4 * π * (k / 2) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
    ring
  have hg' (k : ℕ) : HasDerivAt g 0 (k / 2) := by
    have h1 := ((hasDerivAt_id ((k : ℝ) / 2)).const_mul (4 * π)).sin.div_const (4 * π)
    have h2 := (hasDerivAt_id ((k : ℝ) / 2)).sub h1
    simp only [id_eq, mul_one] at h2
    rwa [show 4 * π * (k / 2) = k * (2 * π) by ring, cos_nat_mul_two_pi, one_mul,
      div_self (by positivity), sub_self] at h2
  let f (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[radius n t * (1 - 2 * turn n t),
    radius n t * (turn n t * (1 - turn n t)), h (g t)]
  have hr := contDiff_radius n
  have hs := contDiff_turn n
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hr.mul (contDiff_const.sub (contDiff_const.mul hs))
    · exact hr.mul (hs.mul (contDiff_const.sub hs))
    · have : ContDiff ℝ ∞ g := by fun_prop
      exact hh.comp this
  have hcoord (i : Fin 3) (t : ℝ) : HasDerivAt (fun t => f t i) (deriv f t i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hf.differentiable (by simp) t).hasDerivAt
  have hr' (t : ℝ) : HasDerivAt (radius n) (deriv (radius n) t) t :=
    (hr.differentiable (by simp) t).hasDerivAt
  have hs' (t : ℝ) : HasDerivAt (turn n) (deriv (turn n) t) t :=
    (hs.differentiable (by simp) t).hasDerivAt
  have hd0 (t : ℝ) : deriv f t 0 = deriv (radius n) t * (1 - 2 * turn n t) +
      radius n t * -(2 * deriv (turn n) t) :=
    (hcoord 0 t).unique ((hr' t).mul (((hs' t).const_mul 2).const_sub 1))
  have hd1 (t : ℝ) : deriv f t 1 = deriv (radius n) t * (turn n t * (1 - turn n t)) +
      radius n t * (deriv (turn n) t * (1 - turn n t) + turn n t * -deriv (turn n) t) :=
    (hcoord 1 t).unique ((hr' t).mul ((hs' t).mul ((hs' t).const_sub 1)))
  have hturn (s : ℝ) : 0 < 1 - 2 * s + 2 * s ^ 2 := by nlinarith [sq_nonneg (1 - 2 * s)]
  refine ⟨f, hf, fun t ht => ?_, ?_, fun t t' htt => ⟨fun h1 => ?_, ?_⟩, fun k hk => ?_,
    fun k hk k' hk' hkk => ?_⟩
  · have h0 := hd0 t
    have h1 := hd1 t
    rw [ht] at h0 h1
    simp only [PiLp.zero_apply] at h0 h1
    have h2 : deriv (radius n) t * (1 - 2 * turn n t + 2 * turn n t ^ 2) = 0 := by
      linear_combination -(1 - 2 * turn n t) * h0 - 2 * h1
    have h3 : radius n t * deriv (turn n) t * (1 - 2 * turn n t + 2 * turn n t ^ 2) = 0 := by
      linear_combination (turn n t * (1 - turn n t)) * h0 - (1 - 2 * turn n t) * h1
    rcases mul_deriv_turn_ne_zero_or t with h4 | h4
    · exact h4 ((mul_eq_zero.1 h3).resolve_right (hturn _).ne')
    · exact h4 ((mul_eq_zero.1 h2).resolve_right (hturn _).ne')
  · refine ⟨max (n + 1) (R + 1), fun t ht => ?_⟩
    rw [max_le_iff] at ht
    have h1 : turn n t = 0 ∨ turn n t = 1 := by
      rcases le_abs.1 ht.1 with h1 | h1
      · exact Or.inr (turn_of_ge (by linarith))
      · exact Or.inl (turn_of_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
    have h2 : R ≤ |g t| := by
      have h3 : |sin (4 * π * t) / (4 * π)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π)]
        exact div_le_one_of_le₀ ((abs_sin_le_one _).trans (by linarith [two_le_pi])) (by positivity)
      linarith [abs_sub_abs_le_abs_sub t (sin (4 * π * t) / (4 * π)), ht.2]
    ext i
    fin_cases i
    · simpa [f, LongKnot.line] using radius_mul_of_turn h1
    · rcases h1 with h1 | h1 <;> simp [f, LongKnot.line, h1]
    · simpa [f, LongKnot.line] using hR _ h2
  · have h2 : radius n t * (1 - 2 * turn n t) = radius n t' * (1 - 2 * turn n t') :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h1
    have h3 : radius n t * (turn n t * (1 - turn n t)) =
        radius n t' * (turn n t' * (1 - turn n t')) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h1
    have h4 : h (g t) = h (g t') := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
    obtain ⟨k, hk, rfl⟩ := radius_eq_zero_iff.1 (not_not.1 fun h5 => htt (eq_of_eq h5 h2 h3))
    obtain ⟨k', hk', rfl⟩ := radius_eq_zero_iff.1
      (not_not.1 fun h5 => htt (eq_of_eq h5 h2.symm h3.symm).symm)
    refine ⟨k, hk, k', hk', rfl, rfl, ?_⟩
    rwa [hg, hg, hS _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)),
      hS _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk'))] at h4
  · rintro ⟨k, hk, k', hk', rfl, rfl, h1⟩
    have h2 : h (g (k / 2)) = h (g (k' / 2)) := by
      rwa [hg, hg, hS _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)),
        hS _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk'))]
    simp only [f, radius_eq_zero_iff.2 ⟨k, hk, rfl⟩, radius_eq_zero_iff.2 ⟨k', hk', rfl⟩, h2,
      zero_mul]
  · have h1 := ((hh.differentiable (by simp) (g (k / 2))).hasDerivAt).comp ((k : ℝ) / 2) (hg' k)
    rw [mul_zero] at h1
    exact (hcoord 2 _).unique h1
  · obtain ⟨h1, h2, h3⟩ := turn_lt hkk hk'
    have hk0 := radius_eq_zero_iff.2 ⟨k, hk, rfl⟩
    have hk0' := radius_eq_zero_iff.2 ⟨k', hk', rfl⟩
    have h4 : (-1 : ℝ) ^ (k + k') * ((-1) ^ k * (-1) ^ k') = 1 := by
      rw [← pow_add, ← mul_pow]
      norm_num
    have h5 : (-1 : ℝ) ^ (k + k') * planeDet (vertProj (deriv f ((k : ℝ) / 2)))
        (vertProj (deriv f ((k' : ℝ) / 2))) = (2 * π) ^ 2 * ((turn n (k' / 2) - turn n (k / 2)) *
          ((1 - turn n (k / 2)) * (1 - turn n (k' / 2)) + turn n (k / 2) * turn n (k' / 2))) := by
      simp only [planeDet, vertProj, hd0, hd1, hk0, hk0', zero_mul, add_zero,
        (hasDerivAt_radius hk).deriv, (hasDerivAt_radius hk').deriv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((2 * π) ^ 2 * ((turn n (k' / 2) - turn n (k / 2)) *
          ((1 - turn n (k / 2)) * (1 - turn n (k' / 2)) + turn n (k / 2) * turn n (k' / 2)))) * h4
    rw [h5]
    have h6 : 0 < turn n (k' / 2) := h1.trans h2
    have h7 : 0 < 1 - turn n (k / 2) := by linarith
    have h8 : 0 < 1 - turn n (k' / 2) := by linarith
    have h9 : 0 < turn n (k' / 2) - turn n (k / 2) := by linarith
    positivity

end WKnot.LongRose
