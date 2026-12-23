/-
Links of the thickened twice-punctured disc over round circles with centres on the axis.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcKnots
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneShadow

/-!
# Links over round circles

Two round circles of the plane with different centres on the horizontal axis meet transversely,
unless they touch each other on the axis.

## Main results

* `Skein.TwicePuncturedDisc.isRegularOver_of_circles`: the shadows of a link over round circles
  with centres on the axis are regular, if no two circles meet on the axis and no three in a point.
* `Skein.TwicePuncturedDisc.apply_one_ne_zero_of_mem_crossingSet`: its crossings lie off the axis.
-/

open Set Function Real TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

open Fibred

variable {n : ℕ} {a ρ : Fin n → ℝ} {c : Fin n → ℝ → Opens.interior twicePuncturedDisc × ℝ}

/-- Two points of one of the circles coincide only after full turns. -/
theorem exists_int_of_circle {a r t t' : ℝ} (hr : 0 < r)
    (h : (!₂[a + r * cos (2 * π * t), r * sin (2 * π * t)] : EuclideanSpace ℝ (Fin 2)) =
      !₂[a + r * cos (2 * π * t'), r * sin (2 * π * t')]) : ∃ k : ℤ, t' = t + k := by
  rw [euclidean_two_eq_iff] at h
  exact exists_int_eq_add_of_cos_eq_of_sin_eq
    (mul_left_cancel₀ hr.ne' (by linarith [h.1])) (mul_left_cancel₀ hr.ne' h.2)

/-- The equation of a circle at one of its points. -/
theorem circle_eq {a r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (h : p = !₂[a + r * cos θ, r * sin θ]) : (p 0 - a) ^ 2 + p 1 ^ 2 = r ^ 2 := by
  subst h
  change (a + r * cos θ - a) ^ 2 + (r * sin θ) ^ 2 = r ^ 2
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ

/-- **Links over round circles with centres on the axis have regular shadows**, if no two of the
circles meet on the axis and no three in a point. -/
theorem isRegularOver_of_circles (hc : IsCoreSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hρ : ∀ i, 0 < ρ i)
    (hform : ∀ i t, ((c i t).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[a i + ρ i * cos (2 * π * t), ρ i * sin (2 * π * t)])
    (h2 : ∀ i j, i ≠ j → ∀ x y : ℝ, (x - a i) ^ 2 + y ^ 2 = ρ i ^ 2 →
      (x - a j) ^ 2 + y ^ 2 = ρ j ^ 2 → a i ≠ a j ∧ y ≠ 0)
    (h3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x y : ℝ, (x - a i) ^ 2 + y ^ 2 = ρ i ^ 2 →
      (x - a j) ^ 2 + y ^ 2 = ρ j ^ 2 → (x - a k) ^ 2 + y ^ 2 ≠ ρ k ^ 2) :
    IsRegularOver (thickenedOrientation orientation) Prod.fst c univ := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have hone : ∀ i t t', (c i t).1 = (c i t').1 → ∃ k : ℤ, t' = t + k := fun i t t' h =>
    exists_int_of_circle (hρ i) (by rw [← hform, ← hform, h])
  refine isRegularOver_of_hasDerivAt hc
    (v := fun i t => !₂[ρ i * (-sin (2 * π * t) * (2 * π)), ρ i * (cos (2 * π * t) * (2 * π))])
    (fun i t => ?_) (fun i t h0 => ?_) (fun i j t t' h hne => ?_) fun i j k t t' t'' hij hjk => ?_
  · simp only [hform]
    exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (ρ i)).const_add (a i))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (ρ i))
  · have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have hs := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left (hρ i).ne')).resolve_right hpi
    have hc := (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left (hρ i).ne')).resolve_right hpi
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [neg_eq_zero.1 hs, hc] at this
    norm_num at this
  · have hij : i ≠ j := fun hij => hne ⟨hij, hone i t t' (by rw [h, hij])⟩
    have e : (!₂[a i + ρ i * cos (2 * π * t), ρ i * sin (2 * π * t)] :
        EuclideanSpace ℝ (Fin 2)) = !₂[a j + ρ j * cos (2 * π * t'), ρ j * sin (2 * π * t')] := by
      rw [← hform, ← hform, h]
    obtain ⟨ha, hy⟩ := h2 i j hij _ _ (circle_eq (hform i t))
      (circle_eq ((congrArg Subtype.val h).trans (hform j t')))
    rw [hform] at hy
    obtain ⟨e0, e1⟩ := euclidean_two_eq_iff.1 e
    have hy' : ρ i * sin (2 * π * t) ≠ 0 := hy
    refine LinearIndependent.pair_iff.2 fun s u hsu => ?_
    obtain ⟨h0, h1⟩ := euclidean_two_eq_iff.1 (show
      (!₂[s * (ρ i * (-sin (2 * π * t) * (2 * π))) + u * (ρ j * (-sin (2 * π * t') * (2 * π))),
        s * (ρ i * (cos (2 * π * t) * (2 * π))) + u * (ρ j * (cos (2 * π * t') * (2 * π)))] :
        EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] by
      rw [euclidean_two_zero, ← hsu]
      ext l
      fin_cases l <;> rfl)
    have hsum : s + u = 0 := by
      have : (s + u) * (ρ i * sin (2 * π * t) * (2 * π)) = 0 := by
        linear_combination -h0 + u * (2 * π) * e1
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hy' hpi)
    have hu : u = 0 := by
      have : u * ((a i - a j) * (2 * π)) = 0 := by
        linear_combination h1 + u * (2 * π) * e0 - ρ i * (cos (2 * π * t) * (2 * π)) * hsum
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (sub_ne_zero.2 ha) hpi)
    exact ⟨by linarith, hu⟩
  · by_cases h12 : i = j
    · exact Or.inl ⟨h12, hone i t t' (by rw [hij, h12])⟩
    by_cases h23 : j = k
    · exact Or.inr (Or.inl ⟨h23, hone j t' t'' (by rw [hjk, h23])⟩)
    by_cases h13 : i = k
    · exact Or.inr (Or.inr ⟨h13, hone i t t'' (by rw [hij, hjk, h13])⟩)
    exact absurd (circle_eq ((congrArg Subtype.val (hij.trans hjk)).trans (hform k t'')))
      (h3 i j k h12 h23 h13 _ _ (circle_eq (hform i t))
        (circle_eq ((congrArg Subtype.val hij).trans (hform j t'))))

/-- The crossings of a link over round circles with centres on the axis lie off the axis, if no two
of the circles meet on the axis. -/
theorem apply_one_ne_zero_of_mem_crossingSet (hρ : ∀ i, 0 < ρ i)
    (hform : ∀ i t, ((c i t).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[a i + ρ i * cos (2 * π * t), ρ i * sin (2 * π * t)])
    (h2 : ∀ i j, i ≠ j → ∀ x y : ℝ, (x - a i) ^ 2 + y ^ 2 = ρ i ^ 2 →
      (x - a j) ^ 2 + y ^ 2 = ρ j ^ 2 → y ≠ 0) {y : Opens.interior twicePuncturedDisc}
    (hy : y ∈ crossingSet Prod.fst c) : (y : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
  obtain ⟨i, j, t, t', h, h', hne⟩ := hy
  have hij : i ≠ j := fun hij => hne ⟨hij, exists_int_of_circle (hρ i) (by
    rw [← hform, ← hform, h, hij, h'])⟩
  exact h2 i j hij _ _ (circle_eq ((congrArg Subtype.val h).symm.trans (hform i t)))
    (circle_eq ((congrArg Subtype.val h').symm.trans (hform j t')))

end Skein.TwicePuncturedDisc
