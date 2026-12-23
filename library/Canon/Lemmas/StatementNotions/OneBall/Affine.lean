/-
Any two intervals are homeomorphic.
-/
import Canon.StatementNotions.OneBall

/-!
# Affine homeomorphisms of intervals

## Main results

* `PLBlob.OneBall.nonempty_hom`: any two intervals have an increasing homeomorphism.
-/

open CategoryTheory Set

namespace PLBlob.OneBall

/-- Any two intervals have an increasing piecewise-linear homeomorphism. -/
theorem nonempty_hom (J J' : OneBall) : Nonempty (J ⟶ J') := by
  let g (a b c d : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
    ((d - c) / (b - a)) • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ a) + AffineMap.const ℝ ℝ c
  have hg (a b c d t : ℝ) : g a b c d t = (d - c) / (b - a) * (t - a) + c := rfl
  have hm {a b c d : ℝ} (hab : a < b) (hcd : c < d) : MapsTo (g a b c d) (Icc a b) (Icc c d) := by
    intro t ht
    rw [hg, div_mul_eq_mul_div]
    have h := div_le_of_le_mul₀ (sub_nonneg.2 hab.le) (sub_nonneg.2 hcd.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (sub_nonneg.2 hcd.le))
    exact ⟨le_add_of_nonneg_left (div_nonneg (mul_nonneg (sub_nonneg.2 hcd.le) (sub_nonneg.2 ht.1))
      (sub_nonneg.2 hab.le)), by linarith⟩
  have hi {a b c d : ℝ} (hab : a < b) (hcd : c < d) (t : ℝ) : g c d a b (g a b c d t) = t := by
    rw [hg, hg]
    have := (sub_pos.2 hab).ne'
    have := (sub_pos.2 hcd).ne'
    field_simp
    ring
  refine ⟨⟨.ofAffine (g J.1.fst J.1.snd J'.1.fst J'.1.snd) (g J'.1.fst J'.1.snd J.1.fst J.1.snd)
    (AffineMap.continuous_of_finiteDimensional _) (AffineMap.continuous_of_finiteDimensional _)
    (hm J.2 J'.2) (hm J'.2 J.2) (fun t _ => hi J.2 J'.2 t) fun t _ => hi J'.2 J.2 t,
    fun s t hst => ?_⟩⟩
  change g _ _ _ _ _ ≤ g _ _ _ _ _
  rw [hg, hg]
  have := div_nonneg (sub_nonneg.2 J'.2.le) (sub_nonneg.2 J.2.le)
  gcongr

end PLBlob.OneBall
