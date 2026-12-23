/-
The standard `0`-smoothing near the faces of the standard ball.
-/
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The standard `0`-smoothing near the faces of the standard ball

The standard `0`-smoothing of the standard crossing is a flat picture: it lies in the plane
`z = 0` and, where one of the first two coordinates has absolute value at least `2`, it is the
strips of half-width `1/4` along the coordinate axes, like the standard crossing itself.

## Main results

* `Skein.KCF.abs_abs_sub_sub_smoothAbs_le_iff`: for `2 ≤ |a|`, the inequality
  `||b - a| - smoothAbs (a + b)| ≤ 1/2` says `|b| ≤ 1/4`.
* `Skein.KCF.IsFlatPicture`, `Skein.KCF.isFlatPicture_zeroSmoothing`.
-/

noncomputable section

namespace Skein.KCF

/-- Away from the corner the band around the rounded corner is the straight strip: for
`2 ≤ |a|`, the inequality `||b - a| - smoothAbs (a + b)| ≤ 1/2` says `|b| ≤ 1/4`. -/
theorem abs_abs_sub_sub_smoothAbs_le_iff {a b : ℝ} (ha : 2 ≤ |a|) :
    |(|b - a|) - smoothAbs (a + b)| ≤ 1 / 2 ↔ |b| ≤ 1 / 4 := by
  constructor
  · intro h
    rw [abs_le] at h
    rcases lt_or_ge ((a + b) * (a + b)) 2 with hu | hu
    · -- near the corner the two arcs are far from the point
      exfalso
      have hs := smoothAbs_mul_self (a + b)
      have hs0 := smoothAbs_pos (a + b)
      have ht := Real.smoothTransition.le_one (2 - (a + b) * (a + b))
      have hs1 : smoothAbs (a + b) < 7 / 4 := by
        by_contra hc
        rw [not_lt] at hc
        nlinarith
      have hu1 : |a + b| < 3 / 2 := by
        rw [abs_lt]
        constructor <;> nlinarith
      rw [abs_lt] at hu1
      rcases le_abs'.1 ha with ha' | ha'
      · have : 5 / 2 ≤ |b - a| := le_abs.2 (Or.inl (by linarith))
        linarith
      · have : 5 / 2 ≤ |b - a| := le_abs.2 (Or.inr (by linarith))
        linarith
    · rw [smoothAbs_eq_abs hu] at h
      rw [abs_le]
      rcases le_abs'.1 ha with ha' | ha' <;>
        rcases abs_cases (b - a) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (a + b) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        constructor <;> linarith
  · intro h
    rw [abs_le] at h
    have hu : 3 / 2 ≤ |a + b| := by
      rcases le_abs'.1 ha with ha' | ha'
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    rw [smoothAbs_eq_abs_of_le hu, abs_le]
    rcases le_abs'.1 ha with ha' | ha' <;>
      rcases abs_cases (b - a) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases (a + b) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      constructor <;> linarith

/-- The picture `T` in `ℝ³` is flat, and near the four faces `|X| = 3`, `|Y| = 3` of the standard
ball it is the pair of flat strips of half-width `1/4` along the first two axes. -/
structure IsFlatPicture (T : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The picture lies in the plane `z = 0`. -/
  flat : ∀ p ∈ T, p 2 = 0
  /-- Where `2 ≤ |X|`, the picture is the strip along the first axis. -/
  first : ∀ p ∈ standardBall, 2 ≤ |p 0| → (p ∈ T ↔ p 2 = 0 ∧ |p 1| ≤ 1 / 4)
  /-- Where `2 ≤ |Y|`, the picture is the strip along the second axis. -/
  second : ∀ p ∈ standardBall, 2 ≤ |p 1| → (p ∈ T ↔ p 2 = 0 ∧ |p 0| ≤ 1 / 4)

/-- The standard `0`-smoothing is a flat picture. -/
theorem isFlatPicture_zeroSmoothing : IsFlatPicture zeroSmoothing where
  flat p hp := hp.1
  first p _ h := by
    change (p 2 = 0 ∧ |(|p 1 - p 0|) - smoothAbs (p 0 + p 1)| ≤ 1 / 2) ↔ _
    rw [abs_abs_sub_sub_smoothAbs_le_iff h]
  second p _ h := by
    change (p 2 = 0 ∧ |(|p 1 - p 0|) - smoothAbs (p 0 + p 1)| ≤ 1 / 2) ↔ _
    rw [abs_sub_comm (p 1) (p 0), add_comm (p 0) (p 1), abs_abs_sub_sub_smoothAbs_le_iff h]

end Skein.KCF
