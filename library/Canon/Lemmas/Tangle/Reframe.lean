import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Moving the framing of a fixed tangle towards a field of vectors

Let `ν` be the framing of a framed tangle, `C` a smooth field of vectors on space and `B` a smooth
function on space with values in `[0, 1]` that vanishes on the end lines of the box. If, at the
points of the tangle where `B` does not vanish, no vector of the segment from `ν` to `C` is
tangent to the tangle, then `(1 - B) ν + B C` is a framing of the same tangle, and the segment
from `ν` to it is a fixed-end isotopy of framed tangles.

## Main results

* `FramedTangleB.exists_reframe`: the framed tangle with the framing `(1 - B) ν + B C`, and its
  fixed-end isotopy with the given one.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- Moving the framing of a tangle towards a field of vectors. Let `B` be a smooth function on
space with values in `[0, 1]` that vanishes on the end lines, and `C` a smooth field of vectors
on space, such that at every point of the tangle where `B` does not vanish no vector of the
segment from the framing vector to the vector of `C` is a multiple of the velocity. Then the
framing `(1 - B) ν + B C` is a framing of the same tangle, and the two framed tangles are
fixed-end isotopic. -/
theorem exists_reframe (T : FramedTangleB a c) {B : ℝ × ℝ × ℝ → ℝ}
    {C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hB01 : ∀ p, B p ∈ Icc (0 : ℝ) 1)
    (hend : ∀ p ∈ TangleB.endLines T.width T.height, B p = 0)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B (T.arc i t) ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - u) • T.arcFrame i t + u • C (T.arc i t) ≠ r • deriv (T.arc i) t)
    (hcircle : ∀ j t, B (T.circle j t) ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - u) • T.circleFrame j t + u • C (T.circle j t) ≠ r • deriv (T.circle j) t) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧
      (∀ i t, T'.arcFrame i t =
        (1 - B (T.arc i t)) • T.arcFrame i t + B (T.arc i t) • C (T.arc i t)) ∧
      (∀ j t, T'.circleFrame j t =
        (1 - B (T.circle j t)) • T.circleFrame j t + B (T.circle j t) • C (T.circle j t)) ∧
      T.FixedEndIsotopic T' := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, s * B p ∈ Icc (0 : ℝ) 1 := fun s hs p =>
    ⟨mul_nonneg hs.1 (hB01 p).1, mul_le_one₀ hs.2 (hB01 p).1 (hB01 p).2⟩
  have keyA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - s * B (T.arc i t)) • T.arcFrame i t + (s * B (T.arc i t)) • C (T.arc i t) ≠
        r • deriv (T.arc i) t := by
    intro i t ht s hs r
    by_cases h0 : B (T.arc i t) = 0
    · rw [h0, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact T.arcFrame_not_tangent i t ht r
    · exact harc i t ht h0 _ (hmem s hs _) r
  have keyC : ∀ j t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - s * B (T.circle j t)) • T.circleFrame j t + (s * B (T.circle j t)) • C (T.circle j t) ≠
        r • deriv (T.circle j) t := by
    intro j t s hs r
    by_cases h0 : B (T.circle j t) = 0
    · rw [h0, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact T.circleFrame_not_tangent j t r
    · exact hcircle j t h0 _ (hmem s hs _) r
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let T' : FramedTangleB a c :=
    { T.toTangleB with
      arcFrame := fun i t =>
        (1 - B (T.arc i t)) • T.arcFrame i t + B (T.arc i t) • C (T.arc i t)
      circleFrame := fun j t =>
        (1 - B (T.circle j t)) • T.circleFrame j t + B (T.circle j t) • C (T.circle j t)
      arcFrame_not_tangent := fun i t ht r => by
        have h := keyA i t ht 1 h1 r
        rwa [one_mul] at h
      arcFrame_zero := fun i => by
        rw [hend _ (T.arc_zero_mem i), sub_zero, one_smul, zero_smul, add_zero, T.arcFrame_zero]
      arcFrame_one := fun i => by
        rw [hend _ (T.arc_one_mem i), sub_zero, one_smul, zero_smul, add_zero, T.arcFrame_one]
      arcFrame_contDiff := fun i =>
        ((contDiff_const.sub (hB.comp (T.arc_contDiff i))).smul (T.arcFrame_contDiff i)).add
          ((hB.comp (T.arc_contDiff i)).smul (hC.comp (T.arc_contDiff i)))
      circleFrame_not_tangent := fun j t r => by
        have h := keyC j t 1 h1 r
        rwa [one_mul] at h
      circleFrame_periodic := fun j t => by
        show (1 - B (T.circle j (t + 1))) • T.circleFrame j (t + 1) +
          B (T.circle j (t + 1)) • C (T.circle j (t + 1)) = _
        rw [T.circle_periodic j t, T.circleFrame_periodic j t]
      circleFrame_contDiff := fun j =>
        ((contDiff_const.sub (hB.comp (T.circle_contDiff j))).smul
          (T.circleFrame_contDiff j)).add
          ((hB.comp (T.circle_contDiff j)).smul (hC.comp (T.circle_contDiff j))) }
  refine ⟨T', rfl, fun _ _ => rfl, fun _ _ => rfl,
    fixedEndIsotopic_of_segment rfl (fun i t ht s hs r => ?_) (fun j t s hs r => ?_)⟩
  · have e : T.arcFrame i t + s • (T'.arcFrame i t - T.arcFrame i t) =
        (1 - s * B (T.arc i t)) • T.arcFrame i t + (s * B (T.arc i t)) • C (T.arc i t) := by
      show T.arcFrame i t + s • ((1 - B (T.arc i t)) • T.arcFrame i t +
        B (T.arc i t) • C (T.arc i t) - T.arcFrame i t) = _
      module
    rw [e]
    exact keyA i t ht s hs r
  · have e : T.circleFrame j t + s • (T'.circleFrame j t - T.circleFrame j t) =
        (1 - s * B (T.circle j t)) • T.circleFrame j t +
          (s * B (T.circle j t)) • C (T.circle j t) := by
      show T.circleFrame j t + s • ((1 - B (T.circle j t)) • T.circleFrame j t +
        B (T.circle j t) • C (T.circle j t) - T.circleFrame j t) = _
      module
    rw [e]
    exact keyC j t s hs r

end FramedTangleB
