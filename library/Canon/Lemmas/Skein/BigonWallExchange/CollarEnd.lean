/-
The collar at the time `1` of an arc of a germ of the bigon, near an end, in closed form.
-/
import Canon.Lemmas.Skein.BigonCollarGerm
import Canon.Lemmas.Skein.BigonCollarReverse
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# The collar of an arc near an end

The collar at the time `1` of an arc of a germ of a tangle of the thickened strip
(`Skein.Bigon.collarArc`) is, at the distance `τ ≤ 3/4` from an end, the arc at the distance
`collarParam δ 1 τ` from this end, shifted towards the wall of the end by `collarShift τ` and
squeezed: `Skein.Bigon.coords_collarArc_one_fromEnd`.  Up to the distance `1/8` this is the
straight leg through the end point, from the distance `1/4` on the squeeze of the arc.
-/

open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

/-- **The collar at the time `1` near an end.**  At the distance `τ ≤ 3/4` from the end `e` of
an arc, the collar is the point of the arc at the distance `collarParam δ 1 τ` from this end,
shifted by `collarShift τ` towards the wall of the end and squeezed. -/
theorem coords_collarArc_one_fromEnd (δ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : Bool)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4)) (s : ℝ) :
    coords (collarArc δ 1 a (fromEnd e τ, s)) =
      ((((a (fromEnd e (collarParam δ 1 τ), s)).1.1 : ℝ) -
          collarShift τ * (1 - 2 * ((a (endParam e, 0)).1.1 : ℝ)) + 1) / 3,
        (a (fromEnd e (collarParam δ 1 τ), s)).1.2,
        (a (fromEnd e (collarParam δ 1 τ), s)).2) := by
  have hϑ : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h0 : collarShift (1 - τ) = 0 := collarShift_of_ge (by linarith [hτ.2])
  have hz : ∀ x : ℝ, x • ((0 : ℝ), (0 : ℝ)) = 0 := fun x => smul_zero x
  have hϑ' : Real.smoothTransition (2 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  cases e
  · rw [fromEnd_false, fromEnd_false,
      coords_collarArc δ 1 a ⟨hτ.1, by linarith [hτ.2]⟩ s, hϑ]
    simp only [squeezeMap, squeeze_one, collarPre, collarSlide, h0, zero_mul, add_zero, coords,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, hz,
      sub_zero, hϑ', one_mul, endParam, cond_false]
  · rw [fromEnd_true, fromEnd_true,
      coords_collarArc δ 1 a ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ s, hϑ]
    simp only [squeezeMap, squeeze_one, collarPre, collarSlide, collarParam_one_sub,
      sub_sub_cancel, h0, zero_mul, zero_add, coords, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, hz, sub_zero, hϑ', one_mul,
      endParam, cond_true]

end Bigon

end Skein
