import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.JoinShadow
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegCrossings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Place

/-!
# Where the shadows of different pieces of the picture meet

In the vertical projection a turned block meets a leg only on that block's own straight leg and
misses the other blocks.

## Main results

* `Canon.ChainMail.coreShadow_eq_legShadow`, `Canon.ChainMail.coreShadow_fst_ne`.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Turned blocks of different places are apart in projection. -/
theorem coreShadow_fst_ne {a b : ℕ} (h : a ≠ b) {q q' : E3} (hq : |q 0| + |q 1| ≤ 3)
    (hq' : |q' 0| + |q' 1| ≤ 3) :
    16 * (4 * (a : ℝ) + 3 / 2) + upturn q 0 ≠ 16 * (4 * (b : ℝ) + 3 / 2) + upturn q' 0 := by
  intro e
  have := abs_le.1 (upturn_bounds hq).1
  have := abs_le.1 (upturn_bounds hq').1
  rcases lt_or_gt_of_ne h with c | c
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast c
    linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast c
    linarith

variable {β : Type*} [DecidableEq β] {L L' : List β}

/-- **A turned block meets a leg in projection only on its own straight leg.** -/
theorem coreShadow_eq_legShadow {x : β} {n : ℕ} {q : E3} (hq : |q 0| + |q 1| ≤ 3) {h u : ℝ}
    (hu : |u| ≤ 1 / 8) (h0 : legHeight (holeOf L x) 1 u ≤ h)
    (e₀ : 16 * (4 * (n : ℝ) + 3 / 2) + upturn q 0 = legShadow L L' x u h)
    (e₁ : upturn q 1 = h) :
    L.idxOf x / 4 = n ∧ ∃ s, 1 ≤ s ∧ q 0 = axisPoint (holeOf L x) s u (q 2) 0 ∧
      q 1 = axisPoint (holeOf L x) s u (q 2) 1 := by
  obtain ⟨b0, b1⟩ := upturn_bounds hq
  have hh : h ≤ 12 := e₁ ▸ b1
  have hblock : L.idxOf x / 4 = n := by
    have hslope : |legSlope (holeOf L x) * h| ≤ 6 := by
      rw [abs_mul]
      have : |legSlope (holeOf L x)| ≤ 1 / 2 := by
        generalize holeOf L x = k
        fin_cases k <;> norm_num [legSlope]
      nlinarith [abs_of_nonneg (show 0 ≤ h by linarith [(legHeight_one_mem (holeOf L x) hu).1]),
        abs_nonneg (legSlope (holeOf L x))]
    have ex := e₀
    rw [legShadow, (legCentre_eq_slanted (L' := L') x (show h ≤ 17 by linarith)).1, blockMiddle]
      at ex
    have := abs_le.1 b0
    have := abs_le.1 hslope
    have := abs_le.1 (abs_legScale_mul_le (L := L) x h hu)
    rcases lt_trichotomy (L.idxOf x / 4) n with c | c | c
    · have : ((L.idxOf x / 4 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast c
      linarith
    · exact c
    · have : (n : ℝ) + 1 ≤ (L.idxOf x / 4 : ℕ) := by exact_mod_cast c
      linarith
  obtain ⟨s, hs, e⟩ := exists_axis_of_legPoint (L' := L') x hu h0 (by linarith)
    (legLift L L' x h + q 2)
  refine ⟨hblock, s, hs, ?_⟩
  have key : upturn q = upturn (axisPoint (holeOf L x) s u (q 2)) := by
    have hb : blockMiddle L x = 16 * (4 * (n : ℝ) + 3 / 2) := by rw [blockMiddle, hblock]
    have a₀ := congrArg (fun p : E3 => p 0) e
    have a₁ := congrArg (fun p : E3 => p 1) e
    simp [legPoint, hb] at a₀ a₁
    rw [legShadow] at e₀
    have c₀ : upturn q 0 = upturn (axisPoint (holeOf L x) s u (q 2)) 0 := by
      simp [upturn, axisPoint] at a₀ e₀ ⊢
      linarith
    have c₁ : upturn q 1 = upturn (axisPoint (holeOf L x) s u (q 2)) 1 := by
      simp [upturn, axisPoint] at a₁ e₁ ⊢
      linarith
    ext i
    fin_cases i
    · exact c₀
    · exact c₁
    · simp [upturn, axisPoint]
  have := upturn_injective key
  exact ⟨congrArg (fun p : E3 => p 0) this, congrArg (fun p : E3 => p 1) this⟩

end Canon.ChainMail

end
