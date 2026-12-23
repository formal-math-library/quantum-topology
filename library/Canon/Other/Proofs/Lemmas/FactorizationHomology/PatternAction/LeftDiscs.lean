import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.JoinUpright
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneDiscs

/-!
# Discs left of the marked interval

Round discs in the upper half plane are upright, and there are such discs of every number left of
all places of the pattern, in the order of their indices.

## Main results

* `Canon.GluingPattern.IsHalfPlaneRound.isUpright`
* `Canon.GluingPattern.exists_isHalfPlaneRound_left`: such discs.
-/

open Complex Metric

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} {P : GluingPattern n} {r : ℕ}

/-- Round discs in the upper half plane are upright. -/
theorem IsHalfPlaneRound.isUpright {e : DiscEmbeddings P.orientation r} {a : Fin r → ℝ}
    (h : P.IsHalfPlaneRound e a) : P.IsUpright e := fun i z _ hz => by
  rw [P.develop_eq_position (h.im_centres_pos i), P.develop_eq_position
    (by rw [h.position_apply]; exact h.im_add_mul_pos i (mem_ball_zero_iff.1 z.2)),
    h.position_apply]
  simpa using mul_pos (h.pos i) hz

/-- Round discs in the half plane left of all places. -/
theorem IsHalfPlaneRound.isLeftUpright {e : DiscEmbeddings P.orientation r} {a : Fin r → ℝ}
    (h : P.IsHalfPlaneRound e a) (hre : ∀ i, (P.position (e.centres i)).re ≤ 4 * n) :
    P.IsLeftUpright e :=
  ⟨h.isUpright, hre, h.im_centres_pos⟩

variable (P)

/-- There are round discs in the half plane left of all places, in the order of their indices. -/
theorem exists_isHalfPlaneRound_left (r : ℕ) :
    ∃ (e : DiscEmbeddings P.orientation r) (a : Fin r → ℝ), P.IsHalfPlaneRound e a ∧
      ∀ i, P.position (e.centres i) = ((i : ℕ) : ℂ) - (r : ℂ) + Complex.I := by
  let c : P.PointFamily r := ⟨fun i => (P.unfold (((i : ℕ) : ℂ) - (r : ℂ) + Complex.I), 1),
    fun i j h => by
      have := congrArg P.position h
      simp only at this
      rw [P.position_unfold_of_im_pos (by simp), P.position_unfold_of_im_pos (by simp)] at this
      exact Fin.ext (by exact_mod_cast sub_left_injective (add_right_cancel this)),
    fun _ => one_ne_zero⟩
  have hp : ∀ i, P.position (c.point i) = ((i : ℕ) : ℂ) - (r : ℂ) + Complex.I := fun i =>
    P.position_unfold_of_im_pos (by simp)
  set ρ : ℝ := min (P.room c) (1 / 4)
  have hρ : 0 < ρ := lt_min (P.isRoom_room c).pos (by norm_num)
  have hρ' : ρ ≤ 1 / 4 := min_le_right _ _
  let q : P.SheetDiscs c := ⟨fun i => (P.develop (c.point i), (ρ : ℂ)), fun i =>
    ⟨ofReal_ne_zero.2 hρ.ne', by
      rw [dist_self, zero_add, norm_real, Real.norm_of_nonneg hρ.le]
      exact min_le_left _ _⟩⟩
  have hc : ∀ i, P.position ((P.roundFamily c q).centres i) =
      ((i : ℕ) : ℂ) - (r : ℂ) + Complex.I :=
    fun i => by rw [centres_roundFamily, P.developChart_symm_develop c i, hp]
  refine ⟨P.roundFamily c q, fun _ => ρ, ⟨P.isRound_roundFamily c q, fun _ => hρ, fun i => ?_,
    fun i j hij => ?_⟩, hc⟩
  · rw [hc]
    simp
    linarith
  · rw [hc, hc]
    simp only [add_re, sub_re, natCast_re, I_re, add_zero]
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : (i : ℕ) ≠ j) with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        exact le_abs.2 (.inr (by linarith))
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        exact le_abs.2 (.inl (by linarith))
    rw [sub_sub_sub_cancel_right]
    linarith

/-- There are upright discs left of all places of every number. -/
theorem exists_isLeftUpright (r : ℕ) :
    ∃ e : DiscEmbeddings P.orientation r, P.IsLeftUpright e := by
  obtain ⟨e, a, h, hp⟩ := P.exists_isHalfPlaneRound_left r
  refine ⟨e, h.isLeftUpright fun i => ?_⟩
  have : ((i : ℕ) : ℝ) < r := by exact_mod_cast i.2
  rw [hp]
  simp
  linarith [n.cast_nonneg (α := ℝ)]

end Canon.GluingPattern

end
