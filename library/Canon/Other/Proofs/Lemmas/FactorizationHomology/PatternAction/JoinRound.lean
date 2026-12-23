import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.LeftDiscs

/-!
# The marked disc beside round discs left of what is pushed

Round discs in the half plane which lie left of all places of the pattern are not moved by the push,
and with the marked disc in front they are again round discs in the half plane.

## Main definitions

* `Canon.GluingPattern.IsLeftRound`: round discs in the half plane left of all places.

## Main results

* `Canon.GluingPattern.IsLeftRound.join`: with the marked disc they stay round in the half plane.
* `Canon.GluingPattern.exists_isLeftRound`: there are such discs of each number.
-/

open Complex Metric

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- Round discs in the half plane over intervals left of all places. -/
structure IsLeftRound (e : DiscEmbeddings P.orientation r) (a : Fin r → ℝ) : Prop where
  /-- They are round in the half plane. -/
  isHalfPlaneRound : P.IsHalfPlaneRound e a
  /-- Their intervals are left of all places. -/
  re_add_le : ∀ i, (P.position (e.centres i)).re + a i ≤ 4 * n

variable {P}

namespace IsLeftRound

variable {e : DiscEmbeddings P.orientation r} {a : Fin r → ℝ} (h : P.IsLeftRound e a)

include h

theorem re_le (i : Fin r) : (P.position (e.centres i)).re ≤ 4 * n :=
  le_trans (le_add_of_nonneg_right (h.isHalfPlaneRound.pos i).le) (h.re_add_le i)

theorem isLeftUpright : P.IsLeftUpright e :=
  h.isHalfPlaneRound.isLeftUpright h.re_le

theorem re_position_le (i : Fin r) (z : PlaneDisc) : (P.position (e.1 (i, z))).re ≤ 4 * n := by
  rw [h.isHalfPlaneRound.position_apply, add_re, re_ofReal_mul]
  have h₁ : (z : ℂ).re ≤ 1 := (re_le_norm _).trans (mem_ball_zero_iff.1 z.2).le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (h.isHalfPlaneRound.pos i).le
  linarith [h.re_add_le i]

/-- The push does not move them. -/
theorem pushStage_eq (t : unitInterval) : P.markedPush.pushStage t e = e :=
  DiscEmbeddings.ext fun i z =>
    P.injective_position (P.position_push_of_le t (h.re_position_le i z))

/-- With the marked disc in front they are round discs in the half plane. -/
theorem join : P.IsHalfPlaneRound (P.markedPush.join r e) (Fin.cons (1 / 2) a) := by
  have h₁ := h.isHalfPlaneRound
  have h0 : ∀ z, (P.markedPush.join r e).1 (0, z) = P.markedPush.disc.1 (0, z) := fun _ => rfl
  have hs : ∀ (i : Fin r) z, (P.markedPush.join r e).1 (i.succ, z) = e.1 (i, z) := fun i z =>
    congrArg (fun f : DiscEmbeddings P.orientation r => f.1 (i, z)) (h.pushStage_eq 1)
  have c0 : P.position ((P.markedPush.join r e).centres 0) = 4 * n + 3 + Complex.I := by
    show P.position ((P.markedPush.join r e).1 (0, planeDiscCentre)) = _
    rw [h0, P.position_markedDisc]
    simp [planeDiscCentre]
  have cs : ∀ i : Fin r, (P.markedPush.join r e).centres i.succ = e.centres i := fun i => hs i _
  refine ⟨fun i z => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · induction i using Fin.cases with
    | zero =>
      show P.develop ((P.markedPush.join r e).1 (0, z)) =
        P.develop ((P.markedPush.join r e).1 (0, planeDiscCentre)) + _
      rw [h0, h0, P.develop_markedDisc, P.develop_markedDisc]
      simp [planeDiscCentre]
    | succ i => simpa only [hs, cs, Fin.cons_succ] using h₁.isRound i z
  · induction i using Fin.cases with
    | zero => norm_num
    | succ i => simpa using h₁.pos i
  · induction i using Fin.cases with
    | zero =>
      rw [c0]
      norm_num
    | succ i => simpa only [cs, Fin.cons_succ] using h₁.le_im i
  · have far : ∀ i : Fin r, (1 / 2 : ℝ) + a i ≤
        |(P.position ((P.markedPush.join r e).centres 0)).re - (P.position (e.centres i)).re| :=
      fun i => by
        rw [c0]
        refine le_trans ?_ (le_abs_self _)
        simp
        linarith [h.re_add_le i]
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [cs] using far j
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [cs, Fin.cons_succ, Fin.cons_zero, add_comm, abs_sub_comm]
        exact far i
      | succ j =>
        simpa [cs] using h₁.separated i j fun h' => hij (h' ▸ rfl)

/-- Renumbered discs. -/
theorem relabel (τ : Equiv.Perm (Fin r)) :
    P.IsLeftRound ((DiscConfiguration.relabel τ).precomp e) (a ∘ τ) :=
  ⟨h.isHalfPlaneRound.relabel τ, fun i => by
    rw [h.isHalfPlaneRound.position_centres_precomp]
    simpa [DiscConfiguration.relabel] using h.re_add_le (τ i)⟩

omit h in
/-- The halves of the first disc and the other discs. -/
theorem pair {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsLeftRound e a) :
    P.IsLeftRound ((DiscConfiguration.pair r).precomp e)
      (fun j => a ((DiscConfiguration.pair r).target j) *
        (Fin.cons (1 / 2) (Fin.cons (1 / 2) 1) : Fin (r + 2) → ℝ) j) := by
  refine ⟨h.isHalfPlaneRound.pair, Fin.cases ?_ (Fin.cases ?_ fun i => ?_)⟩ <;>
    rw [h.isHalfPlaneRound.position_centres_precomp] <;>
    simp [DiscConfiguration.pair]
  · linarith [h.re_add_le 0, h.isHalfPlaneRound.pos 0]
  · linarith [h.re_add_le 0]
  · exact h.re_add_le i.succ

omit h in
/-- All discs but the first. -/
theorem drop {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsLeftRound e a) :
    P.IsLeftRound ((DiscConfiguration.drop r).precomp e) (a ∘ Fin.succ) :=
  ⟨h.isHalfPlaneRound.drop, fun i => by
    rw [h.isHalfPlaneRound.position_centres_precomp]
    simpa [DiscConfiguration.drop] using h.re_add_le i.succ⟩

end IsLeftRound

variable (P)

/-- There are round discs left of all places of each number. -/
theorem exists_isLeftRound (r : ℕ) :
    ∃ (e : DiscEmbeddings P.orientation r) (a : Fin r → ℝ), P.IsLeftRound e a := by
  obtain ⟨e, a, h, hp⟩ := P.exists_isHalfPlaneRound_left r
  refine ⟨e, a, h, fun i => ?_⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast i.2
  have ha := h.le_im i
  rw [hp] at ha ⊢
  simp at ha ⊢
  linarith [n.cast_nonneg (α := ℝ)]

end Canon.GluingPattern

end
