import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EdgeMap

/-!
# Two new times in one edge

A frame of a changed system may have, on one family, the old times and two new ones in one gap of
one circle. Then the edges away from that gap are kept and that edge is cut in three.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.IsInsertion`: this relation of two frames.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.IsInsertion.edgeStep_of_not_onEdge`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.IsInsertion.edgeStep_outer`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.IsInsertion.edgeStep_inner`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- The frame `F'` has on the family `a` the times of `F` and, on the circle `i`, the two times
`τ false` and `τ true`, less than a period apart, in the gap of the time `u`; the map `ι` of
darts respects the time, direction and side of the old darts. -/
structure IsInsertion (F : H.CurveFrame o) (F' : H'.CurveFrame o) (ι : H.Dart → H'.Dart)
    (a : Bool) (i : Fin m) (u : ℝ) (τ : Bool → ℝ) : Prop where
  dartAt : ∀ {i' t σ v d}, F.DartAt a i' t σ v d → F'.DartAt a i' t σ v (ι d)
  mem_times_iff : ∀ i' t, t ∈ F'.times a i' ↔
    t ∈ F.times a i' ∨ i' = i ∧ ∃ (r : Bool) (n : ℤ), t = τ r + n
  free : ∀ r, ∀ x ∈ uIcc u (τ r), x ∉ F.times a i
  abs_sub_lt : |τ true - τ false| < 1

namespace IsInsertion

variable {F : H.CurveFrame o} {F' : H'.CurveFrame o} {ι : H.Dart → H'.Dart} {a : Bool} {i : Fin m}
  {u : ℝ} {τ : Bool → ℝ}

variable [T2Space S]

/-- An edge which does not go through the gap is kept. -/
theorem edgeStep_of_not_onEdge (h : F.IsInsertion F' ι a i u τ) {d : H.Dart}
    (hd : ∀ w, ¬ F.OnEdge a i u w d) : F'.edgeStep a (ι d) = ι (F.edgeStep a d) := by
  obtain ⟨i', t, t', σ, v, hlt, hfree, hd₁, hd₂⟩ := joined_edgeStep (F := F) a d
  refine edgeStep_eq ⟨i', t, t', σ, v, hlt, fun x h1 h2 hx => ?_, h.dartAt hd₁, h.dartAt hd₂⟩
  rcases (h.mem_times_iff i' x).1 hx with hx | ⟨rfl, r, n, rfl⟩
  · exact hfree x h1 h2 hx
  · have hon : F.OnEdge a i' (τ r + n) v d :=
      ⟨hfree _ h1 h2, t, σ, h1, fun y hy1 hy2 => hfree y hy1 (by linarith), hd₁⟩
    have hon' := hon.add_int (-n)
    rw [Int.cast_neg, add_neg_cancel_right] at hon'
    exact hd v (hon'.congr (uIcc_comm u (τ r) ▸ h.free r))

/-- The old end of the cut edge is joined to the nearer new time. -/
theorem edgeStep_outer (h : F.IsInsertion F' ι a i u τ) {d : H.Dart} {t : ℝ} {σ w r : Bool}
    {D : H'.Dart} (hlt : 0 < sgn σ * (u - t)) (hfree : F.FreeBetween a i σ t u)
    (hd : F.DartAt a i t σ w d) (hr : 0 < sgn σ * (τ (!r) - τ r))
    (hD : F'.DartAt a i (τ r) (!σ) w D) : F'.edgeStep a (ι d) = D := by
  have ht := hd.mem_times
  have hs : sgn σ * sgn σ = 1 := sgn_mul_self σ
  have hgap : ∀ x ∈ F.times a i, ∀ r',
      ¬(sgn σ * u ≤ sgn σ * x ∧ sgn σ * x ≤ sgn σ * τ r') ∧
        ¬(sgn σ * τ r' ≤ sgn σ * x ∧ sgn σ * x ≤ sgn σ * u) := fun x hx r' => by
    refine ⟨fun hh => h.free r' x (mem_uIcc.2 ?_) hx, fun hh => h.free r' x (mem_uIcc.2 ?_) hx⟩ <;>
      cases σ <;> simp at hh <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
  have hτ : ∀ r', 0 < sgn σ * (τ r' - t) := fun r' => by
    by_contra! hle
    exact (hgap t ht r').2 ⟨by linarith, by linarith⟩
  refine edgeStep_eq ⟨i, t, τ r, σ, w, hτ r, fun x h1 h2 hx => ?_, h.dartAt hd, hD⟩
  rcases (h.mem_times_iff i x).1 hx with hx | ⟨-, r', n, rfl⟩
  · by_cases hxu : 0 < sgn σ * (u - x)
    · exact hfree x h1 hxu hx
    · exact (hgap x hx r).1 ⟨by linarith, by linarith⟩
  · have hmin : 0 ≤ sgn σ * (τ r' - τ r) := by
      cases r' <;> cases r <;> simp at hr ⊢ <;> linarith
    by_cases hn : sgn σ * (n : ℝ) ≤ -1
    · have ht' : t - n ∈ F.times a i := by
        rw [← F.times_add_int n, sub_add_cancel]
        exact ht
      have h1u : sgn σ * (u - t) ≤ 1 := by
        by_contra! h1u
        have hσ : t + sgn σ ∈ F.times a i := by
          have := (F.times_add_int (a := a) (i := i) (t := t) (if σ then 1 else -1)).2 ht
          cases σ <;> simpa using this
        refine hfree (t + sgn σ) ?_ ?_ hσ
        · rw [add_sub_cancel_left, hs]; exact one_pos
        · rw [mul_sub, mul_add, hs]; linarith
      exact (hgap _ ht' r').1 ⟨by linarith, by linarith⟩
    · have h2' : sgn σ * (n : ℝ) < 0 := by linarith
      have hlo : ((-1 : ℤ) : ℝ) < ((if σ then n else -n : ℤ) : ℝ) := by
        cases σ <;> simp at hn ⊢ <;> linarith
      have hhi : ((if σ then n else -n : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
        cases σ <;> simp at h2' ⊢ <;> linarith
      rw [Int.cast_lt] at hlo hhi
      omega

/-- Between the two new times there is an edge. -/
theorem edgeStep_inner (h : F.IsInsertion F' ι a i u τ) {σ w r : Bool} {D D' : H'.Dart}
    (hr : 0 < sgn σ * (τ (!r) - τ r)) (hD : F'.DartAt a i (τ r) σ w D)
    (hD' : F'.DartAt a i (τ (!r)) (!σ) w D') : F'.edgeStep a D = D' := by
  refine edgeStep_eq ⟨i, τ r, τ (!r), σ, w, hr, fun x h1 h2 hx => ?_, hD, hD'⟩
  have habs := abs_lt.1 h.abs_sub_lt
  rcases (h.mem_times_iff i x).1 hx with hx | ⟨-, r', n, rfl⟩
  · rcases le_total x u with hxu | hxu <;>
      cases σ <;> cases r <;> simp at hr h1 h2 <;>
      first
        | exact h.free false x (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)) hx
        | exact h.free false x (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)) hx
        | exact h.free true x (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)) hx
        | exact h.free true x (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)) hx
  · have key : -1 < (n : ℝ) ∧ (n : ℝ) < 1 ∧ (n : ℝ) ≠ 0 := by
      cases σ <;> cases r <;> cases r' <;>
        simp only [sgn_true, sgn_false, Bool.not_true, Bool.not_false, one_mul] at hr h1 h2 <;>
        refine ⟨?_, ?_, fun hn => ?_⟩ <;> linarith
    obtain ⟨h3, h4, h5⟩ := key
    refine h5 (Int.cast_eq_zero.2 ?_)
    have h3' : ((-1 : ℤ) : ℝ) < n := by push_cast; exact h3
    have h4' : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact h4
    rw [Int.cast_lt] at h3' h4'
    omega

end IsInsertion

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
