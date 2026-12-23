/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Models.FurtherTheorems.TangleMovie.BallCobordism
import Canon.Models.FurtherTheorems.TangleMovie.Ends

/-!
# The arcs of two tangles joined by a cobordism

Two tangles joined by a cobordism have the same oriented end points, so their arcs are in bijection
by starting points, and also by end points.

## Main results

* `FurtherTheorems.TangleMovieBall.exists_endsAgree`: the two bijections.
-/

open Set FurtherTheorems.TangleMovie
open FurtherTheorems.TangleCobordism (EndsAgree)

namespace FurtherTheorems.TangleMovieBall

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'}

/-- Where an arc of one of two tangles joined by a cobordism starts, one of the other starts, and
where it ends, one of the other ends. -/
theorem exists_endsAgree (S : TangleMovie.TangleCobordism T₀ T₁) :
    ∃ a b : Fin k' ≃ Fin k, EndsAgree T₀ T₁ a b := by
  have key : ∀ c : Bool, ∃ a : Fin k' ≃ Fin k,
      ∀ i, T₁.endPoint (i, c) = T₀.endPoint (a i, c) := by
    intro c
    have hc : (if c then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by split <;> simp
    have hinj : ∀ {m n} (T : TangleB m n) {i j}, T.endPoint (i, c) = T.endPoint (j, c) → i = j :=
      fun {_ _} T {i j} h => (T.arc_injective i j _ hc _ hc h).1
    choose f hf using fun i => (S.exists_endPoint_eq_iff c (T₁.endPoint (i, c))).2 ⟨i, rfl⟩
    refine ⟨Equiv.ofBijective f ⟨fun i j h => hinj T₁ ?_, fun i => ?_⟩, fun i => (hf i).symm⟩
    · rw [← hf, ← hf, h]
    · obtain ⟨j, hj⟩ := (S.exists_endPoint_eq_iff c _).1 ⟨i, rfl⟩
      exact ⟨j, hinj T₀ ((hf j).trans hj)⟩
  obtain ⟨a, ha⟩ := key false
  obtain ⟨b, hb⟩ := key true
  exact ⟨a, b, (straight_top S).2.1, ha, hb⟩

end FurtherTheorems.TangleMovieBall
