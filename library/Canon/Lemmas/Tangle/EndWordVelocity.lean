/-
The words of signs of a tangle are those of its tangent vectors.
-/
import Canon.Lemmas.Tangle.ProductWords

/-!
# The words of a tangle, read from the tangent vectors

When no arc of a tangle is horizontal at its ends, the sign of an end point is `+` exactly if the
tangent vector there points downwards.

* `TangleB.exists_topWord_eq_map_velocity`
* `TangleB.exists_botWord_eq_map_velocity`
-/

namespace TangleB

variable {a c : ℕ}

/-- **The word on the top line is that of the tangent vectors**, if no arc is horizontal at an end:
the end points on the top face, from left to right, have the sign `+` where the velocity points
downwards and `-` where it points upwards. -/
theorem exists_topWord_eq_map_velocity (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ l : List (Fin a × Bool), (∀ e, e ∈ l ↔ (T.endPoint e).2.2 = T.height) ∧
      l.Pairwise (fun e e' => (T.endPoint e).1 < (T.endPoint e').1) ∧
      T.topWord = l.map fun e => decide ((deriv (T.arc e.1) (if e.2 then 1 else 0)).2.2 < 0) := by
  obtain ⟨l, hmem, hs⟩ := T.exists_list_faceWord true
  have hl : ∀ e, e ∈ l ↔ T.IsTopEnd e := fun e => by simpa using hmem e
  refine ⟨l, hl, hs, (T.faceWord_eq_map true hmem hs).trans (List.map_congr_left fun e he => ?_)⟩
  have he' := (hl e).1 he
  obtain ⟨i, b⟩ := e
  cases b
  · have h := (T.deriv_arc_snd_snd_of_top i).1 he'
    simp [endSign, he', h.lt_of_ne (ht i).1]
  · have h := (T.deriv_arc_snd_snd_of_top i).2 he'
    simp [endSign, he', h]

/-- **The word on the bottom line is that of the tangent vectors**, if no arc is horizontal at an
end: the end points on the bottom face, from left to right, have the sign `+` where the velocity
points downwards and `-` where it points upwards. -/
theorem exists_botWord_eq_map_velocity (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ l : List (Fin a × Bool), (∀ e, e ∈ l ↔ (T.endPoint e).2.2 = 0) ∧
      l.Pairwise (fun e e' => (T.endPoint e).1 < (T.endPoint e').1) ∧
      T.botWord = l.map fun e => decide ((deriv (T.arc e.1) (if e.2 then 1 else 0)).2.2 < 0) := by
  obtain ⟨l, hmem, hs⟩ := T.exists_list_faceWord false
  have hl : ∀ e, e ∈ l ↔ ¬ T.IsTopEnd e := fun e => by simpa using hmem e
  have hl' : ∀ e, e ∈ l ↔ (T.endPoint e).2.2 = 0 := fun e => (hl e).trans (T.not_isTopEnd_iff e)
  refine ⟨l, hl', hs, (T.faceWord_eq_map false hmem hs).trans (List.map_congr_left fun e he => ?_)⟩
  have he' := (hl' e).1 he
  obtain ⟨i, b⟩ := e
  cases b
  · have h := (T.deriv_arc_snd_snd_of_bot i).1 he'
    simp [endSign, (hl _).1 he, h]
  · have h := (T.deriv_arc_snd_snd_of_bot i).2 he'
    simp [endSign, (hl _).1 he, h.lt_of_ne (ht i).2]

end TangleB
