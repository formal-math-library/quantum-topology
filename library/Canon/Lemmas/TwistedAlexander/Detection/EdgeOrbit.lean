/-
Potentials on trees: every function on the directed edges of a tree is a coboundary.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Abel

/-!
# Potentials on a tree

Let `s` and `t` choose directions for the edges of a tree, each edge once.

* `SimpleGraph.IsTree.exists_edgePotential`: every function on the edges is the difference along
  them of a function on the vertices.
-/

universe u v

namespace SimpleGraph

variable {V : Type u} {E : Type v} {T : SimpleGraph V} {s t : E → V}

/-- In a tree with chosen directions of the edges every function on the edges is the difference
of a function on the vertices along them. -/
theorem IsTree.exists_edgePotential (hT : T.IsTree) (hst : ∀ e, T.Adj (s e) (t e))
    (hinj : ∀ e e', s e = s e' → t e = t e' → e = e')
    (hno : ∀ e e', s e = t e' → t e = s e' → False)
    {A : Type*} [AddCommGroup A] (F : E → A) : ∃ P : V → A, ∀ e, P (t e) - P (s e) = F e := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let w : T.Dart → A := fun d =>
    if h : ∃ e, s e = d.fst ∧ t e = d.snd then F h.choose
    else if h : ∃ e, s e = d.snd ∧ t e = d.fst then -F h.choose else 0
  have hw : ∀ e, w ⟨(s e, t e), hst e⟩ = F e ∧ w ⟨(t e, s e), (hst e).symm⟩ = -F e := by
    intro e
    constructor
    · have h : ∃ e', s e' = s e ∧ t e' = t e := ⟨e, rfl, rfl⟩
      simp only [w]
      rw [dif_pos h, hinj _ e h.choose_spec.1 h.choose_spec.2]
    · have h : ¬ ∃ e', s e' = t e ∧ t e' = s e := fun ⟨e', h1, h2⟩ => hno e' e h1 h2
      have h' : ∃ e', s e' = s e ∧ t e' = t e := ⟨e, rfl, rfl⟩
      simp only [w]
      rw [dif_neg h, dif_pos h', hinj _ e h'.choose_spec.1 h'.choose_spec.2]
  choose p hp hpu using fun x => hT.existsUnique_path r x
  let P : V → A := fun x => ((p x).darts.map w).sum
  refine ⟨P, fun e => ?_⟩
  by_cases hmem : t e ∈ (p (s e)).support
  · have hsplit : p (s e) = (p (t e)).concat (hst e).symm := by
      refine (hpu (s e) _ ?_).symm
      refine (hp (t e)).concat ?_ (hst e).symm
      intro hse
      exact hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (hp (s e)) (hp (t e))
        (hst e) hmem hse
    have h1 : P (s e) = P (t e) + -F e := by
      simp only [P, hsplit, Walk.darts_concat, List.concat_eq_append, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        (hw e).2]
    rw [h1]
    abel
  · have hsplit : p (t e) = (p (s e)).concat (hst e) :=
      (hpu (t e) _ ((hp (s e)).concat hmem (hst e))).symm
    have h1 : P (t e) = P (s e) + F e := by
      simp only [P, hsplit, Walk.darts_concat, List.concat_eq_append, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        (hw e).1]
    rw [h1, add_sub_cancel_left]

end SimpleGraph
