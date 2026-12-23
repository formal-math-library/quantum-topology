/-
Finitely many descending arcs in general position with respect to countably many curves and to
each other.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Avoid

/-!
# Finitely many descending arcs pushed off countably many curves and off each other

`RibbonGraphB.TailExists.exists_pushes`: given finitely many graphs over the height, each with a
function `φ j` of the height, and countably many differentiable curves, there are horizontal
vectors `v j`, as small as we please, such that the `j`-th graph pushed by `φ j • v j` misses
every curve at the heights where `φ j` does not vanish, and two pushed graphs do not meet at a
height where one of their two functions does not vanish.
-/

open Set MeasureTheory Filter Topology

namespace RibbonGraphB.TailExists

/-- The pushed graph is a differentiable curve. -/
theorem differentiable_pushedGraph {a : ℝ → ℝ × ℝ} (ha : Differentiable ℝ a) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (v : ℝ × ℝ) : Differentiable ℝ (pushedGraph a φ v) := by
  unfold pushedGraph
  exact ((differentiable_fst.comp ha).add (hφ.mul_const _)).prodMk
    (((differentiable_snd.comp ha).add (hφ.mul_const _)).prodMk differentiable_id)

/-- **Finitely many descending arcs in general position.** Let `a j`, for `j < n`, be
differentiable maps from heights to horizontal positions, `φ j` differentiable functions of the
height, and `γ i` countably many differentiable curves in space. There are horizontal vectors
`v j`, as small as we please, such that

* the graph of `a j` pushed by `φ j • v j` does not pass through `γ i s` if `φ j` does not
  vanish at the height of that point;
* for `j ≠ k` the pushed graphs of `a j` and `a k` do not meet at a height at which `φ j` or
  `φ k` does not vanish. -/
theorem exists_pushes (n : ℕ) : ∀ {ι : Type} [Countable ι] (a : Fin n → ℝ → ℝ × ℝ)
    (φ : Fin n → ℝ → ℝ) (_ : ∀ j, Differentiable ℝ (a j)) (_ : ∀ j, Differentiable ℝ (φ j))
    (γ : ι → ℝ → ℝ × ℝ × ℝ) (_ : ∀ i, Differentiable ℝ (γ i)) {ε : ℝ} (_ : 0 < ε),
    ∃ v : Fin n → ℝ × ℝ, (∀ j, ‖v j‖ < ε) ∧
      (∀ j i s, φ j (γ i s).2.2 ≠ 0 →
        pushedGraph (a j) (φ j) (v j) (γ i s).2.2 ≠ γ i s) ∧
      ∀ j k, j ≠ k → ∀ t, φ j t ≠ 0 ∨ φ k t ≠ 0 →
        pushedGraph (a j) (φ j) (v j) t ≠ pushedGraph (a k) (φ k) (v k) t := by
  induction n with
  | zero =>
    intro ι _ a φ _ _ γ _ ε _
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ n ih =>
    intro ι _ a φ ha hφ γ hγ ε hε
    -- The first `n` arcs avoid the curves and the graph of the last map.
    let γ' : ι ⊕ Unit → ℝ → ℝ × ℝ × ℝ :=
      Sum.elim γ fun _ => pushedGraph (a (Fin.last n)) (φ (Fin.last n)) 0
    have hγ' : ∀ i, Differentiable ℝ (γ' i) := by
      rintro (i | _)
      · exact hγ i
      · exact differentiable_pushedGraph (ha _) (hφ _) 0
    obtain ⟨v, hv, hv1, hv2⟩ := ih (fun j => a j.castSucc) (fun j => φ j.castSucc)
      (fun j => ha _) (fun j => hφ _) γ' hγ' hε
    -- The last arc avoids the curves and the first `n` pushed arcs.
    let γ'' : ι ⊕ Fin n → ℝ → ℝ × ℝ × ℝ :=
      Sum.elim γ fun j => pushedGraph (a j.castSucc) (φ j.castSucc) (v j)
    have hγ'' : ∀ i, Differentiable ℝ (γ'' i) := by
      rintro (i | j)
      · exact hγ i
      · exact differentiable_pushedGraph (ha _) (hφ _) _
    obtain ⟨w, hw, hw1⟩ := exists_norm_lt_forall_pushedGraph_ne hγ'' (ha (Fin.last n))
      (hφ (Fin.last n)) hε
    -- A pushed arc among the first `n` and the last pushed arc do not meet.
    have hmeet : ∀ (j : Fin n) (t : ℝ), φ j.castSucc t ≠ 0 ∨ φ (Fin.last n) t ≠ 0 →
        pushedGraph (a j.castSucc) (φ j.castSucc) (v j) t ≠
          pushedGraph (a (Fin.last n)) (φ (Fin.last n)) w t := by
      intro j t ht heq
      by_cases hlast : φ (Fin.last n) t = 0
      · have hj : φ j.castSucc t ≠ 0 := ht.resolve_right (not_not.mpr hlast)
        have h := hv1 j (Sum.inr ()) t
        simp only [γ', Sum.elim_inr, pushedGraph_height] at h
        refine h hj ?_
        rw [heq, pushedGraph_of_eq_zero _ _ hlast, pushedGraph_of_eq_zero _ _ hlast]
      · have h := hw1 (Sum.inr j) t
        simp only [γ'', Sum.elim_inr, pushedGraph_height] at h
        exact h hlast heq.symm
    refine ⟨Fin.snoc v w, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hw
      · simpa using hv j
    · intro j i s hs
      revert hs
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hs
        have h := hw1 (Sum.inl i) s
        simp only [γ'', Sum.elim_inl] at h
        simpa using h hs
      · intro hs
        have h := hv1 j (Sum.inl i) s
        simp only [γ', Sum.elim_inl] at h
        simpa using h hs
    · intro j k hjk t ht
      revert hjk ht
      refine Fin.lastCases ?_ (fun j => ?_) j
      · refine Fin.lastCases ?_ (fun k => ?_) k
        · intro hjk
          exact absurd rfl hjk
        · intro _ ht
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hmeet k t ht.symm).symm
      · refine Fin.lastCases ?_ (fun k => ?_) k
        · intro _ ht
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hmeet j t ht
        · intro hjk ht
          simp only [Fin.snoc_castSucc]
          exact hv2 j k (fun h => hjk (congrArg Fin.castSucc h)) t ht

end RibbonGraphB.TailExists
