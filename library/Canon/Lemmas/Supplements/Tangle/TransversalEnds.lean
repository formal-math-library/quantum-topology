/-
Tangles that meet the faces of their boxes transversally.
-/
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Transversal ends

The arcs of a tangle meet the bottom and the top face of its box transversally if and only if no
directed end is horizontal.  So transversality depends only on the oriented image of the tangle, and
it is kept if components are reversed.  Tangles with vertical ends have it, in particular the
elementary tangles.

## Main results

* `Supplements.transversalEnds_iff`: transversality in terms of the directed ends.
* `Supplements.transversalEnds_reverse`: reversed components.
* `Supplements.transversalEnds_of_isUpright`,
  `Supplements.transversalEnds_of_hasVerticalEnds`: vertical ends.
-/

open Set TangleB

namespace Supplements

variable {a c : ℕ}

/-- A tangle is transversal to the faces of its box when its directed ends are not horizontal. -/
theorem transversalEnds_iff {T : TangleB a c} :
    (∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) ↔
      ∀ q ∈ T.botRays ∪ T.topRays, q.2.2.2 ≠ 0 := by
  constructor
  · intro h q hq
    obtain ⟨z, hz, hq⟩ : ∃ z, (z = 0 ∨ z = T.height) ∧ ((q.1, 0, z), q.2) ∈ T.orientedCarrier :=
      hq.elim (fun hq => ⟨0, .inl rfl, hq⟩) fun hq => ⟨_, .inr rfl, hq⟩
    have hbox : (q.1, 0, z) ∉ openBox T.width T.height := fun hb => by
      rcases hz with rfl | rfl
      · exact lt_irrefl _ hb.2.2.2.2.1
      · exact lt_irrefl _ hb.2.2.2.2.2
    rcases hq with ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rw [e₂]
      refine mul_ne_zero hk.ne' ?_
      rcases ht.1.eq_or_lt with rfl | h₀
      · exact (h i).1
      · rcases ht.2.eq_or_lt with rfl | h₁
        · exact (h i).2
        · exact absurd (e₁ ▸ T.arc_mem_openBox i t ⟨h₀, h₁⟩) hbox
    · exact absurd ((Prod.mk.inj e).1 ▸ T.circle_mem_openBox j t) hbox
  · intro h i
    have key : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ endLines T.width T.height →
        (deriv (T.arc i) t).2.2 ≠ 0 := by
      intro t ht hp
      have hq : (((T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2), deriv (T.arc i) t) ∈
        T.orientedCarrier := .inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩
      rw [hp.2.2.1] at hq
      refine h ((T.arc i t).1, deriv (T.arc i) t) ?_
      rcases hp.2.2.2 with hz | hz <;> rw [hz] at hq
      exacts [.inl hq, .inr hq]
    exact ⟨key 0 ⟨le_rfl, zero_le_one⟩ (T.arc_zero_mem i),
      key 1 ⟨zero_le_one, le_rfl⟩ (T.arc_one_mem i)⟩

/-- A tangle whose components are reversed stays transversal to the faces. -/
theorem transversalEnds_reverse {T : TangleB a c}
    (h : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) (s : Fin a → Bool)
    (r : Fin c → Bool) (i : Fin a) :
    (deriv ((T.reverse s r).arc i) 0).2.2 ≠ 0 ∧ (deriv ((T.reverse s r).arc i) 1).2.2 ≠ 0 := by
  have hd : ∀ t, deriv ((T.reverse s r).arc i) t = _ :=
    deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp))
  rw [hd, hd]
  obtain ⟨h₀, h₁⟩ := h i
  cases s i <;> simp [revParam, h₀, h₁]

/-- A tangle whose arcs are vertical at their end points is transversal to the faces. -/
theorem transversalEnds_of_isUpright {T : TangleB a c} {b₀ b₁ : Fin a → Bool}
    (h : ∀ i, Curve.IsUpright (T.arc i) (b₀ i) (b₁ i)) (i : Fin a) :
    (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := by
  have hb : ∀ b, (Curve.letterVec b).2.2 ≠ 0 := fun b => by cases b <;> simp [Curve.letterVec]
  rw [(h i).deriv_zero, (h i).deriv_one]
  exact ⟨hb _, hb _⟩

/-- A tangle with vertical ends is transversal to the faces. -/
theorem transversalEnds_of_hasVerticalEnds {T : TangleB a c} (h : T.HasVerticalEnds) (i : Fin a) :
    (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := by
  obtain ⟨ε, hε, h⟩ := h i
  obtain ⟨h₁, h₂⟩ := h 0 (.inl ⟨le_rfl, hε.le⟩)
  obtain ⟨h₃, h₄⟩ := h 1 (.inr ⟨by linarith, le_rfl⟩)
  exact ⟨fun h₀ => T.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩ (Prod.ext h₁ (Prod.ext h₂ h₀)),
    fun h₀ => T.arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩ (Prod.ext h₃ (Prod.ext h₄ h₀))⟩

end Supplements
