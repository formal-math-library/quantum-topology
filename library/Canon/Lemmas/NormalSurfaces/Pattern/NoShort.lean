/-
States without short gaps.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.Pattern.Gaps

/-!
# States without short gaps

No step starts at a state exactly when the state is closed and open, so that each component of
either side meets every edge of every tetrahedron in one interval.

## Main results

* `NormalSurfaces.State.exists_isShort_of_not_isClosed`: a state that is not closed has a short
  gap on one side.
* `NormalSurfaces.State.forall_not_step_iff`: no step starts exactly at closed open states.
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- A state that is not closed has a short gap, or its other side has one. -/
theorem exists_isShort_of_not_isClosed (h : ¬ Q.IsClosed) :
    ∃ t p r, Q.IsShort t p r ∨ Q.dual.IsShort t p r := by
  obtain ⟨t, a, b, p, r, hab, h0, hlt, hcase⟩ := exists_short_of_not_isClosed h
  have hin : ∀ q, Point.StrictBetween p q r →
      (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧ p.1 b < q.1 b ∧ q.1 b < r.1 b := by
    rintro q ⟨u, v, huv, h0', h1, h2⟩
    have hp := Point.weight_add hab fun c hca hcb => (h0 c hca hcb).1
    have hr := Point.weight_add hab fun c hca hcb => (h0 c hca hcb).2
    have hp' := Point.weight_add huv fun c hca hcb => (h0' c hca hcb).1
    have hq' := Point.weight_add huv fun c hca hcb => (h0' c hca hcb).2.1
    have hr' := Point.weight_add huv fun c hca hcb => (h0' c hca hcb).2.2
    have hu : p.1 u ≠ 0 ∧ r.1 v ≠ 0 := ⟨by omega, by omega⟩
    have hcu : u = a ∨ u = b := by
      by_contra hn
      rw [not_or] at hn
      exact hu.1 (h0 u hn.1 hn.2).1
    have hcv : v = a ∨ v = b := by
      by_contra hn
      rw [not_or] at hn
      exact hu.2 (h0 v hn.1 hn.2).2
    rcases hcu with rfl | rfl <;> rcases hcv with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨fun c hca hcb => (h0' c hca hcb).2.1, h1, h2⟩
    · exact ⟨fun c hca hcb => (h0' c hcb hca).2.1, by omega, by omega⟩
    · exact absurd rfl huv
  have hex : ∃ q, Point.StrictBetween p q r := by
    obtain ⟨x, -, hx0, hxb⟩ := Point.exists_adj_of_lt hab (fun c hca hcb => (h0 c hca hcb).1)
      (by have := r.le_succ b; omega)
    exact ⟨x, a, b, hab, fun c hca hcb => ⟨(h0 c hca hcb).1, hx0 c hca hcb, (h0 c hca hcb).2⟩,
      by omega, by omega⟩
  rcases hcase with ⟨hc, hgap⟩ | ⟨hc, hgap⟩
  · exact ⟨t, p, r, Or.inl ⟨⟨hc.1, hc.2.1, hex,
      fun q hq => hgap q (hin q hq).1 (hin q hq).2.1 (hin q hq).2.2⟩, hc⟩⟩
  · exact ⟨t, p, r, Or.inr ⟨⟨hc.1, hc.2.1, hex,
      fun q hq hq' => hq' (hgap q (hin q hq).1 (hin q hq).2.1 (hin q hq).2.2)⟩, hc⟩⟩

/-- A closed state has no short gap. -/
theorem IsClosed.not_isShort (h : Q.IsClosed) (t : τ) (p r : Point N) : ¬ Q.IsShort t p r := by
  rintro ⟨hgap, hc⟩
  obtain ⟨q, hq⟩ := hgap.exists_between
  exact hgap.notMem_of_between q hq (h t p q r hc (Point.strictBetween_iff.1 hq).1)

/-- **No step starts at a state exactly when it is closed and open.** -/
theorem forall_not_step_iff : (∀ R, ¬ Q.Step R) ↔ Q.IsClosed ∧ Q.IsOpen := by
  constructor
  · intro h
    have hno : ∀ t p r, ¬ (Q.IsShort t p r ∨ Q.dual.IsShort t p r) := by
      rintro t p r (hs | hs)
      · exact h _ (Or.inl ⟨t, p, r, hs, rfl⟩)
      · exact h (Q.dual.fillGap t p r).dual (Or.inr ⟨t, p, r, hs, dual_dual _⟩)
    refine ⟨by_contra fun hn => ?_, by_contra fun hn => ?_⟩
    · obtain ⟨t, p, r, hs⟩ := exists_isShort_of_not_isClosed hn
      exact hno t p r hs
    · obtain ⟨t, p, r, hs⟩ := exists_isShort_of_not_isClosed (Q := Q.dual) hn
      rw [dual_dual] at hs
      exact hno t p r hs.symm
  · rintro ⟨hc, ho⟩ R (⟨t, p, r, hs, -⟩ | ⟨t, p, r, hs, -⟩)
    · exact hc.not_isShort t p r hs
    · exact IsClosed.not_isShort ho t p r hs

end NormalSurfaces.State
