/-
The end windows of a system of bands which runs along another one, in the parameters of the
arcs.
-/
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.Wall.EndAffine

/-!
# End windows of a system of bands which runs along another one

Near each of its ends an arc of a system of bands which runs along another system, outside a
closed set off the boundary, is one arc of the other system near one of its ends
(`Skein.KRel.exists_end_affine_of_runsAlongAt`).  This file states this in the parameters of the
two arcs: on a window of parameters about the end the first arc is the second one, with the
parameter changed by an affine map which sends the end to the end.

## Main result

* `Skein.KRel.exists_end_window_of_runsAlongAt`: the end window.
-/

open scoped Manifold
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **The end window of an arc which runs along a system of bands.**  Let the system `(c', a')`
run along `(c, a)` at all parameters whose core point is outside a closed set `K` which does
not meet the boundary.  Then for each end `b` of an arc `a' j` there are an end `b₀` of an arc
`a j₀`, a speed `v ≠ 0` and a width `δ > 0` such that, at the parameters `s` of `[0, 1]` within
`δ` of the end `b`, the arc `a' j` is the arc `a j₀` at the parameter
`endParam b₀ + v * (s - endParam b)` of `[0, 1]`, with the same transversals; the speed is
positive exactly when the two ends are both the end `0` or both the end `1`. -/
theorem exists_end_window_of_runsAlongAt [T2Space S]
    (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (h' : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c' a')
    {K : Set (S × ℝ)} (hK : IsClosed K) (hKb : ∀ p ∈ K, p.1 ∉ I.boundary S)
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ K →
      (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s)
    (j : Fin m') (b : Bool) :
    ∃ (j₀ : Fin m) (b₀ : Bool) (v δ : ℝ), v ≠ 0 ∧ (0 < v ↔ b = b₀) ∧ 0 < δ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
        endParam b₀ + v * (s - endParam b) ∈ Icc (0 : ℝ) 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          a' j (s, t) = a j₀ (endParam b₀ + v * (s - endParam b), t) := by
  obtain ⟨j₀, b₀, v, η, hv, hη, -, hvη, hall⟩ :=
    exists_end_affine_of_runsAlongAt h h' hK hKb hrun j b
  have e0 : endParam false = 0 := rfl
  have e1 : endParam true = 1 := rfl
  -- the distance from the end, and the parameter of the old arc
  have key : ∀ (u : ℝ), (u = v ∧ b = b₀) ∨ (u = -v ∧ b ≠ b₀) →
      ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ η → ∃ τ ∈ Icc (0 : ℝ) η,
        endParam b₀ + u * (s - endParam b) = cond b₀ (1 - v * τ) (v * τ) ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, a' j (s, t) = a j₀ (cond b₀ (1 - v * τ) (v * τ), t) := by
    intro u hu s hs hsη
    cases b
    · have hτ : s ∈ Icc (0 : ℝ) η := by
        rw [e0, sub_zero, abs_of_nonneg hs.1] at hsη
        exact ⟨hs.1, hsη⟩
      refine ⟨s, hτ, ?_, fun t ht => hall s hτ t ht⟩
      rw [e0, sub_zero]
      cases b₀
      · rcases hu with ⟨rfl, -⟩ | ⟨-, hb⟩
        · rw [e0, zero_add]
          rfl
        · exact absurd rfl hb
      · rcases hu with ⟨-, hb⟩ | ⟨rfl, -⟩
        · exact absurd hb (by simp)
        · rw [e1]
          simp only [cond_true]
          ring
    · have hτ : 1 - s ∈ Icc (0 : ℝ) η := by
        rw [e1, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at hsη
        exact ⟨by linarith [hs.2], hsη⟩
      refine ⟨1 - s, hτ, ?_, fun t ht => ?_⟩
      · rw [e1]
        cases b₀
        · rcases hu with ⟨-, hb⟩ | ⟨rfl, -⟩
          · exact absurd hb (by simp)
          · rw [e0]
            simp only [cond_false]
            ring
        · rcases hu with ⟨rfl, -⟩ | ⟨-, hb⟩
          · rw [e1]
            simp only [cond_true]
            ring
          · exact absurd rfl hb
      · have e := hall (1 - s) hτ t ht
        simp only [cond_true, sub_sub_cancel] at e
        exact e
  have hmem : ∀ τ ∈ Icc (0 : ℝ) η, cond b₀ (1 - v * τ) (v * τ) ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    have h1 : 0 ≤ v * τ := mul_nonneg hv.le hτ.1
    have h2 : v * τ ≤ 1 := (mul_le_mul_of_nonneg_left hτ.2 hv.le).trans hvη
    cases b₀
    · exact ⟨h1, h2⟩
    · exact ⟨by simp only [cond_true]; linarith, by simp only [cond_true]; linarith⟩
  have fin : ∀ (u : ℝ), (u = v ∧ b = b₀) ∨ (u = -v ∧ b ≠ b₀) →
      ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ η →
        endParam b₀ + u * (s - endParam b) ∈ Icc (0 : ℝ) 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          a' j (s, t) = a j₀ (endParam b₀ + u * (s - endParam b), t) := by
    intro u hu s hs hsη
    obtain ⟨τ, hτ, hpar, heq⟩ := key u hu s hs hsη
    rw [hpar]
    exact ⟨hmem τ hτ, heq⟩
  by_cases hb : b = b₀
  · exact ⟨j₀, b₀, v, η, hv.ne', ⟨fun _ => hb, fun _ => hv⟩, hη, fin v (Or.inl ⟨rfl, hb⟩)⟩
  · exact ⟨j₀, b₀, -v, η, (neg_neg_of_pos hv).ne,
      ⟨fun h0 => absurd h0 (by linarith), fun h0 => absurd h0 hb⟩, hη,
      fin (-v) (Or.inr ⟨rfl, hb⟩)⟩

end Skein.KRel
