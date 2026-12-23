/-
The middle level of two straight waves.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Junction
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveEnds

/-!
# The middle level of two straight waves

Where both waves cross a part at both its levels inside, these go on with one level of the other
part on either side: the only one, or of two the higher above the mean and the lower below it.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.isMiddleLevel_of_paths`
-/

open Set

namespace Manifold3.SeifertIsotopy

/-- The levels of the mirrored strip. -/
theorem hasLevel_swap {S : Set (ℝ × ℝ)} {d : ℤ} (h : HasLevel S d) :
    HasLevel (Prod.swap ⁻¹' S) (-d) := by
  obtain ⟨p, hp, h1, h2, hl⟩ := h
  exact ⟨p.swap, hp, h2, h1, by simp; omega⟩

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- **The middle level.** Two waves with one rise, starting in strips of the two kinds, that both
cross the first kind at `e` and at `e + 1` inside, make a middle level. -/
theorem isMiddleLevel_of_paths {S T : Set (ℝ × ℝ)} (hS : IsStripRel S) (hT : IsStripRel T)
    {k k' : ℤ} (hkk : stripPart k' = stripPart (k + 1))
    (hSk : ∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k)
    (hTk : ∀ p ∈ T, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k') {N : ℕ} {y z : ℕ → ℝ}
    (hy : IsStripPath S T N y) (hz : IsStripPath T S N z) {e α₀ : ℤ}
    (hyα : ⌊y (2 * N)⌋ = ⌊y 0⌋ + α₀) (hzα : ⌊z (2 * N)⌋ = ⌊z 0⌋ + α₀)
    (hylow : ∃ i, i + 1 < N ∧ ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + e)
    (hyhigh : ∃ i, i + 1 < N ∧ ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + (e + 1))
    (hzlow : ∃ i, i + 1 < N ∧ ⌊z (2 * i + 2)⌋ = ⌊z (2 * i + 1)⌋ + e)
    (hzhigh : ∃ i, i + 1 < N ∧ ⌊z (2 * i + 2)⌋ = ⌊z (2 * i + 1)⌋ + (e + 1)) {l : ℤ}
    (hl : (∀ p ∈ T, IsGap p.1 → IsGap p.2 → ⌊p.2⌋ = ⌊p.1⌋ + l) ∨ ∃ X,
      HasLevel T X ∧ HasLevel T (X + 1) ∧ (l = X + 1 ∧ (N : ℤ) * (e + X + 1) < α₀ ∨
        l = X ∧ α₀ < (N : ℤ) * (e + X + 1))) :
    F.IsMiddleLevel γ k e l := by
  have hb : F.crossingEnds γ (k - 1) = F.crossingEnds γ k' :=
    F.crossingEnds_eq_of_stripPart (by rw [hkk]; simp [stripPart, parity_simps])
  have ha : F.crossingEnds γ (k + 1) = F.crossingEnds γ k' := F.crossingEnds_eq_of_stripPart hkk.symm
  -- the witnesses before, from the first wave
  have before : (∃ a b c, (a, b) ∈ T ∧ (b, c) ∈ S ∧ IsGap a ∧ IsGap b ∧ IsGap c ∧
      ⌊b⌋ = ⌊a⌋ + l ∧ ⌊c⌋ = ⌊b⌋ + e) ∧ ∃ a b c, (a, b) ∈ T ∧ (b, c) ∈ S ∧ IsGap a ∧ IsGap b ∧
        IsGap c ∧ ⌊b⌋ = ⌊a⌋ + l ∧ ⌊c⌋ = ⌊b⌋ + (e + 1) := by
    rcases hl with hone | ⟨X, hX, hX', hl⟩
    · exact hy.exists_witnesses hS hT (t := l) hylow hyhigh (.inl hone)
    · refine hy.exists_witnesses hS hT (t := X) hylow hyhigh (.inr ⟨hX, hX', hl.imp ?_ ?_⟩) <;>
        rintro ⟨rfl, h⟩ <;> exact ⟨rfl, by rw [hyα]; linarith⟩
  -- and after, from the second run backwards
  have after : (∃ a b c, (b, a) ∈ T ∧ (c, b) ∈ S ∧ IsGap a ∧ IsGap b ∧ IsGap c ∧
      ⌊b⌋ = ⌊a⌋ + -l ∧ ⌊c⌋ = ⌊b⌋ + -(e + 1)) ∧ ∃ a b c, (b, a) ∈ T ∧ (c, b) ∈ S ∧ IsGap a ∧
        IsGap b ∧ IsGap c ∧ ⌊b⌋ = ⌊a⌋ + -l ∧ ⌊c⌋ = ⌊b⌋ + (-(e + 1) + 1) := by
    have hrev : ∀ {d d' : ℤ}, d' = -d → (∃ i, i + 1 < N ∧ ⌊z (2 * i + 2)⌋ = ⌊z (2 * i + 1)⌋ + d) →
        ∃ i, i + 1 < N ∧ ⌊z (2 * N - (2 * i + 3))⌋ = ⌊z (2 * N - (2 * i + 2))⌋ + d' := by
      rintro d d' rfl ⟨i, hi, hd⟩
      refine ⟨N - 2 - i, by omega, ?_⟩
      rw [show 2 * N - (2 * (N - 2 - i) + 3) = 2 * i + 1 by omega,
        show 2 * N - (2 * (N - 2 - i) + 2) = 2 * i + 2 by omega]
      omega
    rcases hl with hone | ⟨X, hX, hX', hl⟩
    · exact hz.reverse.exists_witnesses hS.swap hT.swap (t := -l) (hrev rfl hzhigh)
        (hrev (by ring) hzlow) (.inl fun p hp g1 g2 => by
          have := hone p.swap hp g2 g1
          simp at this
          omega)
    · have hmean : (N : ℤ) * (-(e + 1) + -(X + 1) + 1) = -((N : ℤ) * (e + X + 1)) := by ring
      refine hz.reverse.exists_witnesses hS.swap hT.swap (t := -(X + 1)) (hrev rfl hzhigh)
        (hrev (by ring) hzlow) (.inr ⟨hasLevel_swap hX', by simpa using hasLevel_swap hX, ?_⟩)
      simp only [Nat.sub_self, Nat.sub_zero, hzα]
      rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inr ⟨rfl, by linarith [hmean]⟩
      · exact .inl ⟨by ring, by linarith [hmean]⟩
  obtain ⟨⟨a, b, c, h1, h2, g1, g2, g3, e1, e2⟩, a', b', c', h1', h2', g1', g2', g3', e1', e2'⟩ :=
    before
  obtain ⟨⟨p, q, r, f1, f2, k1, k2, k3, d1, d2⟩, p', q', r', f1', f2', k1', k2', k3', d1', d2'⟩ :=
    after
  exact ⟨⟨a, b, c, hb ▸ hTk _ h1 g1 g2, hSk _ h2 g2 g3, g1, g2, g3, e1, e2⟩,
    ⟨a', b', c', hb ▸ hTk _ h1' g1' g2', hSk _ h2' g2' g3', g1', g2', g3', e1', e2'⟩,
    ⟨r', q', p', hSk _ f2' k3' k2', ha ▸ hTk _ f1' k2' k1', k3', k2', k1', by omega, by omega⟩,
    ⟨r, q, p, hSk _ f2 k3 k2, ha ▸ hTk _ f1 k2 k1, k3, k2, k1, by omega, by omega⟩⟩

end LevelFrame

end Manifold3.SeifertIsotopy
