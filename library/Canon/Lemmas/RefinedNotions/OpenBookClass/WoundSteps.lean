/-
The steps of the domains between the generators of the wound longitude.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Ladder

/-!
# Steps of the domains of the wound family

Let a non-negative function have the jumps of an edge of the wound family between two generators
over generators of the cores, after fewer than `n - 1` turns.  Its *step* is its jump across the
longitude, corrected at generators on the returning part.

## Main results

* `RefinedNotions.exists_step`: the step, and what it tells of the values beside the last turn.
-/

open Set Function FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame Manifold3

noncomputable section

namespace RefinedNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The generator over `σ` after `k` turns, on the returning longitude if `b` is true and on the
falling one if not. -/
def turnTuple (F : WindingFrame S d) (n : ℕ) (σ : Fin d → Circle) (k : ℕ) (b : Bool) :
    Fin d → Circle :=
  if b then F.returnTuple n σ k else F.fallTuple n σ k

/-- **The step** of a domain between two such generators. -/
theorem exists_step [RiemannSurface S] {F : WindingFrame S d} {n k k' : ℕ} {σ σ' : Fin d → Circle}
    {g : S → ℤ} {b b' : Bool} (hn : 3 ≤ n) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hσ' : IsCrossingTuple (range ∘ F.lower) F.core σ') (hk : k + 1 < n) (hk' : k' + 1 < n)
    (hg : F.IsEdgeDomain n (turnTuple F n σ k b) (turnTuple F n σ' k' b') g) :
    ∃ N : ℤ, g (F.bumpPoint n (n - 2)) - g (F.bumpPoint n (n - 1)) = N + b.toNat - b'.toNat ∧
      (g (F.bumpPoint n 1) = 0 → N = 0 ∨ N = 1 ∧ b = false ∧ b' = true) ∧
      (¬(b = true ∧ k = 0) → ¬(b' = true ∧ k' = 0) →
        (N = 0 → g (F.bumpPoint n 1) = g (F.bumpPoint n 0)) ∧
        (g (F.bumpPoint n 0) = 0 → N = 0)) ∧
      (g (F.bumpPoint n 0) = 0 → k = 0 → k' = 0 ∧ (b = true → b' = true) ∧
        (b = false → b' = true → g (F.bumpPoint n 1) = 1 - N ∧ (N = 0 ∨ N = 1))) := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  have hp : ∀ {σ : Fin d → Circle} {k : ℕ} {b : Bool}, IsCrossingTuple (range ∘ F.lower) F.core σ →
      k + 1 < n → IsPassed n ε (turnTuple F n σ k b F.μ) (if b then n else k + 1)
        (if b then k + 1 else n) := fun {σ k b} hσ hk => by
    cases b
    · exact hε.isPassed_fallTuple hσ (by omega)
    · exact hε.isPassed_returnTuple hσ (by omega)
  obtain ⟨N, a, a', -, h1, h2, h3, h4⟩ := hg.exists_ladder (by omega) hε (hp hσ hk) (hp hσ' hk')
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hN : 1 ≤ N → (m : ℤ) ≤ m * N := fun h => le_mul_of_one_le_right (by omega) h
  have hN' : N ≤ -1 → m * N ≤ -(m : ℤ) := fun h => by nlinarith
  have p0 := h1 0 (by omega)
  have q0 := h2 0 (by omega)
  have q2 := h2 2 (by omega)
  have q3 := h2 3 (by omega)
  have qn := h2 (m + 3) le_rfl
  have g0 := h4 0 (by omega)
  have g1 := h4 1 (by omega)
  have g2 := h4 (m + 1) (by omega)
  have g3 := h4 (m + 2) (by omega)
  rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
  rw [show ((m + 3 : ℕ) : ℤ) * N = m * N + 3 * N by push_cast; ring] at qn h3
  rw [show ((m + 1 + 1 : ℕ) : ℤ) * N = m * N + 2 * N by push_cast; ring] at g2
  rw [show ((m + 2 + 1 : ℕ) : ℤ) * N = m * N + 3 * N by push_cast; ring] at g3
  clear h1 h2 h4 hp
  generalize (m : ℤ) * N = P at *
  generalize g (F.bumpPoint (m + 3) 0) = G₀ at *
  generalize g (F.bumpPoint (m + 3) 1) = G₁ at *
  generalize g (F.bumpPoint (m + 3) (m + 1)) = G₂ at *
  generalize g (F.bumpPoint (m + 3) (m + 2)) = G₃ at *
  clear hg hσ hσ' hε
  have e : min (m + 3) (k + 1) = k + 1 := min_eq_right hk.le
  have e' : min (m + 3) (k' + 1) = k' + 1 := min_eq_right hk'.le
  refine ⟨N, ?_⟩
  cases b <;> cases b' <;>
    simp only [if_true, if_false, Bool.toNat_true, Bool.toNat_false, reduceCtorEq, e, e',
      min_self, Nat.zero_min, true_and, false_and, and_true, and_false, or_false, not_false_eq_true,
      forall_const, IsEmpty.forall_iff] at * <;>
    refine ⟨?_, ?_, ?_, ?_⟩
  case false.false.refine_1 | false.true.refine_1 | true.false.refine_1 | true.true.refine_1 =>
    clear p0 q0 q2 q3 h3 qn g0 g1 hN hN'
    omega
  case false.false.refine_2 | false.true.refine_2 | true.false.refine_2 | true.true.refine_2 =>
    clear p0 h3 g0 g2 g3
    omega
  case false.false.refine_3 | false.true.refine_3 | true.false.refine_3 | true.true.refine_3 =>
    clear p0 h3 g2 g3
    omega
  all_goals
    clear g2 g3 qn q3
    omega

end RefinedNotions

end
