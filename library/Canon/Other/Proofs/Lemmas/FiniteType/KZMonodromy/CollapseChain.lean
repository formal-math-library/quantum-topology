import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Collapse

/-!
# Chains of collapses

A parenthesisation of points on a line singles out a solution of the KZ form: neighbours are
collapsed in turn until one point is left, where the solution is `1`. The parenthesisation of
nested pairs `(L q ((cluster of q + 1) (R q)))` is that of cups nested in one another.

## Main definitions

* `Canon.NilpotentODE.IsCollapseChain`: a solution collapsed along a list of pairs.
* `Canon.NilpotentODE.cupTreeChain`: the pairs to collapse for nested cups.

## Main results

* `Canon.NilpotentODE.exists_isCollapseChain`, `Canon.NilpotentODE.IsCollapseChain.eqOn`: a chain
  that leaves one point has exactly one collapsed solution.
-/

noncomputable section

open Set

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_mem merge_isInfinitesimalBraidFamily)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- `G` collapses pair after pair along the list, each pair given by the position of its left
point among those left, to the solution `1` on at most one point. -/
inductive IsCollapseChain :
    ∀ {N : ℕ}, (Fin N → Fin N → 𝔸) → ((Fin N → ℝ) → 𝔸) → List ℕ → Prop
  | base {N : ℕ} (T : Fin N → Fin N → 𝔸) (G : (Fin N → ℝ) → 𝔸) (hN : N ≤ 1)
      (h : ∀ x ∈ orderedConfigs N, G x = 1) : IsCollapseChain T G []
  | collapse {N : ℕ} (i : Fin N) (T : Fin (N + 1) → Fin (N + 1) → 𝔸)
      (G : (Fin (N + 1) → ℝ) → 𝔸) (G' : (Fin N → ℝ) → 𝔸) (l : List ℕ)
      (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (N + 1)))
      (hc : IsCollapse i T G G') (h : IsCollapseChain (merge i.predAbove T) G' l) :
      IsCollapseChain T G ((i : ℕ) :: l)

/-- The collapses of `2 n` points `L 0 < ⋯ < L (n-1) < R (n-1) < ⋯ < R 0` by nested cups: the
innermost pair first, then each merged cluster with the point to its right and the result with
the point to its left. -/
def cupTreeChain : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 => (cupTreeChain (n + 1)).map (· + 1) ++ [1, 0]


/-- The list collapses `N` points to at most one point. -/
def IsFullChain : ℕ → List ℕ → Prop
  | N, [] => N ≤ 1
  | N, i :: l => i + 1 < N ∧ IsFullChain (N - 1) l

/-- A chain inside two new outer points, followed by their collapses. -/
theorem IsFullChain.wrap : ∀ {N : ℕ} {l : List ℕ}, IsFullChain N l → 1 ≤ N →
    IsFullChain (N + 2) (l.map (· + 1) ++ [1, 0])
  | N, [], h, h' => by
    obtain rfl : N = 1 := le_antisymm h h'
    simp [IsFullChain]
  | N, i :: l, h, _ => by
    have h1 : i + 1 < N := h.1
    refine ⟨show i + 1 + 1 < N + 2 by omega, ?_⟩
    rw [show N + 2 - 1 = N - 1 + 2 by omega]
    exact IsFullChain.wrap h.2 (by omega)

/-- Nested cups collapse all their points. -/
theorem isFullChain_cupTreeChain : ∀ n, IsFullChain (n + n) (cupTreeChain n)
  | 0 => by simp [IsFullChain, cupTreeChain]
  | 1 => by simp [IsFullChain, cupTreeChain]
  | n + 2 => by
    rw [show n + 2 + (n + 2) = n + 1 + (n + 1) + 2 by omega]
    exact (isFullChain_cupTreeChain (n + 1)).wrap (by omega)

/-- The equally spaced configuration is ordered. -/
theorem natCast_mem_orderedConfigs (n : ℕ) :
    (fun a : Fin n => ((a : ℕ) : ℝ)) ∈ orderedConfigs n :=
  Nat.strictMono_cast.comp Fin.val_strictMono

/-- A solution collapsed along a chain solves the KZ form. -/
theorem IsCollapseChain.isJointSolutionOn {N : ℕ} {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (h : IsCollapseChain T G l) :
    IsJointSolutionOn (configForm T) G (orderedConfigs N) := by
  cases h with
  | base _ _ hN h =>
    intro x hx
    have hG : G = fun _ => 1 := funext fun y => h y fun a b hab => by
      have := a.isLt; have := b.isLt; have : (a : ℕ) < b := hab; omega
    subst hG
    refine (hasFDerivAt_const _ _).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hv : configForm T x v = 0 := by
      simp only [configForm_apply]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          ?_)
      obtain rfl : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
      simp [dlogSub]
    simp [hv]
  | collapse _ _ _ _ _ hG _ _ => exact hG

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {M : ℕ}

/-- Every full chain has a collapsed solution. -/
theorem exists_isCollapseChain (hM : IsNilpotentSpace I M) : ∀ {l : List ℕ} {N : ℕ}
    {T : Fin N → Fin N → 𝔸}, IsFullChain N l → IsInfinitesimalBraidFamily T →
      (∀ a b, T a b ∈ I) → ∃ G, IsCollapseChain T G l
  | [], _, T, h, _, _ => ⟨fun _ => 1, .base T _ h fun _ _ => rfl⟩
  | i :: l, 0, _, h, _, _ => absurd h.1 (Nat.not_lt_zero _)
  | i :: l, N + 1, T, h, hT, hI => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin N, (j : ℕ) = i :=
      ⟨⟨i, Nat.succ_lt_succ_iff.1 h.1⟩, rfl⟩
    obtain ⟨G', hG'⟩ := exists_isCollapseChain hM h.2
      (merge_isInfinitesimalBraidFamily hT j.predAbove) (merge_mem hI j.predAbove)
    obtain ⟨G, hG, hGG'⟩ := exists_isCollapse j hM hT hI hG'.isJointSolutionOn
      (natCast_mem_orderedConfigs N)
    exact ⟨G, .collapse j T G G' l hG hGG' hG'⟩

/-- A chain has one collapsed solution. -/
theorem IsCollapseChain.eqOn (hM : IsNilpotentSpace I M) {N : ℕ} {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (h : IsCollapseChain T G l)
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I) {G₂ : (Fin N → ℝ) → 𝔸}
    (h₂ : IsCollapseChain T G₂ l) : EqOn G G₂ (orderedConfigs N) := by
  induction h with
  | base T G hN h =>
    cases h₂ with
    | base _ _ _ h' => exact fun x hx => (h x hx).trans (h' x hx).symm
  | @collapse N i T G G' l hG hc h ih =>
    generalize hl : ((i : ℕ) :: l) = l₀ at h₂
    cases h₂ with
    | base => simp at hl
    | collapse i' _ _ G₂' l' hG₂ hc₂ h₂' =>
      obtain ⟨hi, rfl⟩ := List.cons.inj hl
      obtain rfl := Fin.ext hi
      have he := ih (merge_isInfinitesimalBraidFamily hT _) (merge_mem hI i.predAbove) h₂'
      refine hc.eqOn i hM hT hI hG hG₂ (fun p hp => ?_) (natCast_mem_orderedConfigs N)
      rw [he hp]
      exact hc₂ p hp

end Canon.NilpotentODE
