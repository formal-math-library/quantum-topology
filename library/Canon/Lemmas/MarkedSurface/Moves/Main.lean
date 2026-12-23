/-
Invariance of a state sum under an ambient isotopy of the second of two simple diagrams.
-/
import Canon.Lemmas.MarkedSurface.Moves.Chain

/-!
# Ambient isotopies of the second of two simple diagrams in general position

Let `K`, `L` be simple diagrams in general position on a compact marked surface, and let `L'` be
ambient isotopic to `L` and again in general position with `K`.  The value of a state sum on
`K ∪ L` is its value on `K ∪ L'`.  This file assembles the statement from the following steps,
which are taken as hypotheses:

* the motion of `L` is one homeomorphism `G` supported near the marked points followed by a chain
  of crosscut moves (fragmentation);
* near the marked points: there is a chain of crosscut moves from `G '' L` to a diagram `Λ'` in
  general position with `K` such that the values on `K ∪ L` and on `K ∪ Λ'` agree;
* the chain lemma `MarkedSurface.union_eq_of_chain_of`.

## Main results

* `MarkedSurface.union_eq_of_simple_of`: the assembly.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **The assembly.**  Let `N` be a function on the subsets of a marked surface `(S, M)` such
that
* (`hfrag`) an isotopy of a simple diagram `L` is one homeomorphism supported in a compact subset
  of a given open set around `M`, followed by a chain of crosscut moves;
* (`hcone`) for simple diagrams `K`, `L` in general position there is an open set `W` around `M`
  such that, for a homeomorphism `G` supported in a compact subset of `W` with `G '' L` in general
  position with `K` near `M`, a chain of crosscut moves leads from `G '' L` to a diagram `Λ'` in
  general position with `K` with `N (K ∪ L) = N (K ∪ Λ')`;
* (`hchain`) `N` is constant along a chain of crosscut moves of the second diagram, when the
  first is in general position with its two ends.

Then `N (K ∪ L) = N (K ∪ L')` for simple diagrams `K`, `L` in general position and every diagram
`L'` ambient isotopic to `L` and in general position with `K`. -/
theorem union_eq_of_simple_of [T2Space S] {Y : Type*} {N : Set S → Y}
    (hfrag : ∀ {L : Set S}, IsSimpleDiagram M L → ∀ h : unitInterval → S ≃ₜ S,
      (Continuous fun x : unitInterval × S => h x.1 x.2) → h 0 = Homeomorph.refl S →
      (∀ t, ∀ x ∈ M, h t x = x) → ∀ {W : Set S}, IsOpen W → M ⊆ W →
      ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
        (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
        Λ 0 = G '' L ∧ Λ n = h 1 '' L ∧ ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)))
    (hcone : ∀ {K L : Set S}, IsSimpleDiagram M K → IsSimpleDiagram M L →
      InGeneralPosition M K L →
      ∃ W : Set S, IsOpen W ∧ M ⊆ W ∧ ∀ G : S ≃ₜ S, (∀ x ∈ M, G x = x) →
        (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) →
        (∃ O : Set S, IsOpen O ∧ M ⊆ O ∧ ∀ x ∈ G '' L, x ∈ O → IsGeneralAt M (G '' L) K x) →
        ∃ (n : ℕ) (Λ : ℕ → Set S), Λ 0 = G '' L ∧
          (∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1))) ∧
          InGeneralPosition M K (Λ n) ∧ N (K ∪ L) = N (K ∪ Λ n))
    (hchain : ∀ {K : Set S}, IsSimpleDiagram M K → ∀ {n : ℕ} {Λ : ℕ → Set S},
      IsSimpleDiagram M (Λ 0) → (∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1))) →
      InGeneralPosition M K (Λ 0) → InGeneralPosition M K (Λ n) → N (K ∪ Λ 0) = N (K ∪ Λ n))
    {K L L' : Set S} (hK : IsSimpleDiagram M K) (hL : IsSimpleDiagram M L)
    (hLL' : AmbientIsotopic M L L') (hKL : InGeneralPosition M K L)
    (hKL' : InGeneralPosition M K L') : N (K ∪ L) = N (K ∪ L') := by
  classical
  obtain ⟨h, hc, h0, hfix, h1⟩ := hLL'
  obtain ⟨W, hW, hMW, hWG⟩ := hcone hK hL hKL
  obtain ⟨G, n, Λ, hGM, hGA, hΛ0, hΛn, hΛchain⟩ := hfrag hL h hc h0 hfix hW hMW
  rw [h1] at hΛn
  -- the discs of the chain, and the open set around `M` that they miss
  have hex : ∀ i, ∃ BC : Set S × Set S,
      i < n → IsCrosscutMove M BC.1 BC.2 (Λ i) (Λ (i + 1)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨B, C, hBC⟩ := hΛchain i hi
      exact ⟨(B, C), fun _ => hBC⟩
    · exact ⟨(∅, ∅), fun hi' => absurd hi' hi⟩
  choose BC hBC using hex
  have hQc : IsCompact (⋃ j ∈ Finset.range n, (BC j).1) :=
    (Finset.range n).isCompact_biUnion fun j hj => (hBC j (Finset.mem_range.1 hj)).isDisk.isCompact
  have hMO : M ⊆ (⋃ j ∈ Finset.range n, (BC j).1)ᶜ := by
    intro y hyM hy
    obtain ⟨j, hj, hyB⟩ := mem_iUnion₂.1 hy
    exact disjoint_left.1 (hBC j (Finset.mem_range.1 hj)).disjoint hyB hyM
  have hnear : ∀ x ∈ G '' L, x ∈ (⋃ j ∈ Finset.range n, (BC j).1)ᶜ →
      IsGeneralAt M (G '' L) K x := by
    intro x hxL hxO
    have heq : Λ 0 ∩ (⋃ j ∈ Finset.range n, (BC j).1)ᶜ =
        Λ n ∩ (⋃ j ∈ Finset.range n, (BC j).1)ᶜ :=
      inter_compl_eq_of_chain (B := fun j => (BC j).1) (C := fun j => (BC j).2) hBC
        (Nat.zero_le n)
    rw [hΛ0, hΛn] at heq
    have hxL' : x ∈ L' := by
      have h2 : x ∈ L' ∩ (⋃ j ∈ Finset.range n, (BC j).1)ᶜ := by
        rw [← heq]
        exact ⟨hxL, hxO⟩
      exact h2.1
    exact ((inGeneralPosition_comm.1 hKL').isGeneralAt hxL').of_inter_eq_left
      hQc.isClosed.isOpen_compl hxO heq.symm
  obtain ⟨n', Λ', hΛ'0, hΛ'chain, hKΛ', hN⟩ :=
    hWG G hGM hGA ⟨_, hQc.isClosed.isOpen_compl, hMO, hnear⟩
  -- the diagrams of the chain from `G '' L` to `Λ' n'` are simple
  have hΛ's : ∀ i ≤ n', IsSimpleDiagram M (Λ' i) := by
    intro i
    induction i with
    | zero => exact fun _ => hΛ'0 ▸ hL.image_of_forall_eq G hGM
    | succ i ih =>
      intro hi
      obtain ⟨B, C, hBC'⟩ := hΛ'chain i hi
      exact hBC'.isSimpleDiagram (ih (Nat.le_of_succ_le hi))
  -- the chain from `Λ' n'` back to `G '' L` and on to `L'`
  set Ξ : ℕ → Set S := fun i => if i ≤ n' then Λ' (n' - i) else Λ (i - n') with hΞ
  have hΞ0 : Ξ 0 = Λ' n' := by simp [hΞ]
  have hΞn : Ξ (n' + n) = L' := by
    rw [← hΛn]
    by_cases hn0 : n = 0
    · subst hn0
      simp [hΞ, hΛ'0, hΛ0]
    · have : ¬ n' + n ≤ n' := by omega
      simp [hΞ, this]
  have hΞchain : ∀ i < n' + n, ∃ B C, IsCrosscutMove M B C (Ξ i) (Ξ (i + 1)) := by
    intro i hi
    by_cases hin : i < n'
    · obtain ⟨B, C, hBC'⟩ := hΛ'chain (n' - (i + 1)) (by omega)
      refine ⟨B, C, ?_⟩
      have e1 : Ξ i = Λ' (n' - (i + 1) + 1) := by
        have : i ≤ n' := hin.le
        simp only [hΞ, this, if_true]
        congr 1
        omega
      have e2 : Ξ (i + 1) = Λ' (n' - (i + 1)) := by
        have : i + 1 ≤ n' := hin
        simp only [hΞ, this, if_true]
      rw [e1, e2]
      exact hBC'.symm
    · obtain ⟨B, C, hBC'⟩ := hΛchain (i - n') (by omega)
      refine ⟨B, C, ?_⟩
      have e1 : Ξ i = Λ (i - n') := by
        by_cases hieq : i = n'
        · subst hieq
          simp [hΞ, hΛ'0, hΛ0]
        · have : ¬ i ≤ n' := by omega
          simp only [hΞ, this, if_false]
      have e2 : Ξ (i + 1) = Λ (i - n' + 1) := by
        have : ¬ i + 1 ≤ n' := by omega
        simp only [hΞ, this, if_false]
        congr 1
        omega
      rw [e1, e2]
      exact hBC'
  have key : N (K ∪ Ξ 0) = N (K ∪ Ξ (n' + n)) :=
    hchain hK (hΞ0 ▸ hΛ's n' le_rfl) hΞchain (hΞ0 ▸ hKΛ') (hΞn ▸ hKL')
  rw [hΞ0, hΞn] at key
  exact hN.trans key

end MarkedSurface
