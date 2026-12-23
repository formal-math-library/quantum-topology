import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneByOne

/-!
# The graphs of a translate of the weed F

A translate of the weed F is given by the rows of edge numbers between its enumerated depths and
by four numbers of twisted edges. Its one-by-one block relates four weights, at any modulus.

## Main results

* `SmallIndexSubfactors.weedF_oneByOne`: the one-by-one block of a translate of F.
-/

open GapArithmetic Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A depth within a chain is enumerated by its vertex. -/
theorem isLevelList_chain {V : Type*} {G : WGraph V} {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf n c) {k : ℕ} (hk : k < n) : IsLevelList G k [c k] :=
  ⟨List.nodup_singleton _, fun v => by
    rw [List.mem_singleton]
    exact ⟨fun h => h ▸ (hc.1 k hk).1, fun h => (hc.1 k hk).2 v h⟩⟩

/-- The one-by-one block of a translate of the weed F at the square `P'`, `A₁`, `B₂`, `U₂`:
`wt U₂ * wt P' = wt A₁ * wt B₂`. -/
theorem weedF_oneByOne (L : LambdaLattice 𝔄) {j : ℕ} (hj : 2 ≤ j) {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (2 * j) c) {P Q A₁ A₂ U₁ U₂ U₃ U₄ : L.PrincipalVertex}
    {P' Q' B₁ B₂ : L.dual.PrincipalVertex}
    (h₀ : IsLevelList L.wgraph (2 * j) [P, Q]) (h₁ : IsLevelList L.wgraph (2 * j + 1) [A₁, A₂])
    (h₂ : IsLevelList L.wgraph (2 * j + 2) [U₁, U₂, U₃, U₄])
    (h₀' : IsLevelList L.dual.wgraph (2 * j) [P', Q'])
    (h₁' : IsLevelList L.dual.wgraph (2 * j + 1) [B₁, B₂])
    (r₁ : [A₁, A₂].map (levelRow L.wgraph [P, Q]) = [[1, 0], [0, 1]])
    (r₂ : [U₁, U₂, U₃, U₄].map (levelRow L.wgraph [A₁, A₂]) = [[1, 0], [1, 0], [0, 1], [0, 1]])
    (r₁' : [B₁, B₂].map (levelRow L.dual.wgraph [P', Q']) = [[1, 0], [1, 0]])
    (tPA : twistedAdj L P' A₁ = 1) (tBP : twistedAdj L B₂ P = 0)
    (tB₁ : twistedAdj L B₂ U₁ = 0) (tB₂ : twistedAdj L B₂ U₂ ≠ 0) :
    L.wgraph.wt U₂ * L.dual.wgraph.wt P' = L.wgraph.wt A₁ * L.dual.wgraph.wt B₂ := by
  classical
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at r₁ r₂ r₁'
  have hG : ∀ v w, L.wgraph.adj v w = L.wgraph.adj w v := L.principalGraph.adj_comm
  have hlev : ∀ w, L.wgraph.depth w = 2 * (i + 1) ↔ w = P ∨ w = Q := fun w => by
    simp [← h₀.2]
  refine wt_mul_wt_eq_of_oneByOne L (k := 2 * (i + 1)) ((h₀'.2 P').1 (by simp))
    ((h₁.2 A₁).1 (by simp)) ((h₁'.2 B₂).1 (by simp)) ((h₂.2 U₂).1 (by simp))
    (by rw [tPA]; exact one_ne_zero) (by rw [r₁'.2.1]; exact one_ne_zero)
    (by rw [r₂.2.1.1]; exact one_ne_zero) tB₂ (insert (c (2 * i + 1)) {A₁, A₂})
    (fun x hx => ?_) ?_ (fun w hw hne hne' => ?_) fun w hw hne => ?_
  · rcases hx with hx | hx
    · have := (h₁.2 x).2 hx
      simp at this
      simp [this]
    · simp [(hc.1 (2 * i + 1) (by omega)).2 x (show x.1 = 2 * i + 1 by omega)]
  · rw [Finset.sum_insert, Finset.sum_pair, tPA, r₂.2.1.1, r₂.2.1.2]
    · have h0 : L.wgraph.adj (c (2 * i + 1)) U₂ = 0 := by
        change L.principalGraph.adj _ _ = 0
        have h1 : (c (2 * i + 1)).1 = 2 * i + 1 := (hc.1 (2 * i + 1) (by omega)).1
        have h2 : U₂.1 = 2 * (i + 1) + 2 := (h₂.2 U₂).1 (by simp)
        change (if U₂.1 = _ then _ else if (c (2 * i + 1)).1 = U₂.1 + 1 then _ else 0) = 0
        rw [if_neg (by omega), if_neg (by omega)]
      simp [h0]
    · simpa using h₁.1
    · have h1 := (hc.1 (2 * i + 1) (by omega)).1
      have hA₁d := (h₁.2 A₁).1 (by simp)
      have hA₂d := (h₁.2 A₂).1 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> rw [h] at h1 <;> omega
  · rcases (List.mem_cons.1 ((h₂.2 w).2 hw)) with rfl | h
    · exact absurd tB₁ hne'
    rcases (List.mem_cons.1 h) with rfl | h
    · rfl
    rcases List.mem_pair.1 h with rfl | rfl
    · exact absurd r₂.2.2.1.1 hne
    · exact absurd r₂.2.2.2.1 hne
  · rcases (hlev w).1 hw with rfl | rfl
    · exact tBP
    · exact absurd (by rw [hG]; exact r₁.1.2) hne

end SmallIndexSubfactors
