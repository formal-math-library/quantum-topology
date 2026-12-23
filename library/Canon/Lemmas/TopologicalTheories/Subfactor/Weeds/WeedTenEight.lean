import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenEightArithmetic
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenNine
import Canon.Lemmas.SmallIndexSubfactors.Duality.DualTwistedEdges

/-!
# States that contain the weed W10.8

Five depths of the weed W10.8 past an odd number `r ≥ 3` of chain edges give all weights in terms
of those of the chain and of one parameter. A one-by-one block of the connection with each of the
two graphs first, and the bound on the chain, make the modulus times the weight of the univalent
vertex `Y₀` of the fifth depth smaller than the weight of its only neighbour below: impossible.

## Main definitions

* `FarTopology.Subf.weedTenEightDead`: the test.
* `FarTopology.Subf.HasOneByOne`: one-by-one blocks have the weight identity.

## Main results

* `FarTopology.Subf.false_of_isWeedTenEight`: the obstruction on two graphs.
* `FarTopology.Subf.false_of_weedTenEightDead`: soundness of the test.
-/

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The five depths of the weed W10.8, the graph with a univalent branch first. -/
def weedTenEightTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([0, 1], [0, 1]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 1], Sum.inl [1, 0]]
      [Sum.inl [0, 1], Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]],
    .odd [([0, 1], [0, 0, 0, 1]), ([0, 1], [0, 1, 0, 0]), ([1, 0], [0, 0, 1, 0]),
      ([1, 0], [1, 0, 0, 0])],
    .even [Sum.inl [0, 0, 0, 1], Sum.inr ([0, 0, 1, 0], [0, 1, 0, 0])]
      [Sum.inl [0, 0, 0, 1], Sum.inr ([0, 0, 0, 1], [0, 0, 1, 0]), Sum.inl [0, 0, 1, 0],
        Sum.inl [0, 1, 0, 0], Sum.inr ([0, 1, 0, 0], [1, 0, 0, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedTenEightDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 3 r &&
    (hasTail r weedTenEightTail s || hasTail r (weedTenEightTail.map LevelUnits.exchange) s)

variable {V V' : Type*}

/-- One-by-one blocks have the weight identity: when `v` and `u` are joined through `a` by a
single path and through `c`, `a` is the only vertex of its depth below `u`, and no other vertex
is next to both `a` and `c`, the weights of `u` and `v` multiply to those of `a` and `c`. -/
def HasOneByOne (G : WGraph V) (G' : WGraph V') (T : V' → V → ℕ) : Prop :=
  ∀ (k : ℕ) (v c : V') (a u : V), G'.depth v = k → G.depth a = k + 1 → G'.depth c = k + 1 →
    G.depth u = k + 2 → T v a * G.adj a u = 1 → G'.adj v c ≠ 0 → T c u ≠ 0 →
    (∀ x, G.depth x = k + 1 → G.adj x u ≠ 0 → x = a) →
    (∀ w, G.depth w = k + 2 → G.adj a w ≠ 0 → T c w ≠ 0 → w = u) →
    (∀ w, G.depth w = k → G.adj a w ≠ 0 → T c w = 0) →
    G.wt u * G'.wt v = G.wt a * G'.wt c

/-- The vertices of the five depths in the two graphs, named by depth. -/
structure TenEightVertices (V V' : Type*) where
  /-- The first vertex of depth `1` of the first graph, counted from the chain. -/
  A₀ : V
  /-- The second vertex of depth `1` of the first graph, counted from the chain. -/
  A₁ : V
  /-- The first vertex of depth `2` of the first graph, counted from the chain. -/
  Q₀ : V
  /-- The second vertex of depth `2` of the first graph, counted from the chain. -/
  Q₁ : V
  /-- The first vertex of depth `3` of the first graph, counted from the chain. -/
  R₀ : V
  /-- The second vertex of depth `3` of the first graph, counted from the chain. -/
  R₁ : V
  /-- The first vertex of depth `4` of the first graph, counted from the chain. -/
  S₀ : V
  /-- The second vertex of depth `4` of the first graph, counted from the chain. -/
  S₁ : V
  /-- The third vertex of depth `4` of the first graph, counted from the chain. -/
  S₂ : V
  /-- The fourth vertex of depth `4` of the first graph, counted from the chain. -/
  S₃ : V
  /-- The first vertex of depth `5` of the first graph, counted from the chain. -/
  U₀ : V
  /-- The second vertex of depth `5` of the first graph, counted from the chain. -/
  U₁ : V
  /-- The third vertex of depth `5` of the first graph, counted from the chain. -/
  U₂ : V
  /-- The first vertex of depth `2` of the second graph, counted from the chain. -/
  Q₀' : V'
  /-- The second vertex of depth `2` of the second graph, counted from the chain. -/
  Q₁' : V'
  /-- The first vertex of depth `3` of the second graph, counted from the chain. -/
  T₀ : V'
  /-- The second vertex of depth `3` of the second graph, counted from the chain. -/
  T₁ : V'
  /-- The third vertex of depth `3` of the second graph, counted from the chain. -/
  T₂ : V'
  /-- The fourth vertex of depth `3` of the second graph, counted from the chain. -/
  T₃ : V'
  /-- The first vertex of depth `4` of the second graph, counted from the chain. -/
  S₀' : V'
  /-- The second vertex of depth `4` of the second graph, counted from the chain. -/
  S₁' : V'
  /-- The third vertex of depth `4` of the second graph, counted from the chain. -/
  S₂' : V'
  /-- The fourth vertex of depth `4` of the second graph, counted from the chain. -/
  S₃' : V'
  /-- The first vertex of depth `5` of the second graph, counted from the chain. -/
  Y₀ : V'
  /-- The second vertex of depth `5` of the second graph, counted from the chain. -/
  Y₁ : V'
  /-- The third vertex of depth `5` of the second graph, counted from the chain. -/
  Y₂ : V'
  /-- The fourth vertex of depth `5` of the second graph, counted from the chain. -/
  Y₃ : V'
  /-- The fifth vertex of depth `5` of the second graph, counted from the chain. -/
  Y₄ : V'
  /-- The sixth vertex of depth `5` of the second graph, counted from the chain. -/
  Y₅ : V'
  /-- The seventh vertex of depth `5` of the second graph, counted from the chain. -/
  Y₆ : V'

variable {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'} {T : V' → V → ℕ} {d : ℝ}

/-- The vertices have the rows, involutions and matched pairs of the weed above depth `n`. -/
structure IsWeedTenEight (D : DepthMatching G G') (n : ℕ) (c : V)
    (v : TenEightVertices V V') : Prop where
  /-- The depth is odd. -/
  odd : Odd n
  /-- The end of the chain of the first graph. -/
  level₀ : IsLevelList G n [c]
  /-- The first depth of the first graph. -/
  level₁ : IsLevelList G (n + 1) [v.A₀, v.A₁]
  /-- The second depth of the first graph. -/
  level₂ : IsLevelList G (n + 2) [v.Q₀, v.Q₁]
  /-- The third depth of the first graph. -/
  level₃ : IsLevelList G (n + 3) [v.R₀, v.R₁]
  /-- The fourth depth of the first graph. -/
  level₄ : IsLevelList G (n + 4) [v.S₀, v.S₁, v.S₂, v.S₃]
  /-- The fifth depth of the first graph. -/
  level₅ : IsLevelList G (n + 5) [v.U₀, v.U₁, v.U₂]
  /-- The second depth of the second graph. -/
  level₂' : IsLevelList G' (n + 2) [v.Q₀', v.Q₁']
  /-- The third depth of the second graph. -/
  level₃' : IsLevelList G' (n + 3) [v.T₀, v.T₁, v.T₂, v.T₃]
  /-- The fourth depth of the second graph. -/
  level₄' : IsLevelList G' (n + 4) [v.S₀', v.S₁', v.S₂', v.S₃']
  /-- The fifth depth of the second graph. -/
  level₅' : IsLevelList G' (n + 5) [v.Y₀, v.Y₁, v.Y₂, v.Y₃, v.Y₄, v.Y₅, v.Y₆]
  /-- The rows of the first depth of the first graph. -/
  rows₁ : [v.A₀, v.A₁].map (levelRow G [c]) = [[1], [1]]
  /-- The rows of the second depth of the first graph. -/
  rows₂ : [v.Q₀, v.Q₁].map (levelRow G [v.A₀, v.A₁]) = [[0, 1], [0, 1]]
  /-- The rows of the third depth of the first graph. -/
  rows₃ : [v.R₀, v.R₁].map (levelRow G [v.Q₀, v.Q₁]) = [[0, 1], [1, 0]]
  /-- The rows of the fourth depth of the first graph. -/
  rows₄ : [v.S₀, v.S₁, v.S₂, v.S₃].map (levelRow G [v.R₀, v.R₁]) =
    [[0, 1], [0, 1], [1, 0], [1, 0]]
  /-- The rows of the fifth depth of the first graph. -/
  rows₅ : [v.U₀, v.U₁, v.U₂].map (levelRow G [v.S₀, v.S₁, v.S₂, v.S₃]) =
    [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]
  /-- The rows of the third depth of the second graph. -/
  rows₃' : [v.T₀, v.T₁, v.T₂, v.T₃].map (levelRow G' [v.Q₀', v.Q₁']) =
    [[0, 1], [0, 1], [1, 0], [1, 0]]
  /-- The rows of the fourth depth of the second graph. -/
  rows₄' : [v.S₀', v.S₁', v.S₂', v.S₃'].map (levelRow G' [v.T₀, v.T₁, v.T₂, v.T₃]) =
    [[0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0]]
  /-- The rows of the fifth depth of the second graph. -/
  rows₅' : [v.Y₀, v.Y₁, v.Y₂, v.Y₃, v.Y₄, v.Y₅, v.Y₆].map
      (levelRow G' [v.S₀', v.S₁', v.S₂', v.S₃']) =
    [[0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 0],
      [1, 0, 0, 0]]
  /-- The involution on the third depth of the first graph. -/
  twin₃ : [v.R₀, v.R₁].map D.leftMap = [v.R₀, v.R₁]
  /-- The involution on the third depth of the second graph. -/
  twin₃' : [v.T₀, v.T₁, v.T₂, v.T₃].map D.rightMap = [v.T₀, v.T₂, v.T₁, v.T₃]
  /-- The involution on the fifth depth of the first graph. -/
  twin₅ : [v.U₀, v.U₁, v.U₂].map D.leftMap = [v.U₀, v.U₂, v.U₁]
  /-- The involution on the fifth depth of the second graph. -/
  twin₅' : [v.Y₀, v.Y₁, v.Y₂, v.Y₃, v.Y₄, v.Y₅, v.Y₆].map D.rightMap =
    [v.Y₀, v.Y₂, v.Y₁, v.Y₃, v.Y₄, v.Y₆, v.Y₅]
  /-- The matched pairs of the second depth. -/
  matched₂ : D.Matched v.Q₀ v.Q₀' ∧ D.Matched v.Q₁ v.Q₁'
  /-- The matched pairs of the fourth depth. -/
  matched₄ : D.Matched v.S₀ v.S₀' ∧ D.Matched v.S₁ v.S₁' ∧ D.Matched v.S₂ v.S₂' ∧
    D.Matched v.S₃ v.S₃'

/-- The one-by-one block at `T₁`, `S₂`, `S₁'`, `U₁`. -/
theorem wt_mul_wt_weedTenEight (hW : IsWeightedTwist D T d) (hone : HasOneByOne G G' T) {n : ℕ}
    {c : V} {v : TenEightVertices V V'} (hv : IsWeedTenEight D n c v) :
    G.wt v.U₁ * G'.wt v.T₁ = G.wt v.S₂ * G.wt v.S₁ := by
  classical
  have he : Even (n + 3) := hv.odd.add_odd (by decide)
  have he' : Even (n + 5) := hv.odd.add_odd (by decide)
  have r₄ := hv.rows₄
  have r₅ := hv.rows₅
  have r₄' := hv.rows₄'
  have t₃ := hv.twin₃
  have t₃' := hv.twin₃'
  have t₅ := hv.twin₅
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₄ r₅ r₄' t₃ t₃' t₅
  obtain ⟨-, m₁, m₂, -⟩ := hv.matched₄
  have dR : ∀ u ∈ [v.R₀, v.R₁], G.depth u = n + 3 := fun u hu => (hv.level₃.2 u).1 hu
  have dU : ∀ u ∈ [v.U₀, v.U₁, v.U₂], G.depth u = n + 5 := fun u hu => (hv.level₅.2 u).1 hu
  have dS : ∀ u ∈ [v.S₀, v.S₁, v.S₂, v.S₃], G.depth u = n + 4 := fun u hu => (hv.level₄.2 u).1 hu
  have dT : G'.depth v.T₁ = n + 3 := (hv.level₃'.2 _).1 (by simp)
  have dC : G'.depth v.S₁' = n + 4 := (hv.level₄'.2 _).1 (by simp)
  have hright : T v.T₁ v.S₂ = G'.adj v.S₂' v.T₂ := by
    rw [hW.twist.twist_right v.S₂ _ v.T₁ m₂ (dT ▸ he)
      (Or.inr (by rw [m₂.depth.1, dS _ (by simp), dT])), t₃'.2.1]
  have hleft : ∀ w, G.depth w = n + 3 ∨ G.depth w = n + 5 →
      T v.S₁' w = G.adj (D.leftMap w) v.S₁ := fun w hw =>
    hW.twist.twist_left v.S₁ v.S₁' w m₁ (by rcases hw with h | h <;> rw [h] <;> assumption)
      (by rw [dS v.S₁ (by simp)]; omega)
  have hcomm := hW.graded.adj_comm
  have hcomm' := hW.graded'.adj_comm
  have hsum : T v.T₁ v.S₂ * G.adj v.S₂ v.U₁ = 1 := by
    rw [hright, hcomm', r₄'.2.2.1.2.2.1, r₅.2.1.2.2.1]
  rw [← hW.wt_matched _ _ m₁]
  refine hone (n + 3) v.T₁ v.S₁' v.S₂ v.U₁ dT (dS _ (by simp)) dC (dU _ (by simp))
    hsum ?_ ?_ (fun x hx hxu => ?_) ?_ ?_
  · rw [r₄'.2.1.2.1]
    exact one_ne_zero
  · rw [hleft _ (Or.inr (dU _ (by simp))), t₅.2.1, hcomm, r₅.2.2.2.1]
    exact one_ne_zero
  · have hx' := (hv.level₄.2 x).2 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact absurd r₅.2.1.1 hxu
    · exact absurd r₅.2.1.2.1 hxu
    · rfl
    · exact absurd r₅.2.1.2.2.2 hxu
  · intro w hw hne _
    have hw' := (hv.level₅.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact absurd r₅.1.2.2.1 hne
    · rfl
    · exact absurd r₅.2.2.2.2.1 hne
  · intro w hw hne
    have hw' := (hv.level₃.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rw [hleft w (Or.inl hw)]
    rcases hw' with rfl | rfl
    · rw [t₃.1, r₄.2.1.1]
    · exact absurd (by rw [hcomm]; exact r₄.2.2.1.2) hne

/-- The one-by-one block at `R₀`, `S₃'`, `S₂`, `Y₁`, the second graph first. -/
theorem wt_mul_wt_weedTenEight_exchange (hW : IsWeightedTwist D T d)
    (hone : HasOneByOne G' G fun w z => T z w) {n : ℕ} {c : V} {v : TenEightVertices V V'}
    (hv : IsWeedTenEight D n c v) :
    G'.wt v.Y₁ * G.wt v.R₀ = G.wt v.S₃ * G.wt v.S₂ := by
  classical
  have he : Even (n + 3) := hv.odd.add_odd (by decide)
  have he' : Even (n + 5) := hv.odd.add_odd (by decide)
  have r₄ := hv.rows₄
  have r₄' := hv.rows₄'
  have r₅' := hv.rows₅'
  have t₃ := hv.twin₃
  have t₃' := hv.twin₃'
  have t₅' := hv.twin₅'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₄ r₄' r₅' t₃ t₃' t₅'
  obtain ⟨-, -, m₂, m₃⟩ := hv.matched₄
  have dY : ∀ u ∈ [v.Y₀, v.Y₁, v.Y₂, v.Y₃, v.Y₄, v.Y₅, v.Y₆], G'.depth u = n + 5 :=
    fun u hu => (hv.level₅'.2 u).1 hu
  have dS : ∀ u ∈ [v.S₀, v.S₁, v.S₂, v.S₃], G.depth u = n + 4 := fun u hu => (hv.level₄.2 u).1 hu
  have dS' : ∀ u ∈ [v.S₀', v.S₁', v.S₂', v.S₃'], G'.depth u = n + 4 := fun u hu =>
    (hv.level₄'.2 u).1 hu
  have dR : G.depth v.R₀ = n + 3 := (hv.level₃.2 _).1 (by simp)
  have hleft : T v.S₃' v.R₀ = G.adj v.R₀ v.S₃ := by
    rw [hW.twist.twist_left v.S₃ v.S₃' v.R₀ m₃ (dR ▸ he)
      (Or.inr (by rw [dS v.S₃ (by simp), dR])), t₃.1]
  have hright : ∀ w, G'.depth w = n + 3 ∨ G'.depth w = n + 5 →
      T w v.S₂ = G'.adj v.S₂' (D.rightMap w) := fun w hw =>
    hW.twist.twist_right v.S₂ v.S₂' w m₂ (by rcases hw with h | h <;> rw [h] <;> assumption)
      (by rw [dS' v.S₂' (by simp)]; omega)
  have hcomm' := hW.graded'.adj_comm
  have hsum : T v.S₃' v.R₀ * G'.adj v.S₃' v.Y₁ = 1 := by
    rw [hleft, r₄.2.2.2.1, r₅'.2.1.2.2.2]
  rw [← hW.wt_matched _ _ m₃]
  refine hone (n + 3) v.R₀ v.S₂ v.S₃' v.Y₁ dR (dS' _ (by simp)) (dS _ (by simp))
    (dY _ (by simp)) hsum ?_ ?_ (fun x hx hxu => ?_) ?_ ?_
  · rw [r₄.2.2.1.1]
    exact one_ne_zero
  · show T v.Y₁ v.S₂ ≠ 0
    rw [hright _ (Or.inr (dY _ (by simp))), t₅'.2.1, r₅'.2.2.1.2.2.1]
    exact one_ne_zero
  · have hx' := (hv.level₄'.2 x).2 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact absurd r₅'.2.1.1 hxu
    · exact absurd r₅'.2.1.2.1 hxu
    · exact absurd r₅'.2.1.2.2.1 hxu
    · rfl
  · intro w hw hne hne'
    have hw' := (hv.level₅'.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    replace hne' : T w v.S₂ ≠ 0 := hne'
    rw [hright w (Or.inr hw)] at hne'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by rw [t₅'.1]; exact r₅'.1.2.2.1) hne'
    · rfl
    · exact absurd r₅'.2.2.1.2.2.2 hne
    · exact absurd r₅'.2.2.2.1.2.2.2 hne
    · exact absurd r₅'.2.2.2.2.1.2.2.2 hne
    · exact absurd r₅'.2.2.2.2.2.1.2.2.2 hne
    · exact absurd r₅'.2.2.2.2.2.2.2.2.2 hne
  · intro w hw hne
    have hw' := (hv.level₃'.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    show T w v.S₂ = 0
    rw [hright w (Or.inl hw)]
    rcases hw' with rfl | rfl | rfl | rfl
    · rw [t₃'.1, hcomm', r₄'.2.2.1.1]
    · exact absurd (by rw [hcomm']; exact r₄'.2.2.2.2.1) hne
    · exact absurd (by rw [hcomm']; exact r₄'.2.2.2.2.2.1) hne
    · exact absurd (by rw [hcomm']; exact r₄'.2.2.2.2.2.2) hne

/-- **The obstruction.** Two graphs with a weighted twist and the identity at one-by-one blocks in
both orientations have no translate of W10.8 above a chain to an odd depth `n ≥ 3`. -/
theorem false_of_isWeedTenEight (hW : IsWeightedTwist D T d) (hone : HasOneByOne G G' T)
    (hone' : HasOneByOne G' G fun w z => T z w) (hd : 0 < d) (h5 : 5 < d ^ 2)
    (h21 : d ^ 2 ≤ 21 / 4) {n : ℕ} (hn : 3 ≤ n) {c : ℕ → V} (hc : G.IsChainOf (n + 1) c)
    {v : TenEightVertices V V'} (hv : IsWeedTenEight D n (c n) v) : False := by
  have hG := hW.graded
  have hG' := hW.graded'
  have sq₁ := wt_mul_wt_weedTenEight hW hone hv
  have sq₂ := wt_mul_wt_weedTenEight_exchange hW hone' hv
  have r₁ := hv.rows₁
  have r₂ := hv.rows₂
  have r₃ := hv.rows₃
  have r₄ := hv.rows₄
  have r₅ := hv.rows₅
  have r₃' := hv.rows₃'
  have r₄' := hv.rows₄'
  have r₅' := hv.rows₅'
  have t₃' := hv.twin₃'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₁ r₂ r₃ r₄ r₅ r₃' r₄' r₅' t₃'
  have dep : ∀ {u : V} {k : ℕ} {l : List V}, IsLevelList G k l → u ∈ l → G.depth u = k :=
    fun h hu => (h.2 _).1 hu
  have dep' : ∀ {u : V'} {k : ℕ} {l : List V'}, IsLevelList G' k l → u ∈ l → G'.depth u = k :=
    fun h hu => (h.2 _).1 hu
  have eA₀ := sum_map_add_sum_map_eq hG hv.level₀ hv.level₂ (dep hv.level₁ (u := v.A₀) (by simp))
  have eA₁ := sum_map_add_sum_map_eq hG hv.level₀ hv.level₂ (dep hv.level₁ (u := v.A₁) (by simp))
  have eQ₀ := sum_map_add_sum_map_eq hG hv.level₁ hv.level₃ (dep hv.level₂ (u := v.Q₀) (by simp))
  have eQ₁ := sum_map_add_sum_map_eq hG hv.level₁ hv.level₃ (dep hv.level₂ (u := v.Q₁) (by simp))
  have eR₀ := sum_map_add_sum_map_eq hG hv.level₂ hv.level₄ (dep hv.level₃ (u := v.R₀) (by simp))
  have eR₁ := sum_map_add_sum_map_eq hG hv.level₂ hv.level₄ (dep hv.level₃ (u := v.R₁) (by simp))
  have eS₀ := sum_map_add_sum_map_eq hG hv.level₃ hv.level₅ (dep hv.level₄ (u := v.S₀) (by simp))
  have eS₂ := sum_map_add_sum_map_eq hG hv.level₃ hv.level₅ (dep hv.level₄ (u := v.S₂) (by simp))
  have eT₀ := sum_map_add_sum_map_eq hG' hv.level₂' hv.level₄'
    (dep' hv.level₃' (u := v.T₀) (by simp))
  have eT₁ := sum_map_add_sum_map_eq hG' hv.level₂' hv.level₄'
    (dep' hv.level₃' (u := v.T₁) (by simp))
  have eT₂ := sum_map_add_sum_map_eq hG' hv.level₂' hv.level₄'
    (dep' hv.level₃' (u := v.T₂) (by simp))
  have eS₃' := sum_map_add_sum_map_eq hG' hv.level₃' hv.level₅'
    (dep' hv.level₄' (u := v.S₃') (by simp))
  have uY₀ := sum_map_add_up_eq hG' hv.level₄' (dep' hv.level₅' (u := v.Y₀) (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₁, r₂, r₃, r₄, r₅,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eQ₀ eQ₁ eR₀ eR₁ eS₀ eS₂
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₃', r₄', r₅',
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eT₀ eT₁ eT₂ eS₃' uY₀
  have wT := hW.wt_right v.T₁
  rw [t₃'.2.1] at wT
  simp only [hW.wt_matched _ _ hv.matched₂.1, hW.wt_matched _ _ hv.matched₂.2,
    hW.wt_matched _ _ hv.matched₄.2.1, hW.wt_matched _ _ hv.matched₄.2.2.1,
    hW.wt_matched _ _ hv.matched₄.2.2.2] at eT₀ eT₁ eT₂ eS₃' uY₀
  rw [wT] at eT₂
  set a := G.wt v.Q₀ with ha
  set b := G.wt v.Q₁ with hb
  set V₁ := G.wt v.S₁ with hV₁
  set V₂ := G.wt v.S₂
  set V₃ := G.wt v.S₃ with hV₃
  set R₀ := G.wt v.R₀
  set R₁ := G.wt v.R₁
  have ha0 : 0 < a := hG.wt_pos _
  have hb0 : 0 < b := hG.wt_pos _
  -- the two branches of the continuing vertex
  have hR : R₀ - R₁ = d * (b - a) := by linear_combination eQ₁ - eQ₀
  have hV₂ : V₂ = V₁ + (b - a) := by linear_combination eT₂ - eT₁
  have hR₁ : (d ^ 2 - 1) * R₁ = d * (a + V₁) := by linear_combination -eS₀ - d * eR₁
  have hV₃' : d * V₃ = R₁ + (d ^ 2 - 2) * d * (b - a) := by
    linear_combination d * eR₀ + d ^ 2 * hR - d * hV₂ + hR₁
  -- the blocks
  have hU : R₀ * (b + V₁) = d * V₂ * b := by
    linear_combination -d * sq₁ + (b + V₁) * eS₂ - G.wt v.U₁ * eT₁
  have hq : (a + V₁) * (b + V₁) = (d ^ 2 - 1) * a * V₁ := by
    refine mul_left_cancel₀ hd.ne' ?_
    linear_combination (-(b + V₁)) * hR₁ + (d ^ 2 - 1) * hU - (d ^ 2 - 1) * (b + V₁) * hR +
      d * (d ^ 2 - 1) * b * hV₂
  have hk : b ^ 2 ≤ V₃ * ((d ^ 2 - 3) * b - V₁) := by
    have hY : d * G'.wt v.Y₁ * b = V₃ * (b + V₁) := by
      refine mul_left_cancel₀ (hG.wt_pos v.R₀).ne' ?_
      linear_combination d * b * sq₂ - V₃ * hU
    have h1 : d * G'.wt v.Y₁ ≤ (d ^ 2 - 2) * V₃ - b := by
      have h2 : (d ^ 2 - 2) * V₃ - b - d * G'.wt v.Y₁ = G'.up v.Y₀ := by
        linear_combination -d * eS₃' - eT₀ - uY₀
      linarith [hG'.up_nonneg v.Y₀]
    have := mul_le_mul_of_nonneg_right h1 hb0.le
    rw [hY] at this
    linarith
  -- the chain
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
  obtain ⟨ρ, hρ, hρ1, hρ2, hu0⟩ := exists_chain_ratio hd h5 h21 i
  have hA : G.wt v.A₀ + G.wt v.A₁ = cheb d (i + 4) :=
    wt_add_wt_eq_cheb hG (by omega) hc (by simpa using hv.level₁.1)
      (fun w => by simp [← hv.level₁.2]) r₁.1 r₁.2
  rw [hG.wt_chain_eq_cheb hc _ (by omega)] at eA₀ eA₁
  set u := cheb d (i + 3)
  have hd2 := (modulus_bounds hd h5 h21).2
  have hab : a + b = (d * ρ - 2) * u := by linear_combination eA₁ + eA₀ + d * hA + d * hρ
  have hlow : a + b ≤ 2 * u := by
    rw [hab]
    have := mul_le_mul hd2 hρ2 (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hV : d ^ 2 * V₁ + 3 / 2 * (d ^ 2 - 1) * (a + b) ≤ d ^ 2 * (d ^ 2 - 2) * a := by
    have hid : d ^ 2 * (a + V₁) = (d ^ 2 - 1) * (d ^ 2 * a - u - a - b) := by
      linear_combination -d * hR₁ + (d ^ 2 - 1) * d * eQ₀ + (d ^ 2 - 1) * eA₁
    linarith [mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ d ^ 2 - 1 by linarith)]
  -- in the unit of the first continuing vertex
  refine false_of_weedTenEight_weights h5 h21 (ν := V₁ / a) (β := b / a) (W := R₁ / (d * a))
    (div_pos (hG.wt_pos _) ha0) ?_ ?_ ?_ ?_ ?_
  · field_simp
    linear_combination hq
  · field_simp
    linarith
  · field_simp
    linear_combination hR₁
  · have h : R₁ / (d * a) + (d ^ 2 - 2) * (b / a - 1) = V₃ / a := by
      field_simp
      linear_combination -hV₃'
    rw [h]
    exact div_pos (hG.wt_pos _) ha0
  · have h : R₁ / (d * a) + (d ^ 2 - 2) * (b / a - 1) = V₃ / a := by
      field_simp
      linear_combination -hV₃'
    rw [h]
    field_simp
    linarith

/-- The vertices of a truncation that has the weed past `r` chain edges. -/
theorem exists_isWeedTenEight {m r : ℕ} {kv : ℕ → List V} {kv' : ℕ → List V'}
    {c : ℕ → V} (hc : G.IsChainOf (m + r + 1) c)
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedTenEightTail)) :
    ∃ v, IsWeedTenEight D (m + r) (c (m + r)) v := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedTenEightTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedTenEightTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  have hodd : Odd (m + r) :=
    Nat.not_even_iff_odd.1 (Nat.even_add_one.1 (show Even (m + r + 1) from heven))
  obtain ⟨g₁, -, p₁, -⟩ := h.rows_tail (i := 0) (by simp [weedTenEightTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 1) (by simp [weedTenEightTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 2) (by simp [weedTenEightTail])
  obtain ⟨g₄, g₄', p₄, p₄'⟩ := h.rows_tail (i := 3) (by simp [weedTenEightTail])
  obtain ⟨g₅, g₅', p₅, p₅'⟩ := h.rows_tail (i := 4) (by simp [weedTenEightTail])
  obtain ⟨q₃, q₃'⟩ := h.twinList_tail (i := 2) (by simp [weedTenEightTail]) (he.add even_two)
  obtain ⟨q₅, q₅'⟩ := h.twinList_tail (i := 4) (by simp [weedTenEightTail])
    (he.add (show Even 4 by decide))
  have m₂ := h.matched_tail (i := 1) (by simp [weedTenEightTail]) he.add_one
  have m₄ := h.matched_tail (i := 3) (by simp [weedTenEightTail])
    (he.add_odd (show Odd 3 by decide))
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, show r + 4 + 1 = r + 5 from rfl,
    weedTenEightTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
    LevelUnits.rightUnits, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    unitRows, List.cons_append, List.nil_append, List.append_nil]
    at g₁ g₂ g₂' g₃ g₃' g₄ g₄' g₅ g₅' p₁ p₂ p₂' p₃ p₃' p₄ p₄' p₅ p₅' q₃ q₃' q₅ q₅' m₂ m₄
  have four : ∀ {l : List V}, l.length = 4 → ∃ a b e f, l = [a, b, e, f] := by
    intro l hl
    match l, hl with
    | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
  have four' : ∀ {l : List V'}, l.length = 4 → ∃ a b e f, l = [a, b, e, f] := by
    intro l hl
    match l, hl with
    | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨Q₀, Q₁, hQ⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₂)
  obtain ⟨Q₀', Q₁', hQ'⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₂')
  obtain ⟨R₀, R₁, hR⟩ := List.length_eq_two.1
    (show (kv (r + 3)).length = 2 by simpa using congrArg List.length p₃)
  obtain ⟨T₀, T₁, T₂, T₃, hT⟩ := four'
    (show (kv' (r + 3)).length = 4 by simpa using congrArg List.length p₃')
  obtain ⟨S₀, S₁, S₂, S₃, hS⟩ := four
    (show (kv (r + 4)).length = 4 by simpa using congrArg List.length p₄)
  obtain ⟨S₀', S₁', S₂', S₃', hS'⟩ := four'
    (show (kv' (r + 4)).length = 4 by simpa using congrArg List.length p₄')
  obtain ⟨U₀, U₁, U₂, hU⟩ := List.length_eq_three.1
    (show (kv (r + 5)).length = 3 by simpa using congrArg List.length p₅)
  obtain ⟨Y₀, Y₁, Y₂, Y₃, Y₄, Y₅, Y₆, hY⟩ :
      ∃ a b e f g k l, kv' (r + 5) = [a, b, e, f, g, k, l] := by
    have hl : (kv' (r + 5)).length = 7 := by simpa using congrArg List.length p₅'
    match kv' (r + 5), hl with
    | [a, b, e, f, g, k, l], _ => exact ⟨a, b, e, f, g, k, l, rfl⟩
  have g₀ : IsLevelList G (m + r) [c (m + r)] :=
    levelList_eq_chain hc (Nat.lt_succ_self _)
      (h.isLevelList_left r (by simp [length_chainState])) ▸
        h.isLevelList_left r (by simp [length_chainState])
  rw [hA] at g₁ p₁ p₂
  rw [hQ] at g₂ p₂ p₃ m₂
  rw [hQ'] at g₂' p₃' m₂
  rw [hR] at g₃ p₃ p₄ q₃
  rw [hT] at g₃' p₃' p₄' q₃'
  rw [hS] at g₄ p₄ p₅ m₄
  rw [hS'] at g₄' p₄' p₅' m₄
  rw [hU] at g₅ p₅ q₅
  rw [hY] at g₅' p₅' q₅'
  rw [levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))] at p₁
  exact ⟨⟨A₀, A₁, Q₀, Q₁, R₀, R₁, S₀, S₁, S₂, S₃, U₀, U₁, U₂, Q₀', Q₁',
      T₀, T₁, T₂, T₃, S₀', S₁', S₂', S₃', Y₀, Y₁, Y₂, Y₃, Y₄, Y₅, Y₆⟩,
    ⟨hodd, g₀, g₁, g₂, g₃, g₄, g₅, g₂', g₃', g₄', g₅',
      p₁, p₂, p₃, p₄, p₅, p₃', p₄', p₅',
      q₃, q₃', q₅, q₅', ⟨m₂ (Q₀, Q₀') (by simp), m₂ (Q₁, Q₁') (by simp)⟩,
      ⟨m₄ (S₀, S₀') (by simp), m₄ (S₁, S₁') (by simp), m₄ (S₂, S₂') (by simp),
        m₄ (S₃, S₃') (by simp)⟩⟩⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The two graphs of a standard λ-lattice have the identity at one-by-one blocks, the principal
graph first. -/
theorem hasOneByOne_twistedAdj (L : LambdaLattice 𝔄) (hst : L.IsStandard) :
    HasOneByOne L.wgraph L.dual.wgraph (twistedAdj L) := by
  classical
  intro k v c a u hv ha hc hu hsum hvc hcu honly hup hdown
  have hG := L.isGraded_wgraph hst
  refine wt_mul_wt_eq_of_oneByOne L hv ha hc hu (left_ne_zero_of_mul (hsum.trans_ne one_ne_zero))
    hvc (right_ne_zero_of_mul (hsum.trans_ne one_ne_zero)) hcu
    (L.wgraph.level (k + 1) ∪ L.wgraph.level (k - 1)) (fun x hx => ?_) ?_ hup hdown
  · rw [Finset.mem_union, hG.mem_level, hG.mem_level]
    exact hx.imp id fun h => show x.1 = k - 1 by omega
  · rw [Finset.sum_eq_single a (fun x hxF hne => ?_)
      (fun h => absurd (Finset.mem_union_left _ (hG.mem_level.2 ha)) h), hsum]
    by_contra h
    rw [Finset.mem_union, hG.mem_level, hG.mem_level] at hxF
    rcases hxF with hx | hx
    · exact hne (honly x hx (right_ne_zero_of_mul h))
    · exact right_ne_zero_of_mul h (adj_eq_zero_of_not_next L (by rintro (h' | h') <;> omega))

/-- The same with the dual graph first. -/
theorem hasOneByOne_twistedAdj_exchange (L : LambdaLattice 𝔄) (hst : L.IsStandard) :
    HasOneByOne L.dual.wgraph L.wgraph fun w z => twistedAdj L z w := by
  obtain ⟨σ, hσ, hσT⟩ := exists_dual_dual_equiv_twistedAdj L
  intro k v c a u hv ha hc hu hsum hvc hcu honly hup hdown
  have h := hasOneByOne_twistedAdj L.dual (L.dual_isStandard hst) k (σ v) (σ c) a u
    ((hσ v).1.trans hv) ha ((hσ c).1.trans hc) hu (by rwa [hσT]) (by rwa [(hσ v).2.2])
    (by rwa [hσT]) honly (fun w hw h₁ h₂ => hup w hw h₁ (by rwa [hσT] at h₂))
    (fun w hw h₁ => (hσT c w).trans (hdown w hw h₁))
  rwa [(hσ v).2.1, (hσ c).2.1] at h

/-- **Soundness of the test.** -/
theorem false_of_weedTenEightDead (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedTenEightDead r s = true) : False := by
  simp only [weedTenEightDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs | hs⟩ := hdead
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨v, hv⟩ := exists_isWeedTenEight hc hkv
    exact false_of_isWeedTenEight (isWeightedTwist_depthMatching hst) (hasOneByOne_twistedAdj L hst)
      (hasOneByOne_twistedAdj_exchange L hst) L.modulus_pos h5 h21 (by omega) hc hv
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨v, hv⟩ := exists_isWeedTenEight hc' hkv
    exact false_of_isWeedTenEight (isWeightedTwist_depthMatching hst).exchange
      (hasOneByOne_twistedAdj_exchange L hst) (hasOneByOne_twistedAdj L hst) L.modulus_pos h5 h21
      (by omega) hc' hv

end FarTopology.Subf
