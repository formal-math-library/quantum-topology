import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.DecayingBlocks
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneByOne
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States that contain the weed W10.9

Six depths of the weed W10.9 past an odd number `r ≥ 3` of chain edges fix all weights in terms
of those of the chain. A one-by-one block of the connection then says that the weights of the
first graph fall from one even depth to the next by a ratio `μ` with
`μ ^ 2 + 1 = (d ^ 2 - 3) * μ`, and the bounds on the chain give `(√5 - 1) / 2 < μ ≤ 3 / 4`. So
the last two depths start a decaying block, which no standard λ-lattice has, of finite depth or
not.

## Main definitions

* `FarTopology.Subf.weedTenNineDead`: the test.

## Main results

* `FarTopology.Subf.false_of_isWeedTenNine`: the obstruction on two graphs.
* `FarTopology.Subf.false_of_weedTenNineDead`: soundness of the test.
-/

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The six depths of the weed W10.9, the graph with a univalent branch first. -/
def weedTenNineTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([0, 1], [0, 1]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 1], Sum.inl [1, 0]]
      [Sum.inl [0, 1], Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]],
    .odd [([0, 1], [0, 0, 0, 1]), ([0, 1], [0, 1, 0, 0]), ([1, 0], [0, 0, 1, 0]),
      ([1, 0], [1, 0, 0, 0])],
    .even [Sum.inr ([0, 0, 1, 0], [0, 1, 0, 0])]
      [Sum.inr ([0, 0, 0, 1], [0, 0, 1, 0]), Sum.inl [0, 0, 1, 0], Sum.inl [0, 1, 0, 0],
        Sum.inr ([0, 1, 0, 0], [1, 0, 0, 0])],
    .odd [([0, 1], [0, 0, 1, 0, 0, 0]), ([0, 1], [1, 0, 0, 0, 0, 0]),
      ([1, 0], [0, 0, 0, 0, 0, 1]), ([1, 0], [0, 0, 0, 1, 0, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedTenNineDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 3 r &&
    (hasTail r weedTenNineTail s || hasTail r (weedTenNineTail.map LevelUnits.exchange) s)

/-- The vertices of the six depths in the two graphs, named by depth. -/
structure TenNineVertices (V V' : Type*) where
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
  /-- The first vertex of depth `6` of the first graph, counted from the chain. -/
  Z₀ : V
  /-- The second vertex of depth `6` of the first graph, counted from the chain. -/
  Z₁ : V
  /-- The third vertex of depth `6` of the first graph, counted from the chain. -/
  Z₂ : V
  /-- The fourth vertex of depth `6` of the first graph, counted from the chain. -/
  Z₃ : V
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
  V₀ : V'
  /-- The second vertex of depth `5` of the second graph, counted from the chain. -/
  V₁ : V'
  /-- The third vertex of depth `5` of the second graph, counted from the chain. -/
  V₂ : V'
  /-- The fourth vertex of depth `5` of the second graph, counted from the chain. -/
  V₃ : V'
  /-- The fifth vertex of depth `5` of the second graph, counted from the chain. -/
  V₄ : V'
  /-- The sixth vertex of depth `5` of the second graph, counted from the chain. -/
  V₅ : V'
  /-- The first vertex of depth `6` of the second graph, counted from the chain. -/
  Z₀' : V'
  /-- The second vertex of depth `6` of the second graph, counted from the chain. -/
  Z₁' : V'
  /-- The third vertex of depth `6` of the second graph, counted from the chain. -/
  Z₂' : V'
  /-- The fourth vertex of depth `6` of the second graph, counted from the chain. -/
  Z₃' : V'

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'}
  {T : V' → V → ℕ} {d : ℝ}

/-- The vertices have the rows, involutions and matched pairs of the weed above depth `n`. -/
structure IsWeedTenNine (D : DepthMatching G G') (n : ℕ) (c : V)
    (v : TenNineVertices V V') : Prop where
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
  level₅ : IsLevelList G (n + 5) [v.U₀, v.U₁]
  /-- The sixth depth of the first graph. -/
  level₆ : IsLevelList G (n + 6) [v.Z₀, v.Z₁, v.Z₂, v.Z₃]
  /-- The second depth of the second graph. -/
  level₂' : IsLevelList G' (n + 2) [v.Q₀', v.Q₁']
  /-- The third depth of the second graph. -/
  level₃' : IsLevelList G' (n + 3) [v.T₀, v.T₁, v.T₂, v.T₃]
  /-- The fourth depth of the second graph. -/
  level₄' : IsLevelList G' (n + 4) [v.S₀', v.S₁', v.S₂', v.S₃']
  /-- The fifth depth of the second graph. -/
  level₅' : IsLevelList G' (n + 5) [v.V₀, v.V₁, v.V₂, v.V₃, v.V₄, v.V₅]
  /-- The sixth depth of the second graph. -/
  level₆' : IsLevelList G' (n + 6) [v.Z₀', v.Z₁', v.Z₂', v.Z₃']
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
  rows₅ : [v.U₀, v.U₁].map (levelRow G [v.S₀, v.S₁, v.S₂, v.S₃]) = [[0, 0, 1, 0], [0, 1, 0, 0]]
  /-- The rows of the sixth depth of the first graph. -/
  rows₆ : [v.Z₀, v.Z₁, v.Z₂, v.Z₃].map (levelRow G [v.U₀, v.U₁]) =
    [[0, 1], [0, 1], [1, 0], [1, 0]]
  /-- The rows of the third depth of the second graph. -/
  rows₃' : [v.T₀, v.T₁, v.T₂, v.T₃].map (levelRow G' [v.Q₀', v.Q₁']) =
    [[0, 1], [0, 1], [1, 0], [1, 0]]
  /-- The rows of the fourth depth of the second graph. -/
  rows₄' : [v.S₀', v.S₁', v.S₂', v.S₃'].map (levelRow G' [v.T₀, v.T₁, v.T₂, v.T₃]) =
    [[0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0]]
  /-- The rows of the fifth depth of the second graph. -/
  rows₅' : [v.V₀, v.V₁, v.V₂, v.V₃, v.V₄, v.V₅].map
      (levelRow G' [v.S₀', v.S₁', v.S₂', v.S₃']) =
    [[0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
  /-- The rows of the sixth depth of the second graph. -/
  rows₆' : [v.Z₀', v.Z₁', v.Z₂', v.Z₃'].map
      (levelRow G' [v.V₀, v.V₁, v.V₂, v.V₃, v.V₄, v.V₅]) =
    [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0]]
  /-- The involution on the third depth of the first graph. -/
  twin₃ : [v.R₀, v.R₁].map D.leftMap = [v.R₀, v.R₁]
  /-- The involution on the third depth of the second graph. -/
  twin₃' : [v.T₀, v.T₁, v.T₂, v.T₃].map D.rightMap = [v.T₀, v.T₂, v.T₁, v.T₃]
  /-- The involution on the fifth depth of the first graph. -/
  twin₅ : [v.U₀, v.U₁].map D.leftMap = [v.U₁, v.U₀]
  /-- The involution on the fifth depth of the second graph. -/
  twin₅' : [v.V₀, v.V₁, v.V₂, v.V₃, v.V₄, v.V₅].map D.rightMap =
    [v.V₁, v.V₀, v.V₂, v.V₃, v.V₅, v.V₄]
  /-- The matched pairs of the second depth. -/
  matched₂ : D.Matched v.Q₀ v.Q₀' ∧ D.Matched v.Q₁ v.Q₁'
  /-- The matched pairs of the fourth depth. -/
  matched₄ : D.Matched v.S₀ v.S₀' ∧ D.Matched v.S₁ v.S₁' ∧ D.Matched v.S₂ v.S₂' ∧
    D.Matched v.S₃ v.S₃'
  /-- The matched pairs of the sixth depth. -/
  matched₆ : D.Matched v.Z₀ v.Z₀' ∧ D.Matched v.Z₁ v.Z₁' ∧ D.Matched v.Z₂ v.Z₂' ∧
    D.Matched v.Z₃ v.Z₃'

/-- The weights that a truncation with the weed has, in terms of those of the two depths below:
`a` is the branch that continues in the first graph. -/
theorem wt_weedTenNine (hW : IsWeightedTwist D T d) {n : ℕ} {c : V}
    {v : TenNineVertices V V'} (hv : IsWeedTenNine D n c v) (hX : d ^ 2 ≠ 3) :
    G.wt v.S₁ = G.wt v.S₂ ∧ G.wt v.U₁ = G.wt v.U₀ ∧
      d * G.wt v.A₀ = G.wt c ∧
      2 * (G.wt v.R₀) = (d ^ 2 - 2) * G.wt v.A₁ - d * G.wt c ∧
      G.wt v.U₀ = (d ^ 2 - 3) * G.wt v.R₀ - G.wt v.A₁ ∧
      d * G.wt v.S₂ = G.wt v.R₀ + G.wt v.U₀ ∧
      d ^ 2 * G'.wt v.T₁ = (d ^ 2 - 1) * G.wt v.R₀ ∧
      d ^ 2 * G'.wt v.V₂ = (d ^ 2 - 1) * G.wt v.U₀ ∧
      d ^ 2 * G'.wt v.V₀ = G.wt v.R₀ + G.wt v.U₀ ∧
      d ^ 2 * G'.wt v.V₃ = (d ^ 2 - 1) * G.wt v.U₀ ∧
      d ^ 2 * G'.wt v.V₅ = G.wt v.R₀ + G.wt v.U₀ ∧
      G'.up v.V₂ = G.wt v.Z₀ ∧ G'.up v.V₀ = G.wt v.Z₁ ∧
      G'.up v.V₃ = G.wt v.Z₃ ∧ G'.up v.V₅ = G.wt v.Z₂ ∧
      d * G.wt v.Z₀ = (d ^ 2 - 2) * G.wt v.U₀ - G.wt v.R₀ ∧
      d * G.wt v.Z₁ = G.wt v.U₀ ∧
      d * G.wt v.Z₃ = (d ^ 2 - 2) * G.wt v.U₀ - G.wt v.R₀ ∧
      d * G.wt v.Z₂ = G.wt v.U₀ := by
  have hG := hW.graded
  have hG' := hW.graded'
  have r₁ := hv.rows₁
  have r₂ := hv.rows₂
  have r₃ := hv.rows₃
  have r₄ := hv.rows₄
  have r₅ := hv.rows₅
  have r₆ := hv.rows₆
  have r₃' := hv.rows₃'
  have r₄' := hv.rows₄'
  have r₅' := hv.rows₅'
  have r₆' := hv.rows₆'
  have t₃' := hv.twin₃'
  have t₅ := hv.twin₅
  have t₅' := hv.twin₅'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₁ r₂ r₃ r₄ r₅ r₆ r₃' r₄' r₅' r₆' t₃' t₅ t₅'
  have dep : ∀ {W : Type _} {H : WGraph W} {u : W} {k : ℕ} {l : List W},
      IsLevelList H k l → u ∈ l → H.depth u = k := fun h hu => (h.2 _).1 hu
  have dep' : ∀ {u : V'} {k : ℕ} {l : List V'},
      IsLevelList G' k l → u ∈ l → G'.depth u = k := fun h hu => (h.2 _).1 hu
  have eA₀ := sum_map_add_sum_map_eq hG hv.level₀ hv.level₂ (dep hv.level₁ (u := v.A₀) (by simp))
  have eA₁ := sum_map_add_sum_map_eq hG hv.level₀ hv.level₂ (dep hv.level₁ (u := v.A₁) (by simp))
  have eQ₀ := sum_map_add_sum_map_eq hG hv.level₁ hv.level₃ (dep hv.level₂ (u := v.Q₀) (by simp))
  have eQ₁ := sum_map_add_sum_map_eq hG hv.level₁ hv.level₃ (dep hv.level₂ (u := v.Q₁) (by simp))
  have eR₀ := sum_map_add_sum_map_eq hG hv.level₂ hv.level₄ (dep hv.level₃ (u := v.R₀) (by simp))
  have eS₀ := sum_map_add_sum_map_eq hG hv.level₃ hv.level₅ (dep hv.level₄ (u := v.S₀) (by simp))
  have eS₁ := sum_map_add_sum_map_eq hG hv.level₃ hv.level₅ (dep hv.level₄ (u := v.S₁) (by simp))
  have eS₂ := sum_map_add_sum_map_eq hG hv.level₃ hv.level₅ (dep hv.level₄ (u := v.S₂) (by simp))
  have eS₃ := sum_map_add_sum_map_eq hG hv.level₃ hv.level₅ (dep hv.level₄ (u := v.S₃) (by simp))
  have eU₀ := sum_map_add_sum_map_eq hG hv.level₄ hv.level₆ (dep hv.level₅ (u := v.U₀) (by simp))
  have eU₁ := sum_map_add_sum_map_eq hG hv.level₄ hv.level₆ (dep hv.level₅ (u := v.U₁) (by simp))
  have eT₁ := sum_map_add_sum_map_eq hG' hv.level₂' hv.level₄'
    (dep' hv.level₃' (u := v.T₁) (by simp))
  have eT₂ := sum_map_add_sum_map_eq hG' hv.level₂' hv.level₄'
    (dep' hv.level₃' (u := v.T₂) (by simp))
  have eS₁' := sum_map_add_sum_map_eq hG' hv.level₃' hv.level₅'
    (dep' hv.level₄' (u := v.S₁') (by simp))
  have eS₂' := sum_map_add_sum_map_eq hG' hv.level₃' hv.level₅'
    (dep' hv.level₄' (u := v.S₂') (by simp))
  have eV₀ := sum_map_add_sum_map_eq hG' hv.level₄' hv.level₆'
    (dep' hv.level₅' (u := v.V₀) (by simp))
  have eV₁ := sum_map_add_sum_map_eq hG' hv.level₄' hv.level₆'
    (dep' hv.level₅' (u := v.V₁) (by simp))
  have eV₂ := sum_map_add_sum_map_eq hG' hv.level₄' hv.level₆'
    (dep' hv.level₅' (u := v.V₂) (by simp))
  have eV₃ := sum_map_add_sum_map_eq hG' hv.level₄' hv.level₆'
    (dep' hv.level₅' (u := v.V₃) (by simp))
  have eV₄ := sum_map_add_sum_map_eq hG' hv.level₄' hv.level₆'
    (dep' hv.level₅' (u := v.V₄) (by simp))
  have eV₅ := sum_map_add_sum_map_eq hG' hv.level₄' hv.level₆'
    (dep' hv.level₅' (u := v.V₅) (by simp))
  have uV₀ := sum_map_add_up_eq hG' hv.level₄' (dep' hv.level₅' (u := v.V₀) (by simp))
  have uV₂ := sum_map_add_up_eq hG' hv.level₄' (dep' hv.level₅' (u := v.V₂) (by simp))
  have uV₃ := sum_map_add_up_eq hG' hv.level₄' (dep' hv.level₅' (u := v.V₃) (by simp))
  have uV₅ := sum_map_add_up_eq hG' hv.level₄' (dep' hv.level₅' (u := v.V₅) (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₁, r₂, r₃, r₄, r₅, r₆,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eQ₀ eQ₁ eR₀ eS₀ eS₁ eS₂ eS₃ eU₀ eU₁
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₃', r₄', r₅', r₆',
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eT₁ eT₂ eS₁' eS₂' eV₀ eV₁ eV₂ eV₃ eV₄ eV₅ uV₀ uV₂ uV₃ uV₅
  have hwl := hW.wt_left
  have hwr := hW.wt_right
  have wT := hwr v.T₁
  have wU := hwl v.U₀
  have wV₀ := hwr v.V₀
  have wV₄ := hwr v.V₄
  rw [t₃'.2.1] at wT
  rw [t₅.1] at wU
  rw [t₅'.1] at wV₀
  rw [t₅'.2.2.2.2.1] at wV₄
  simp only [hW.wt_matched _ _ hv.matched₂.1, hW.wt_matched _ _ hv.matched₂.2,
    hW.wt_matched _ _ hv.matched₄.1, hW.wt_matched _ _ hv.matched₄.2.1,
    hW.wt_matched _ _ hv.matched₄.2.2.1, hW.wt_matched _ _ hv.matched₄.2.2.2,
    hW.wt_matched _ _ hv.matched₆.1, hW.wt_matched _ _ hv.matched₆.2.1,
    hW.wt_matched _ _ hv.matched₆.2.2.1, hW.wt_matched _ _ hv.matched₆.2.2.2]
    at eT₁ eT₂ eS₁' eS₂' eV₀ eV₁ eV₂ eV₃ eV₄ eV₅ uV₀ uV₂ uV₃ uV₅
  rw [wU] at eS₁ eU₁
  rw [wV₀] at eV₁ eS₂'
  rw [wV₄] at eV₅ uV₅
  rw [wT] at eT₂ eS₂'
  have hZ₁ : d * G.wt v.Z₁ = G.wt v.U₀ := by
    linear_combination d * eV₀ - d * eV₁ - eS₂ + eS₃
  have hZ₂ : d * G.wt v.Z₂ = G.wt v.U₀ := by
    linear_combination d * eV₅ - d * eV₄ - eS₁ + eS₀
  have hd0 : d ≠ 0 := fun h => by
    rw [h, zero_mul] at hZ₁
    exact (hG.wt_pos v.U₀).ne hZ₁
  have hZ₁₂ : G.wt v.Z₁ = G.wt v.Z₂ := mul_left_cancel₀ hd0 (hZ₁.trans hZ₂.symm)
  have hS : G.wt v.S₁ = G.wt v.S₂ := by
    have h : (d ^ 2 - 3) * (G.wt v.S₂ - G.wt v.S₁) = 0 := by
      linear_combination -d * eS₂' + d * eS₁' - eV₂ + eV₃ - eV₁ + eV₄ - eU₀ + eU₁ - hZ₁₂
    have := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hX)
    linarith
  have hR : G.wt v.R₁ = G.wt v.R₀ := by linear_combination d * hS + eS₁ - eS₂
  have hQ : d * G.wt v.Q₁ = d * G.wt v.Q₀ := by linear_combination eQ₀ - eQ₁ - hR
  have hU : G.wt v.U₀ = (d ^ 2 - 3) * G.wt v.R₀ - G.wt v.A₁ := by
    linear_combination d * eR₀ + eS₂ + eS₃ + eQ₁
  have hZ₀ : d * G.wt v.Z₀ = (d ^ 2 - 2) * G.wt v.U₀ - G.wt v.R₀ := by
    linear_combination d * eU₁ - hZ₁ + eS₂ - d * hS
  have hZ₃ : d * G.wt v.Z₃ = (d ^ 2 - 2) * G.wt v.U₀ - G.wt v.R₀ := by
    linear_combination d * eU₀ - hZ₂ + eS₂
  refine ⟨hS, wU, eA₀.symm, ?_, hU, eS₂.symm, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, hZ₀, hZ₁, hZ₃, hZ₂⟩
  · linear_combination d * eA₁ + 2 * eQ₁ + hQ
  · linear_combination -d * eT₁ - eQ₁ + d * hS - eS₂ + hU
  · linear_combination -d * eV₂ - eS₂ + hZ₀
  · linear_combination -d * eV₁ - eS₂
  · linear_combination -d * eV₃ - eS₂ + hZ₃ + d * hS
  · linear_combination -d * eV₄ - eS₂ + d * hS + d ^ 2 * wV₄

/-- Between index five and `21 / 4` the ratio lies where blocks decay. -/
theorem ratio_bounds_weedTenNine {d μ w : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2)
    (h21 : d ^ 2 ≤ 21 / 4) (hw1 : 8 / 5 * d ≤ w) (hw2 : w ≤ 173 / 100 * d) (hμ0 : 0 < μ)
    (hμ : μ ^ 2 + 1 = (d ^ 2 - 3) * μ)
    (hlin : μ * (2 * (w - 1)) = (d ^ 2 - 2) * (w - 1) - d ^ 2) :
    μ ≤ 3 / 4 ∧ 0 < μ ^ 2 + μ - 1 := by
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hw : 257 / 100 ≤ w - 1 := by nlinarith
  have h1 : μ < 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [not_le] at h
    have hX : d ^ 2 < 5084 / 1000 := by nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1)]
    have hd3 : d ≤ 2255 / 1000 := by nlinarith
    have hw3 : w - 1 ≤ 2902 / 1000 := by nlinarith
    nlinarith [mul_le_mul (show d ^ 2 - 2 - 2 * μ ≤ 1584 / 1000 by linarith) hw3 (by linarith)
      (by norm_num)]
  · by_contra h
    rw [not_lt] at h
    have hμ3 : μ ≤ 62 / 100 := by nlinarith
    have hX : 523 / 100 ≤ d ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hμ3) (show (0 : ℝ) ≤ 1612 / 1000 - μ by linarith)]
    have hd3 : 22865 / 10000 ≤ d := by nlinarith
    have hw3 : 2658 / 1000 ≤ w - 1 := by nlinarith
    nlinarith [mul_le_mul (show (199 / 100 : ℝ) ≤ d ^ 2 - 2 - 2 * μ by linarith) hw3 (by norm_num)
      (by linarith)]

/-- **The obstruction.** Two graphs with a weighted twist have no translate of W10.9 above chains
to an odd depth `n ≥ 3` in which one of two one-by-one blocks has its weight identity. -/
theorem false_of_isWeedTenNine (hW : IsWeightedTwist D T d) (hd : 0 < d) (h5 : 5 < d ^ 2)
    (h21 : d ^ 2 ≤ 21 / 4) {n : ℕ} (hn : 3 ≤ n) {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) {v : TenNineVertices V V'}
    (hv : IsWeedTenNine D n (c n) v)
    (hsq : G.wt v.U₀ * G'.wt v.T₁ = G.wt v.S₂ * G.wt v.S₁ ∨
      G'.wt v.V₂ * G.wt v.R₀ = G.wt v.S₂ * G.wt v.S₂) : False := by
  have hG := hW.graded
  obtain ⟨hS, hU₁, hA₀, hR, hU, hS₂, hT, hV₂, hV₀, hV₃, hV₅, u₂, u₀, u₃, u₅, hZ₀, hZ₁, hZ₃,
    hZ₂⟩ := wt_weedTenNine hW hv (by linarith)
  set a := G.wt v.A₁ with ha
  set R := G.wt v.R₀ with hRdef
  set U := G.wt v.U₀ with hUdef
  have hRpos : 0 < R := hG.wt_pos _
  have hUpos : 0 < U := hG.wt_pos _
  have hquad : (d ^ 2 - 1) * U * R = (R + U) ^ 2 := by
    rw [← hS₂]
    rcases hsq with h | h
    · rw [hS] at h
      linear_combination d ^ 2 * h - U * hT
    · linear_combination d ^ 2 * h - R * hV₂
  set μ := U / R with hμdef
  have hμR : U = μ * R := (div_mul_cancel₀ _ hRpos.ne').symm
  have hμ0 : 0 < μ := div_pos hUpos hRpos
  have hμ : μ ^ 2 + 1 = (d ^ 2 - 3) * μ := by
    rw [hμR] at hquad
    exact mul_right_cancel₀ (pow_ne_zero 2 hRpos.ne') (by linear_combination -hquad)
  -- the chain
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
  obtain ⟨ρ, hρ, hρ1, hρ2, hu0⟩ := exists_chain_ratio hd h5 h21 i
  have hcu : G.wt (c (i + 3)) = cheb d (i + 3) := hG.wt_chain_eq_cheb hc _ (by omega)
  have hA : G.wt v.A₀ + a = cheb d (i + 4) := by
    have hr := hv.rows₁
    simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at hr
    exact wt_add_wt_eq_cheb hG (by omega) hc (by simpa using hv.level₁.1)
      (fun w => by simp [← hv.level₁.2]) hr.1 hr.2
  rw [hcu] at hA₀ hR
  set u := cheb d (i + 3) with hu
  have hau : d * a = (d * ρ - 1) * u := by linear_combination d * hA - hA₀ + d * hρ
  have hRa : R = μ * a := by
    refine mul_right_cancel₀ hRpos.ne' ?_
    rw [hμR] at hU
    linear_combination R ^ 2 * hμ - μ * R * hU
  obtain ⟨hμ1, hμ2⟩ := ratio_bounds_weedTenNine hd h5 h21 (w := d * ρ)
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hρ1 hd.le)
    (by rw [mul_comm (173 / 100 : ℝ)]; exact mul_le_mul_of_nonneg_left hρ2 hd.le) hμ0 hμ (by
      refine mul_right_cancel₀ (show u ≠ 0 by linarith) ?_
      linear_combination d * hR + (d ^ 2 - 2) * hau - 2 * d * hRa - 2 * μ * hau)
  -- the block
  have r₅ := hv.rows₅
  have r₅' := hv.rows₅'
  have r₆' := hv.rows₆'
  have t₅ := hv.twin₅
  have t₅' := hv.twin₅'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₅ r₅' r₆' t₅ t₅'
  have dS : ∀ z ∈ [v.S₀, v.S₁, v.S₂, v.S₃], G.depth z = i + 3 + 4 := fun z hz =>
    (hv.level₄.2 z).1 hz
  have dU : ∀ z ∈ [v.U₀, v.U₁], G.depth z = i + 3 + 5 := fun z hz => (hv.level₅.2 z).1 hz
  have dV : ∀ z ∈ [v.V₀, v.V₁, v.V₂, v.V₃, v.V₄, v.V₅], G'.depth z = i + 3 + 5 := fun z hz =>
    (hv.level₅'.2 z).1 hz
  have mS₂ := acrossMap_eq_of_matched hv.matched₄.2.2.1
  have mS₁ := acrossMap_eq_of_matched hv.matched₄.2.1
  have ndS := hv.level₄.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ndS
  have hcomm := hG.adj_comm
  have hcomm' := hW.graded'.adj_comm
  refine false_of_decayingBlock hW (j := i + 3 + 4) (e := 0) (B := ![v.S₂, v.S₁])
    (x := ![v.U₀, v.U₁]) (p := ![v.V₂, v.V₃]) (q := ![v.V₀, v.V₅]) (ξ := U)
    ⟨hv.odd.add_even (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩ hd hμ0 hμ hμ1 hμ2
  · exact Fin.forall_fin_two.2 ⟨dS _ (by simp), dS _ (by simp)⟩
  · exact Fin.forall_fin_two.2 ⟨dU _ (by simp), dU _ (by simp)⟩
  · exact Fin.forall_fin_two.2 ⟨dV _ (by simp), dV _ (by simp)⟩
  · exact Fin.forall_fin_two.2 ⟨dV _ (by simp), dV _ (by simp)⟩
  · have hne : v.U₀ ≠ v.U₁ := by simpa using hv.level₅.1
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> exact absurd hab (by first
      | exact hne | exact hne.symm)
  · intro z hz
    have := (hv.level₅.2 z).2 hz
    simpa [Fin.exists_fin_two] using this
  · intro k z hz
    have hz' := (hv.level₄.2 z).2 hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl | rfl | rfl <;> fin_cases k <;>
      simp [hcomm v.U₀, hcomm v.U₁, r₅, ndS, Ne.symm]
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [mS₂, mS₁, r₅']
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [mS₂, mS₁, r₅']
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [mS₂, mS₁, r₅', t₅']
  · intro k y hy hne
    have hy' := (hv.level₅'.2 y).2 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;>
      simp [mS₂, mS₁, r₅', t₅'] at hne ⊢
  · intro y hy hout
    have hy' := (hv.level₅'.2 y).2 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    refine (hW.graded'.up_eq_zero_iff y).2 fun z hz => ?_
    have hz' := (hv.level₆'.2 z).2 (by rw [hz, hy])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl (hout 0).2
    · rcases hz' with rfl | rfl | rfl | rfl <;> simp [r₆']
    · exact absurd rfl (hout 0).1
    · exact absurd rfl (hout 1).1
    · rcases hz' with rfl | rfl | rfl | rfl <;> simp [r₆']
    · exact absurd rfl (hout 1).2
  · intro k
    fin_cases k <;> simp [t₅']
  · intro k
    fin_cases k <;> simp [t₅]
  · exact Fin.forall_fin_two.2 ⟨rfl, hU₁⟩
  · exact Fin.forall_fin_two.2 ⟨hV₂, hV₃⟩
  · exact Fin.forall_fin_two.2 ⟨by
      change μ * d ^ 2 * G'.wt v.V₀ = _
      linear_combination μ * hV₀ - hμR, by
      change μ * d ^ 2 * G'.wt v.V₅ = _
      linear_combination μ * hV₅ - hμR⟩
  · exact Fin.forall_fin_two.2 ⟨by
      change d * G'.up v.V₂ = _
      rw [u₂, hZ₀, hμR]
      linear_combination -R * hμ, by
      change d * G'.up v.V₃ = _
      rw [u₃, hZ₃, hμR]
      linear_combination -R * hμ⟩
  · exact Fin.forall_fin_two.2 ⟨by
      change d * G'.up v.V₀ = _
      rw [u₀, hZ₁], by
      change d * G'.up v.V₅ = _
      rw [u₅, hZ₂]⟩

/-- The vertices of a truncation that has the weed past `r` chain edges. -/
theorem exists_isWeedTenNine {m r : ℕ} {kv : ℕ → List V} {kv' : ℕ → List V'}
    {c : ℕ → V} (hc : G.IsChainOf (m + r + 1) c)
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedTenNineTail)) :
    ∃ v, IsWeedTenNine D (m + r) (c (m + r)) v := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedTenNineTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedTenNineTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  have hodd : Odd (m + r) :=
    Nat.not_even_iff_odd.1 (Nat.even_add_one.1 (show Even (m + r + 1) from heven))
  obtain ⟨g₁, -, p₁, -⟩ := h.rows_tail (i := 0) (by simp [weedTenNineTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 1) (by simp [weedTenNineTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 2) (by simp [weedTenNineTail])
  obtain ⟨g₄, g₄', p₄, p₄'⟩ := h.rows_tail (i := 3) (by simp [weedTenNineTail])
  obtain ⟨g₅, g₅', p₅, p₅'⟩ := h.rows_tail (i := 4) (by simp [weedTenNineTail])
  obtain ⟨g₆, g₆', p₆, p₆'⟩ := h.rows_tail (i := 5) (by simp [weedTenNineTail])
  obtain ⟨q₃, q₃'⟩ := h.twinList_tail (i := 2) (by simp [weedTenNineTail]) (he.add even_two)
  obtain ⟨q₅, q₅'⟩ := h.twinList_tail (i := 4) (by simp [weedTenNineTail])
    (he.add (show Even 4 by decide))
  have m₂ := h.matched_tail (i := 1) (by simp [weedTenNineTail]) he.add_one
  have m₄ := h.matched_tail (i := 3) (by simp [weedTenNineTail])
    (he.add_odd (show Odd 3 by decide))
  have m₆ := h.matched_tail (i := 5) (by simp [weedTenNineTail])
    (he.add_odd (show Odd 5 by decide))
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, show r + 4 + 1 = r + 5 from rfl,
    show r + 5 + 1 = r + 6 from rfl, weedTenNineTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
    LevelUnits.rightUnits, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    unitRows, List.cons_append, List.nil_append, List.append_nil]
    at g₁ g₂ g₂' g₃ g₃' g₄ g₄' g₅ g₅' g₆ g₆' p₁ p₂ p₂' p₃ p₃' p₄ p₄' p₅ p₅' p₆ p₆'
      q₃ q₃' q₅ q₅' m₂ m₄ m₆
  have four : ∀ {W : Type _} {l : List W}, l.length = 4 → ∃ a b e f, l = [a, b, e, f] := by
    intro W l hl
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
  obtain ⟨U₀, U₁, hU⟩ := List.length_eq_two.1
    (show (kv (r + 5)).length = 2 by simpa using congrArg List.length p₅)
  obtain ⟨V₀, V₁, V₂, V₃, V₄, V₅, hV⟩ : ∃ a b e f g k, kv' (r + 5) = [a, b, e, f, g, k] := by
    have hl : (kv' (r + 5)).length = 6 := by simpa using congrArg List.length p₅'
    match kv' (r + 5), hl with
    | [a, b, e, f, g, k], _ => exact ⟨a, b, e, f, g, k, rfl⟩
  obtain ⟨Z₀, Z₁, Z₂, Z₃, hZ⟩ := four
    (show (kv (r + 6)).length = 4 by simpa using congrArg List.length p₆)
  obtain ⟨Z₀', Z₁', Z₂', Z₃', hZ'⟩ := four'
    (show (kv' (r + 6)).length = 4 by simpa using congrArg List.length p₆')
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
  rw [hU] at g₅ p₅ p₆ q₅
  rw [hV] at g₅' p₅' p₆' q₅'
  rw [hZ] at g₆ p₆ m₆
  rw [hZ'] at g₆' p₆' m₆
  rw [levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))] at p₁
  exact ⟨⟨A₀, A₁, Q₀, Q₁, R₀, R₁, S₀, S₁, S₂, S₃, U₀, U₁, Z₀, Z₁, Z₂, Z₃, Q₀', Q₁',
      T₀, T₁, T₂, T₃, S₀', S₁', S₂', S₃', V₀, V₁, V₂, V₃, V₄, V₅, Z₀', Z₁', Z₂', Z₃'⟩,
    ⟨hodd, g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₂', g₃', g₄', g₅', g₆',
      p₁, p₂, p₃, p₄, p₅, p₆, p₃', p₄', p₅', p₆',
      q₃, q₃', q₅, q₅', ⟨m₂ (Q₀, Q₀') (by simp), m₂ (Q₁, Q₁') (by simp)⟩,
      ⟨m₄ (S₀, S₀') (by simp), m₄ (S₁, S₁') (by simp), m₄ (S₂, S₂') (by simp),
        m₄ (S₃, S₃') (by simp)⟩,
      ⟨m₆ (Z₀, Z₀') (by simp), m₆ (Z₁, Z₁') (by simp), m₆ (Z₂, Z₂') (by simp),
        m₆ (Z₃, Z₃') (by simp)⟩⟩⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The two graphs of a standard λ-lattice have a weighted twist. -/
theorem isWeightedTwist_depthMatching (hst : L.IsStandard) :
    IsWeightedTwist (depthMatching L hst) (twistedAdj L) L.modulus where
  graded := L.isGraded_wgraph hst
  graded' := L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  twist := isTwist_twistedAdj hst
  wt_left v := wt_depthMatching_left hst _ ⟨v, rfl⟩
  wt_right v := wt_depthMatching_right hst _ ⟨v, rfl⟩
  wt_matched _ _ h := h.wt_eq fun _ hn => wt_depthMatching_across hst hn

/-- One one-by-one block of the weed, when its first graph is the principal graph. -/
theorem wt_mul_wt_weedTenNine (hst : L.IsStandard) {n : ℕ} {c : L.PrincipalVertex}
    {v : TenNineVertices L.PrincipalVertex L.dual.PrincipalVertex}
    (hv : IsWeedTenNine (depthMatching L hst) n c v) :
    L.wgraph.wt v.U₀ * L.dual.wgraph.wt v.T₁ = L.wgraph.wt v.S₂ * L.wgraph.wt v.S₁ := by
  classical
  have hW := isWeightedTwist_depthMatching hst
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
  obtain ⟨m₀, m₁, m₂, m₃⟩ := hv.matched₄
  have dR : ∀ u ∈ [v.R₀, v.R₁], L.wgraph.depth u = n + 3 := fun u hu => (hv.level₃.2 u).1 hu
  have dU : ∀ u ∈ [v.U₀, v.U₁], L.wgraph.depth u = n + 5 := fun u hu => (hv.level₅.2 u).1 hu
  have dS : ∀ u ∈ [v.S₀, v.S₁, v.S₂, v.S₃], L.wgraph.depth u = n + 4 := fun u hu =>
    (hv.level₄.2 u).1 hu
  have dT : L.dual.wgraph.depth v.T₁ = n + 3 := (hv.level₃'.2 _).1 (by simp)
  have dC : L.dual.wgraph.depth v.S₁' = n + 4 := (hv.level₄'.2 _).1 (by simp)
  have hright : ∀ z z', (depthMatching L hst).Matched z z' → L.wgraph.depth z = n + 4 →
      twistedAdj L v.T₁ z = L.dual.wgraph.adj z' v.T₂ := fun z z' hm hz => by
    rw [hW.twist.twist_right z z' v.T₁ hm (dT ▸ he)
      (Or.inr (by rw [hm.depth.1, hz, dT])), t₃'.2.1]
  have hleft : ∀ w, L.wgraph.depth w = n + 3 ∨ L.wgraph.depth w = n + 5 →
      twistedAdj L v.S₁' w = L.wgraph.adj ((depthMatching L hst).leftMap w) v.S₁ := fun w hw =>
    hW.twist.twist_left v.S₁ v.S₁' w m₁ (by rcases hw with h | h <;> rw [h] <;> assumption)
      (by rw [dS v.S₁ (by simp)]; omega)
  have hcomm := hW.graded.adj_comm
  have hcomm' := hW.graded'.adj_comm
  rw [← hW.wt_matched _ _ m₁]
  refine wt_mul_wt_eq_of_oneByOne L (k := n + 3) dT (dS v.S₂ (by simp)) dC (dU v.U₀ (by simp))
    ?_ ?_ ?_ ?_ (L.wgraph.level (n + 4) ∪ L.wgraph.level (n + 2)) (fun x hx => ?_) ?_ ?_ ?_
  · rw [hright _ _ m₂ (dS _ (by simp)), hcomm', r₄'.2.2.1.2.2.1]
    exact one_ne_zero
  · rw [r₄'.2.1.2.1]
    exact one_ne_zero
  · rw [r₅.1.2.2.1]
    exact one_ne_zero
  · rw [hleft _ (Or.inr (dU _ (by simp))), t₅.1, hcomm, r₅.2.2.1]
    exact one_ne_zero
  · rw [Finset.mem_union, hW.graded.mem_level, hW.graded.mem_level]
    exact hx.imp id fun h => Nat.succ_injective h.symm
  · rw [Finset.sum_eq_single v.S₂ (fun x hxF hne => ?_) (fun h => absurd
      (Finset.mem_union_left _ (hW.graded.mem_level.2 (dS _ (by simp)))) h),
      hright _ _ m₂ (dS _ (by simp)), r₅.1.2.2.1, hcomm', r₄'.2.2.1.2.2.1]
    by_cases hx : L.wgraph.depth x = n + 4
    · have hx' := (hv.level₄.2 x).2 hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · rw [r₅.1.1, mul_zero]
      · rw [r₅.1.2.1, mul_zero]
      · exact absurd rfl hne
      · rw [r₅.1.2.2.2, mul_zero]
    · rw [adj_eq_zero_of_not_next L (v := x) (w := v.U₀)
        (by
          rw [Finset.mem_union, hW.graded.mem_level, hW.graded.mem_level] at hxF
          have := hxF.resolve_left hx
          have := dU v.U₀ (by simp)
          rintro (h | h) <;> omega), mul_zero]
  · intro w hw hne _
    have hw' := (hv.level₅.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · rfl
    · exact absurd r₅.2.2.2.1 hne
  · intro w hw hne
    have hw' := (hv.level₃.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rw [hleft w (Or.inl hw)]
    rcases hw' with rfl | rfl
    · rw [t₃.1, r₄.2.1.1]
    · exact absurd (by rw [hcomm]; exact r₄.2.2.1.2) hne

/-- One one-by-one block of the weed, when its second graph is the principal graph. -/
theorem wt_mul_wt_weedTenNine_exchange (hst : L.IsStandard) {n : ℕ}
    {c : L.dual.PrincipalVertex}
    {v : TenNineVertices L.dual.PrincipalVertex L.PrincipalVertex}
    (hv : IsWeedTenNine (depthMatching L hst).exchange n c v) :
    L.wgraph.wt v.V₂ * L.dual.wgraph.wt v.R₀ =
      L.dual.wgraph.wt v.S₂ * L.dual.wgraph.wt v.S₂ := by
  classical
  have hW := isWeightedTwist_depthMatching hst
  have hW' := hW.exchange
  have he : Even (n + 3) := hv.odd.add_odd (by decide)
  have he' : Even (n + 5) := hv.odd.add_odd (by decide)
  have r₄ := hv.rows₄
  have r₅' := hv.rows₅'
  have r₄' := hv.rows₄'
  have t₃ := hv.twin₃
  have t₃' := hv.twin₃'
  have t₅' := hv.twin₅'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₄ r₅' r₄' t₃ t₃' t₅'
  obtain ⟨m₀, m₁, m₂, m₃⟩ := hv.matched₄
  have dV : ∀ u ∈ [v.V₀, v.V₁, v.V₂, v.V₃, v.V₄, v.V₅], L.wgraph.depth u = n + 5 :=
    fun u hu => (hv.level₅'.2 u).1 hu
  have dS : L.dual.wgraph.depth v.S₂ = n + 4 := (hv.level₄.2 _).1 (by simp)
  have dA : L.wgraph.depth v.S₂' = n + 4 := (hv.level₄'.2 _).1 (by simp)
  have dR : L.dual.wgraph.depth v.R₀ = n + 3 := (hv.level₃.2 _).1 (by simp)
  have hright : ∀ z' z, (depthMatching L hst).exchange.Matched z' z →
      L.dual.wgraph.depth z' = n + 4 →
      twistedAdj L v.R₀ z = L.dual.wgraph.adj v.R₀ z' := fun z' z hm hz => by
    have h := hW'.twist.twist_left z' z v.R₀ hm (dR ▸ he) (Or.inr (by rw [hz, dR]))
    rwa [t₃.1] at h
  have hleft : ∀ w, L.wgraph.depth w = n + 3 ∨ L.wgraph.depth w = n + 5 →
      twistedAdj L v.S₂ w =
        L.wgraph.adj v.S₂' ((depthMatching L hst).exchange.rightMap w) := fun w hw =>
    hW'.twist.twist_right v.S₂ v.S₂' w m₂ (by rcases hw with h | h <;> rw [h] <;> assumption)
      (by rw [dA]; omega)
  have hcomm := hW.graded'.adj_comm
  have hcomm' := hW.graded.adj_comm
  have hsq := wt_mul_wt_eq_of_oneByOne L (k := n + 3) (v := v.R₀) (c := v.S₂) (a := v.S₂')
    (u := v.V₂) dR dA dS (dV _ (by simp)) ?_ ?_ ?_ ?_
    (L.wgraph.level (n + 4) ∪ L.wgraph.level (n + 2)) (fun x hx => ?_) ?_ ?_ ?_
  · rw [hsq, ← hW'.wt_matched _ _ m₂]
  · rw [hright _ _ m₂ dS, r₄.2.2.1.1]
    exact one_ne_zero
  · rw [r₄.2.2.1.1]
    exact one_ne_zero
  · rw [r₅'.2.2.1.2.2.1]
    exact one_ne_zero
  · rw [hleft _ (Or.inr (dV _ (by simp))), t₅'.2.2.1, r₅'.2.2.1.2.2.1]
    exact one_ne_zero
  · rw [Finset.mem_union, hW.graded.mem_level, hW.graded.mem_level]
    exact hx.imp id fun h => Nat.succ_injective h.symm
  · rw [Finset.sum_eq_single v.S₂' (fun x hxF hne => ?_) (fun h => absurd
      (Finset.mem_union_left _ (hW.graded.mem_level.2 dA)) h),
      hright _ _ m₂ dS, r₄.2.2.1.1, r₅'.2.2.1.2.2.1]
    by_cases hx : L.wgraph.depth x = n + 4
    · have hx' := (hv.level₄'.2 x).2 hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · rw [r₅'.2.2.1.1, mul_zero]
      · rw [r₅'.2.2.1.2.1, mul_zero]
      · exact absurd rfl hne
      · rw [r₅'.2.2.1.2.2.2, mul_zero]
    · rw [adj_eq_zero_of_not_next L (v := x) (w := v.V₂)
        (by
          rw [Finset.mem_union, hW.graded.mem_level, hW.graded.mem_level] at hxF
          have := hxF.resolve_left hx
          have := dV v.V₂ (by simp)
          rintro (h | h) <;> omega), mul_zero]
  · intro w hw hne hne'
    have hw' := (hv.level₅'.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rw [hleft w (Or.inr hw)] at hne'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd r₅'.1.2.2.1 hne
    · exact absurd (by rw [t₅'.2.1]; exact r₅'.1.2.2.1) hne'
    · rfl
    · exact absurd r₅'.2.2.2.1.2.2.1 hne
    · exact absurd r₅'.2.2.2.2.1.2.2.1 hne
    · exact absurd r₅'.2.2.2.2.2.2.2.1 hne
  · intro w hw hne
    have hw' := (hv.level₃'.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rw [hleft w (Or.inl hw)]
    rcases hw' with rfl | rfl | rfl | rfl
    · exact absurd (by rw [hcomm']; exact r₄'.2.2.1.1) hne
    · exact absurd (by rw [hcomm']; exact r₄'.2.2.1.2.1) hne
    · rw [t₃'.2.2.1, hcomm', r₄'.2.2.1.2.1]
    · exact absurd (by rw [hcomm']; exact r₄'.2.2.1.2.2.2) hne

/-- **Soundness of the test.** -/
theorem false_of_weedTenNineDead (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedTenNineDead r s = true) : False := by
  simp only [weedTenNineDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs | hs⟩ := hdead
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨v, hv⟩ := exists_isWeedTenNine hc hkv
    exact false_of_isWeedTenNine (isWeightedTwist_depthMatching hst) L.modulus_pos h5 h21
      (by omega) hc hv (Or.inl (wt_mul_wt_weedTenNine hst hv))
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨v, hv⟩ := exists_isWeedTenNine hc' hkv
    exact false_of_isWeedTenNine (isWeightedTwist_depthMatching hst).exchange L.modulus_pos h5
      h21 (by omega) hc' hv (Or.inr (wt_mul_wt_weedTenNine_exchange hst hv))

end FarTopology.Subf
