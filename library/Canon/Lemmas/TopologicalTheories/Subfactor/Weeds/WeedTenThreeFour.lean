import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedFFour
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Mathlib.Tactic.LinearCombination

/-!
# The graph of W10.3 and W10.4 at the fourth depth

Let the principal graph of a standard λ-lattice be a chain to depth `3` that forks into `a`, `b`
at depth `4`, each with one neighbour `A`, `B` at depth `5`; these have the children `Ta`, `Tm` and
`Tm`, `Tb`, and only `Tb` has a vertex `W` above it. If `a` is its own dual, the products with `a`
commute with the adjacency only for seven forms of `a * a`, and none of them has the weight of
`a * a` when the squared modulus is in `(5, 21 / 4]` and `A` has the weight that the graph with a
univalent branch gives it.

## Main definitions

* `FarTopology.Subf.IsWeedTenThreeFour`: the graph up to depth `7`.

## Main results

* `FarTopology.Subf.IsWeedTenThreeFour.square_cases`: the seven forms of `a * a`.
* `FarTopology.Subf.false_of_weedTenThree_four`: there is no such lattice.
-/

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- The weights exclude the seven forms of the square at the fourth depth: `X` is the squared
modulus, `X - 2 + k` and `X - 2 + m - k` are the weights of `a`, `b`, and `h` says that nothing
above `W` has negative weight. -/
theorem weedTenThree_four_bounds {X k m : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4)
    (hk : (X - 2) * k = X ^ 2 - 4 * X + 3) (hm : m = X ^ 2 - 5 * X + 5)
    (h : X * (m - k) ≤ (X - 1) * ((X - 1) * (m - k) - (X - 2) - m)) {β p q s : ℕ}
    (hc : p = 1 ∧ q = 1 ∧ s = 1 ∧ β ≤ 1 ∨ p = 0 ∧ q = 1 ∧ s = 2 ∧ β ≤ 1 ∨
      p = 0 ∧ q = 2 ∧ s = 0 ∧ β ≤ 2) :
    X + β * (X - 2 + m - k) + (3 - β) * (X - 2 + k) + p * k + q * m +
      s * ((X - 1) * (m - k) - (X - 2) - m) ≠ (X - 2 + k) ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, X = 5 + t := ⟨X - 5, by ring⟩
  subst hm
  intro he
  have key : (t + 3) ^ 2 * (5 + t + (β + q + s * (t + 4 - 1)) * ((5 + t) ^ 2 - 5 * (5 + t) + 5) +
      (3 - s) * (t + 3)) + (t + 3) * (3 - 2 * β + p - s * (t + 4)) *
        ((5 + t) ^ 2 - 4 * (5 + t) + 3) -
      ((t + 3) ^ 2 + ((5 + t) ^ 2 - 4 * (5 + t) + 3)) ^ 2 = 0 := by
    linear_combination (t + 3) ^ 2 * he - ((t + 3) * (3 - 2 * β + p - s * (t + 4)) -
      ((t + 3) * k + ((5 + t) ^ 2 - 4 * (5 + t) + 3) + 2 * (t + 3) ^ 2)) * hk
  have hup : 0 ≤ t ^ 5 + 13 * t ^ 4 + 61 * t ^ 3 + 120 * t ^ 2 + 75 * t - 19 :=
    le_of_le_of_eq (mul_nonneg (show (0 : ℝ) ≤ t + 3 by linarith) (sub_nonneg.2 h))
      (by linear_combination (5 + t - (4 + t) ^ 2) * hk)
  have h0 : 0 < t := by linarith
  have hp : ∀ n : ℕ, t ^ n ≤ (1 / 4) ^ n := fun n => pow_le_pow_left₀ h0.le (by linarith) n
  have h2 := pow_pos h0 2
  have h3 := pow_pos h0 3
  have h4 := pow_pos h0 4
  have h5' := pow_pos h0 5
  rcases hc with ⟨rfl, rfl, rfl, hb⟩ | ⟨rfl, rfl, rfl, hb⟩ | ⟨rfl, rfl, rfl, hb⟩ <;>
    interval_cases β <;> push_cast at key <;>
    linarith [hp 2, hp 3, hp 4, hp 5]

/-- The linear relations between the products with `a` leave seven forms of the square; the
letters are the multiplicities, primed for the product with `b`. -/
theorem weedTenThree_square_arith
    {γ γ' α α' β β' p p' q q' s s' A₁ B₁ A₃ B₃ AA AB BA BB WA u₀ u₂ v₀ v₂ x₁ y₁ x₂ y₂ x₃ g₁ g₂
      g₃ h₁ h₂ h₃ : ℕ}
    (t2 : 1 + γ + γ' = 3) (ta : 1 + α + α' = 4) (tb : 1 + β + β' = 4) (tTa : 1 + p + p' = 2)
    (tTm : 1 + q + q' = 4) (tTb : 0 + s + s' = 2)
    (a1 : 1 + A₁ = 1 + γ) (a3 : 2 + A₃ = γ + (α + β)) (aA : 2 + AA = α + (p + q))
    (aB : 2 + AB = β + (q + s)) (b1 : 1 + B₁ = 0 + γ') (b3 : 2 + B₃ = γ' + (α' + β'))
    (bA : 2 + BA = α' + (p' + q')) (bB : 2 + BB = β' + (q' + s'))
    (A0 : 1 + (u₀ + v₀) = A₁) (A2 : γ + (u₂ + v₂) = A₁ + A₃) (Aa : α + (x₁ + x₂) = A₃ + AA)
    (Ab : β + (y₁ + y₂) = A₃ + AB) (ATm : q + (h₁ + h₂) = AA + AB)
    (ATa : p + (g₁ + g₂) = AA) (BTm : q' + (h₂ + h₃) = BA + BB)
    (Ba : α' + (x₂ + x₃) = B₃ + BA) (Ta1 : A₁ = u₀ + u₂) (Ta3 : A₃ = u₂ + (x₁ + y₁))
    (Tm1 : A₁ + B₁ = v₀ + v₂) (Tm3 : A₃ + B₃ = v₂ + (x₂ + y₂))
    (TmA : AA + BA = x₂ + (g₂ + h₂)) (TbA : BA + WA = x₃ + (g₃ + h₃)) (WTa : g₃ ≤ WA) :
    γ = 1 ∧ α + β = 3 ∧ (p = 1 ∧ q = 1 ∧ s = 1 ∧ β ≤ 1 ∨ p = 0 ∧ q = 1 ∧ s = 2 ∧ β ≤ 1 ∨
      p = 0 ∧ q = 2 ∧ s = 0 ∧ β ≤ 2) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      γ = 1 ∧ γ' = 1 ∧ A₁ = 1 ∧ B₁ = 0 ∧ u₀ = 0 ∧ v₀ = 0 := by
    clear * - t2 a1 b1 A0
    omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ : u₂ = 1 ∧ v₂ = 1 ∧ A₃ = 2 ∧ B₃ = 2 := by
    clear * - A2 Ta1 Tm1 ta tb a3 b3
    omega
  have hp : p + 2 * q + s = 4 := by linarith
  have hh : BA ≤ x₃ + h₃ := by linarith
  have hβ : β ≤ q := by
    have : 5 ≤ 2 * (α + q) := by linarith
    have : α + β = 3 := by linarith
    omega
  clear * - a3 hp hβ tTa tTb
  omega

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The principal graph is a chain up to depth `3` and the graph of W10.3 and W10.4 without a
univalent branch from depth `4` to `7`. -/
structure IsWeedTenThreeFour (L : LambdaLattice 𝔄) (c : ℕ → L.PrincipalVertex)
    (a b A B Ta Tm Tb W : L.PrincipalVertex) : Prop where
  /-- The chain up to depth `3`. -/
  chain : L.wgraph.IsChainOf 4 c
  /-- The depth `4`. -/
  four : IsLevelList L.wgraph 4 [a, b]
  /-- The depth `5`. -/
  five : IsLevelList L.wgraph 5 [A, B]
  /-- The depth `6`. -/
  six : IsLevelList L.wgraph 6 [Ta, Tm, Tb]
  /-- The depth `7`. -/
  seven : IsLevelList L.wgraph 7 [W]
  /-- The edges from depth `3`. -/
  rows_four : L.wgraph.adj (c 3) a = 1 ∧ L.wgraph.adj (c 3) b = 1
  /-- The edges from depth `4`. -/
  rows_five : L.wgraph.adj a A = 1 ∧ L.wgraph.adj b A = 0 ∧ L.wgraph.adj a B = 0 ∧
    L.wgraph.adj b B = 1
  /-- The edges from depth `5`. -/
  rows_six : L.wgraph.adj A Ta = 1 ∧ L.wgraph.adj B Ta = 0 ∧ L.wgraph.adj A Tm = 1 ∧
    L.wgraph.adj B Tm = 1 ∧ L.wgraph.adj A Tb = 0 ∧ L.wgraph.adj B Tb = 1
  /-- The edges from depth `6`. -/
  rows_seven : L.wgraph.adj Ta W = 0 ∧ L.wgraph.adj Tm W = 0 ∧ L.wgraph.adj Tb W = 1

namespace IsWeedTenThreeFour

variable {c : ℕ → L.PrincipalVertex} {a b A B Ta Tm Tb W : L.PrincipalVertex}

/-- The depths of the named vertices. -/
theorem depths (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) :
    ((c 0).1 = 0 ∧ (c 1).1 = 1 ∧ (c 2).1 = 2 ∧ (c 3).1 = 3) ∧ (a.1 = 4 ∧ b.1 = 4) ∧
      (A.1 = 5 ∧ B.1 = 5) ∧ (Ta.1 = 6 ∧ Tm.1 = 6 ∧ Tb.1 = 6) ∧ W.1 = 7 :=
  ⟨⟨(h.chain.1 0 (by omega)).1, (h.chain.1 1 (by omega)).1, (h.chain.1 2 (by omega)).1,
    (h.chain.1 3 (by omega)).1⟩, ⟨(h.four.2 a).1 (by simp), (h.four.2 b).1 (by simp)⟩,
    ⟨(h.five.2 A).1 (by simp), (h.five.2 B).1 (by simp)⟩,
    ⟨(h.six.2 Ta).1 (by simp), (h.six.2 Tm).1 (by simp), (h.six.2 Tb).1 (by simp)⟩,
    (h.seven.2 W).1 (by simp)⟩

/-- The lists in which the neighbours of the vertices of depths up to `6` are. -/
theorem nbr (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) :
    (∀ z, L.wgraph.adj (c 0) z ≠ 0 → z ∈ [c 1]) ∧
      (∀ z, L.wgraph.adj (c 1) z ≠ 0 → z ∈ [c 0, c 2]) ∧
      (∀ z, L.wgraph.adj (c 2) z ≠ 0 → z ∈ [c 1, c 3]) ∧
      (∀ z, L.wgraph.adj (c 3) z ≠ 0 → z ∈ [c 2, a, b]) ∧
      (∀ x : L.PrincipalVertex, x.1 = 4 → ∀ z, L.wgraph.adj x z ≠ 0 → z ∈ [c 3, A, B]) ∧
      (∀ x : L.PrincipalVertex, x.1 = 5 → ∀ z, L.wgraph.adj x z ≠ 0 →
        z ∈ [a, b, Ta, Tm, Tb]) ∧
      ∀ x : L.PrincipalVertex, x.1 = 6 → ∀ z, L.wgraph.adj x z ≠ 0 → z ∈ [A, B, W] := by
  obtain ⟨⟨d0, d1, d2, d3⟩, -⟩ := h.depths
  have hne : ∀ {x z : L.PrincipalVertex}, L.wgraph.adj x z ≠ 0 →
      z.1 = x.1 + 1 ∨ x.1 = z.1 + 1 := fun {x z} hxz => by
    by_contra hn
    exact hxz (adj_eq_zero_of_not_next L fun h' => hn h'.symm)
  have uC : ∀ k, k < 4 → ∀ z : L.PrincipalVertex, z.1 = k → z = c k :=
    fun k hk => (h.chain.1 k hk).2
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun x hx z hz => ?_,
    fun x hx z hz => ?_, fun x hx z hz => ?_⟩ <;>
    rcases hne hz with e | e
  · simp [uC 1 (by omega) z (by omega)]
  · omega
  · simp [uC 2 (by omega) z (by omega)]
  · simp [uC 0 (by omega) z (by omega)]
  · simp [uC 3 (by omega) z (by omega)]
  · simp [uC 1 (by omega) z (by omega)]
  · exact List.mem_cons_of_mem _ ((h.four.2 z).2 (show z.1 = 4 by omega))
  · simp [uC 2 (by omega) z (by omega)]
  · exact List.mem_cons_of_mem _ ((h.five.2 z).2 (show z.1 = 5 by omega))
  · simp [uC 3 (by omega) z (by omega)]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((h.six.2 z).2 (show z.1 = 6 by omega)))
  · exact List.mem_append_left [Ta, Tm, Tb] ((h.four.2 z).2 (show z.1 = 4 by omega))
  · exact List.mem_append_right [A, B] ((h.seven.2 z).2 (show z.1 = 7 by omega))
  · exact List.mem_append_left [W] ((h.five.2 z).2 (show z.1 = 5 by omega))

/-- The lists have no repetitions. -/
theorem nodup (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) :
    [c 0, c 2].Nodup ∧ [c 1, c 3].Nodup ∧ [c 2, a, b].Nodup ∧ [c 3, A, B].Nodup ∧
      [a, b, Ta, Tm, Tb].Nodup ∧ [A, B, W].Nodup ∧ [c 1, c 3, A, B].Nodup ∧
      [c 2, a, b, Ta, Tm].Nodup ∧ [c 0, c 2, a, b, Ta, Tm, Tb].Nodup := by
  obtain ⟨⟨d0, d1, d2, d3⟩, -⟩ := h.depths
  have key : ∀ (x : L.PrincipalVertex) (l : List L.PrincipalVertex),
      l.Nodup → (∀ y ∈ l, x.1 < y.1) → (x :: l).Nodup :=
    fun x l hl hxl => List.nodup_cons.2 ⟨fun hm => lt_irrefl _ (hxl x hm), hl⟩
  have d4 : ∀ y ∈ [a, b], y.1 = 4 := fun y hy => (h.four.2 y).1 hy
  have d5 : ∀ y ∈ [A, B], y.1 = 5 := fun y hy => (h.five.2 y).1 hy
  have d6 : ∀ y ∈ [Ta, Tm, Tb], y.1 = 6 := fun y hy => (h.six.2 y).1 hy
  have n46 : [a, b, Ta, Tm, Tb].Nodup :=
    List.nodup_append.2 ⟨h.four.1, h.six.1, fun x hx y hy he => by
      have := d4 x hx
      have := d6 y hy
      rw [he] at *
      omega⟩
  have n246 : [c 2, a, b, Ta, Tm, Tb].Nodup := key _ _ n46 fun y hy => by
    rcases List.mem_append.1 (show y ∈ [a, b] ++ [Ta, Tm, Tb] from hy) with hy | hy
    · have := d4 y hy; omega
    · have := d6 y hy; omega
  have n35 : [c 3, A, B].Nodup := key _ _ h.five.1 fun y hy => by have := d5 y hy; omega
  refine ⟨key _ _ (List.nodup_singleton _) fun y hy => by rw [List.mem_singleton.1 hy]; omega,
    key _ _ (List.nodup_singleton _) fun y hy => by rw [List.mem_singleton.1 hy]; omega,
    key _ _ h.four.1 fun y hy => by have := d4 y hy; omega, n35, n46,
    List.nodup_append.2 ⟨h.five.1, h.seven.1, fun x hx y hy he => ?_⟩,
    key _ _ n35 fun y hy => ?_, n246.sublist (by simp), key _ _ n246 fun y hy => ?_⟩
  · have := d5 x hx
    have : y.1 = 7 := (h.seven.2 y).1 hy
    rw [he] at *
    omega
  · rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · have := d5 y hy; omega
  · rcases List.mem_cons.1 hy with rfl | hy
    · omega
    rcases List.mem_append.1 (show y ∈ [a, b] ++ [Ta, Tm, Tb] from hy) with hy | hy
    · have := d4 y hy; omega
    · have := d6 y hy; omega

/-- The depth of `a` is even. -/
theorem even_branch (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) : Even a.1 :=
  ⟨2, h.depths.2.1.1⟩

/-- The base vertex starts the chain. -/
theorem base_eq (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) : L.wgraph.base = c 0 :=
  (h.chain.1 0 (by omega)).2 _ rfl

/-- A neighbour of a vertex is on every level of its parity that is high enough. -/
theorem mem_level_of_adj {x z : L.PrincipalVertex} (hz : L.wgraph.adj x z ≠ 0) {n t : ℕ}
    (ht : x.1 + 1 + 2 * t = n) : z ∈ L.levelVertices n := by
  by_contra hn
  refine hz (adj_eq_zero_of_not_next L fun h' => hn ?_)
  rcases h' with h' | h'
  · change x.1 = z.1 + 1 at h'
    exact L.mem_levelVertices.2 ⟨t + 1, by omega⟩
  · change z.1 = x.1 + 1 at h'
    exact L.mem_levelVertices.2 ⟨t, by omega⟩

open Classical in
/-- The products of `a` with the vertices of depths `1` and `2`. -/
theorem productCount_low (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) (hst : L.IsStandard) :
    (∀ w ∈ L.levelVertices 5, productCount L a (c 1) w = L.wgraph.adj a w) ∧
      (∀ z ∈ L.levelVertices 6, productCount L a (c 1) z = 0) ∧
      ∀ z ∈ L.levelVertices 6, (if z = a then 1 else 0) + productCount L a (c 2) z =
        L.wgraph.adj (c 3) z + L.wgraph.adj A z := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨da, -⟩, ⟨dA, dB⟩, -⟩ := h.depths
  obtain ⟨n0, n1, -, -, n4, -⟩ := h.nbr
  obtain ⟨k1, -, -, k4, -⟩ := h.nodup
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e01 := h.chain.2 0 (by omega)
  have e12 := h.chain.2 1 (by omega)
  have b0 : ∀ w, productCount L a (c 0) w = if w = a then 1 else 0 := fun w => by
    rw [← h.base_eq, productCount_base h.even_branch]
  have c1v : ∀ w ∈ L.levelVertices 5, productCount L a (c 1) w = L.wgraph.adj a w := fun w hw => by
    have e := sum_adj_mul_productCount hst (v := a) (x := c 0) (w := w) h.even_branch
      (by rwa [da, d0])
    rw [sum_eq_sum_map_of_support (List.nodup_singleton (c 1))
        (fun z hz => n0 z (left_ne_zero_of_mul hz))
        (fun z hz _ => by
          rw [List.mem_singleton.1 hz]
          exact L.mem_levelVertices.2 ⟨0, by omega⟩),
      Finset.sum_eq_single_of_mem a (L.mem_levelVertices.2 ⟨0, by omega⟩)
        (fun z _ hz => by rw [b0, if_neg hz, zero_mul])] at e
    simpa [e01, b0, hsym a] using e
  have c1z : ∀ z ∈ L.levelVertices 6, productCount L a (c 1) z = 0 := fun z hz =>
    productCount_eq_zero fun hm => by
      obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hz
      obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hm
      omega
  refine ⟨c1v, c1z, fun z hz => ?_⟩
  have e := sum_adj_mul_productCount hst (v := a) (x := c 1) (w := z) h.even_branch
    (by rwa [da, d1])
  rw [sum_eq_sum_map_of_support k1 (fun y hy => n1 y (left_ne_zero_of_mul hy))
      (fun y _ hy => mem_level_of_adj (left_ne_zero_of_mul hy) (t := 0) (by omega)),
    sum_eq_sum_map_of_support (f := fun y => productCount L a (c 1) y * L.wgraph.adj y z) k4
      (fun y hy => n4 a da y fun e' => left_ne_zero_of_mul hy ?_)
      (fun y _ hy => by_contra fun hn => left_ne_zero_of_mul hy (productCount_eq_zero hn))] at e
  swap
  · by_cases hl : y ∈ L.levelVertices 5
    · rw [c1v y hl, e']
    · exact productCount_eq_zero (by rwa [da, d1])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0,
    hsym (c 1) (c 0), e01, e12, one_mul, c1v _ (L.mem_levelVertices.2 ⟨1, by omega⟩ :
      c 3 ∈ L.levelVertices 5), c1v _ (L.mem_levelVertices.2 ⟨0, by omega⟩ :
      A ∈ L.levelVertices 5), c1v _ (L.mem_levelVertices.2 ⟨0, by omega⟩ :
      B ∈ L.levelVertices 5), hsym a (c 3), h.rows_four.1, h.rows_five.1, h.rows_five.2.2.1,
    zero_mul] at e
  exact e

/-- The product of `a` with the vertex of depth `3`. -/
theorem productCount_three (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) (hst : L.IsStandard) :
    ∀ w ∈ L.levelVertices 7, productCount L a (c 3) w = L.wgraph.adj (c 2) w +
      L.wgraph.adj b w + L.wgraph.adj Ta w + L.wgraph.adj Tm w := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨da, db⟩, ⟨dA, -⟩, ⟨dTa, dTm, dTb⟩, -⟩ := h.depths
  obtain ⟨-, -, n2, n3, -, n5, -⟩ := h.nbr
  obtain ⟨-, k2, -, -, k46, -, -, kc, -⟩ := h.nodup
  obtain ⟨c1v, -, c2v⟩ := h.productCount_low hst
  obtain ⟨aA, bA, -, -⟩ := h.rows_five
  obtain ⟨ATa, -, ATm, -, ATb, -⟩ := h.rows_six
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e12 := h.chain.2 1 (by omega)
  have e23 := h.chain.2 2 (by omega)
  have hza : ∀ {x z : L.PrincipalVertex}, z.1 ≠ x.1 + 1 → x.1 ≠ z.1 + 1 →
      L.wgraph.adj x z = 0 := fun h₁ h₂ => adj_eq_zero_of_not_next L fun h' => h'.elim h₂ h₁
  have hne : ∀ {x z : L.PrincipalVertex}, x.1 ≠ z.1 → x ≠ z := fun hxz e => hxz (by rw [e])
  intro w hw
  have e := sum_adj_mul_productCount hst (v := a) (x := c 2) (w := w) h.even_branch
    (by rwa [da, d2])
  rw [sum_eq_sum_map_of_support k2 (fun y hy => n2 y (left_ne_zero_of_mul hy))
      (fun y _ hy => mem_level_of_adj (left_ne_zero_of_mul hy) (t := 0) (by omega)),
    sum_eq_sum_map_of_support (f := fun y => productCount L a (c 2) y * L.wgraph.adj y w) kc
      (fun y hy => by
        have hy' := left_ne_zero_of_mul hy
        by_contra hm
        refine hy' ?_
        by_cases hl : y ∈ L.levelVertices 6
        · have := c2v y hl
          have h3 : L.wgraph.adj (c 3) y = 0 := by
            by_contra h'
            have := n3 y h'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this hm
            tauto
          have h5 : L.wgraph.adj A y = 0 := by
            by_contra h'
            have h'' := n5 A dA y h'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h'' hm
            rcases h'' with rfl | rfl | rfl | rfl | rfl
            all_goals tauto
          omega
        · exact productCount_eq_zero (by rwa [da, d2]))
      (fun y _ hy => by_contra fun hn => left_ne_zero_of_mul hy (productCount_eq_zero hn))] at e
  have v2 := c2v (c 2) (L.mem_levelVertices.2 ⟨2, by omega⟩)
  have va := c2v a (L.mem_levelVertices.2 ⟨1, by omega⟩)
  have vb := c2v b (L.mem_levelVertices.2 ⟨1, by omega⟩)
  have vTa := c2v Ta (L.mem_levelVertices.2 ⟨0, by omega⟩)
  have vTm := c2v Tm (L.mem_levelVertices.2 ⟨0, by omega⟩)
  have hab : b ≠ a := by
    have := h.four.1
    simp only [List.nodup_cons, List.mem_singleton] at this
    exact Ne.symm this.1
  rw [if_neg (hne (by omega)), hsym (c 3), e23, hza (x := A) (by omega) (by omega)] at v2
  rw [if_pos rfl, h.rows_four.1, hsym A, aA] at va
  rw [if_neg hab, h.rows_four.2, hsym A, bA] at vb
  rw [if_neg (hne (by omega)), hza (x := c 3) (by omega) (by omega), ATa] at vTa
  rw [if_neg (hne (by omega)), hza (x := c 3) (by omega) (by omega), ATm] at vTm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hsym (c 2) (c 1), e12, e23, one_mul, show productCount L a (c 2) (c 2) = 1 by omega,
    show productCount L a (c 2) a = 1 by omega, show productCount L a (c 2) b = 1 by omega,
    show productCount L a (c 2) Ta = 1 by omega, show productCount L a (c 2) Tm = 1 by omega] at e
  by_cases hl : w ∈ L.levelVertices 5
  · rw [c1v w hl, hsym a] at e
    have := hsym a w
    omega
  · rw [productCount_eq_zero (v := a) (x := c 1) (by rwa [da, d1]),
      show L.wgraph.adj a w = 0 from by_contra fun h' =>
        hl (mem_level_of_adj (x := a) h' (t := 0) (by omega))] at e
    omega

/-- The two products with the branches together. -/
theorem productCount_add (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) (hst : L.IsStandard) :
    ∀ z ∈ L.levelVertices 8,
      productCount L a (c 2) z + productCount L a a z + productCount L a b z =
        L.wgraph.adj (c 1) z + 2 * L.wgraph.adj (c 3) z + 2 * L.wgraph.adj A z +
          2 * L.wgraph.adj B z := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨da, db⟩, ⟨dA, dB⟩, ⟨dTa, dTm, -⟩, dW⟩ := h.depths
  obtain ⟨-, -, n2, n3, n4, -, n6⟩ := h.nbr
  obtain ⟨-, -, k3, -, -, -, kt, -⟩ := h.nodup
  obtain ⟨aA, bA, aB, bB⟩ := h.rows_five
  obtain ⟨ATa, BTa, ATm, BTm, -, -⟩ := h.rows_six
  obtain ⟨TaW, TmW, -⟩ := h.rows_seven
  have c3v := h.productCount_three hst
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e12 := h.chain.2 1 (by omega)
  have e23 := h.chain.2 2 (by omega)
  have hza : ∀ {x z : L.PrincipalVertex}, z.1 ≠ x.1 + 1 → x.1 ≠ z.1 + 1 →
      L.wgraph.adj x z = 0 := fun h₁ h₂ => adj_eq_zero_of_not_next L fun h' => h'.elim h₂ h₁
  intro z hz
  have e := sum_adj_mul_productCount hst (v := a) (x := c 3) (w := z) h.even_branch
    (by rwa [da, d3])
  rw [sum_eq_sum_map_of_support k3 (fun y hy => n3 y (left_ne_zero_of_mul hy))
      (fun y _ hy => mem_level_of_adj (left_ne_zero_of_mul hy) (t := 0) (by omega)),
    sum_eq_sum_map_of_support (f := fun y => productCount L a (c 3) y * L.wgraph.adj y z) kt
      (fun y hy => by
        have hy' := left_ne_zero_of_mul hy
        by_contra hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        refine hy' ?_
        by_cases hl : y ∈ L.levelVertices 7
        · rw [c3v y hl]
          have h2 : L.wgraph.adj (c 2) y = 0 := by_contra fun h' => by
            have := n2 y h'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            tauto
          have h4 : L.wgraph.adj b y = 0 := by_contra fun h' => by
            have := n4 b db y h'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            tauto
          have h6 : L.wgraph.adj Ta y = 0 := by_contra fun h' => by
            have h'' := n6 Ta dTa y h'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h''
            rcases h'' with rfl | rfl | rfl
            all_goals tauto
          have h7 : L.wgraph.adj Tm y = 0 := by_contra fun h' => by
            have h'' := n6 Tm dTm y h'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h''
            rcases h'' with rfl | rfl | rfl
            all_goals tauto
          omega
        · exact productCount_eq_zero (by rwa [da, d3]))
      (fun y _ hy => by_contra fun hn => left_ne_zero_of_mul hy (productCount_eq_zero hn))] at e
  have v1 := c3v (c 1) (L.mem_levelVertices.2 ⟨3, by omega⟩)
  have v3 := c3v (c 3) (L.mem_levelVertices.2 ⟨2, by omega⟩)
  have vA := c3v A (L.mem_levelVertices.2 ⟨1, by omega⟩)
  have vB := c3v B (L.mem_levelVertices.2 ⟨1, by omega⟩)
  rw [hsym (c 2), e12, hza (x := b) (by omega) (by omega), hza (x := Ta) (by omega) (by omega),
    hza (x := Tm) (by omega) (by omega)] at v1
  rw [e23, hsym b, h.rows_four.2, hza (x := Ta) (by omega) (by omega),
    hza (x := Tm) (by omega) (by omega)] at v3
  rw [hza (x := c 2) (by omega) (by omega), bA, hsym Ta, ATa, hsym Tm, ATm] at vA
  rw [hza (x := c 2) (by omega) (by omega), bB, hsym Ta, BTa, hsym Tm, BTm] at vB
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hsym (c 3) (c 2), e23, h.rows_four.1, h.rows_four.2, one_mul, v1, v3, vA, vB,
    zero_add] at e
  omega

/-- The vertices in `a * a`. -/
theorem mem_of_productCount_ne_zero (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W)
    (hst : L.IsStandard) {w : L.PrincipalVertex} (hw : productCount L a a w ≠ 0) :
    w ∈ [c 0, c 2, a, b, Ta, Tm, Tb] := by
  obtain ⟨-, ⟨da, db⟩, ⟨dA, dB⟩, -⟩ := h.depths
  obtain ⟨-, n1, -, n3, -, n5, -⟩ := h.nbr
  have hlev : w ∈ L.levelVertices 8 := by
    by_contra hn
    exact hw (productCount_eq_zero (by rwa [da]))
  have e := h.productCount_add hst w hlev
  by_contra hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have g1 : L.wgraph.adj (c 1) w = 0 := by_contra fun h' => by
    have := n1 w h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    tauto
  have g3 : L.wgraph.adj (c 3) w = 0 := by_contra fun h' => by
    have := n3 w h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    tauto
  have gA : L.wgraph.adj A w = 0 := by_contra fun h' => by
    have := n5 A dA w h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    tauto
  have gB : L.wgraph.adj B w = 0 := by_contra fun h' => by
    have := n5 B dB w h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    tauto
  omega

/-- **The seven forms of `a * a`.** -/
theorem square_cases (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W) (hst : L.IsStandard)
    (ha : (evenDual L hst h.even_branch ⟨a, rfl⟩).1 = a) :
    productCount L a a (c 0) = 1 ∧ productCount L a a (c 2) = 1 ∧
      productCount L a a a + productCount L a a b = 3 ∧
      (productCount L a a Ta = 1 ∧ productCount L a a Tm = 1 ∧ productCount L a a Tb = 1 ∧
          productCount L a a b ≤ 1 ∨
        productCount L a a Ta = 0 ∧ productCount L a a Tm = 1 ∧ productCount L a a Tb = 2 ∧
          productCount L a a b ≤ 1 ∨
        productCount L a a Ta = 0 ∧ productCount L a a Tm = 2 ∧ productCount L a a Tb = 0 ∧
          productCount L a a b ≤ 2) := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨da, db⟩, ⟨dA, dB⟩, ⟨dTa, dTm, dTb⟩, dW⟩ := h.depths
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := h.nbr
  obtain ⟨k1, k2, k3, k4, k5, k6, -, -, -⟩ := h.nodup
  obtain ⟨a3, b3⟩ := h.rows_four
  obtain ⟨aA, bA, aB, bB⟩ := h.rows_five
  obtain ⟨ATa, BTa, ATm, BTm, ATb, BTb⟩ := h.rows_six
  obtain ⟨TaW, TmW, TbW⟩ := h.rows_seven
  obtain ⟨-, -, c2v⟩ := h.productCount_low hst
  have c3v := h.productCount_three hst
  have tot := h.productCount_add hst
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e01 := h.chain.2 0 (by omega)
  have e12 := h.chain.2 1 (by omega)
  have e23 := h.chain.2 2 (by omega)
  have hza : ∀ {x z : L.PrincipalVertex}, z.1 ≠ x.1 + 1 → x.1 ≠ z.1 + 1 →
      L.wgraph.adj x z = 0 := fun h₁ h₂ => adj_eq_zero_of_not_next L fun h' => h'.elim h₂ h₁
  have hne : ∀ {x z : L.PrincipalVertex}, x.1 ≠ z.1 → x ≠ z := fun hxz e => hxz (by rw [e])
  have hab : b ≠ a := by
    have := h.four.1
    simp only [List.nodup_cons, List.mem_singleton] at this
    exact Ne.symm this.1
  have bR : ∀ x ∈ L.levelVertices 4,
      productCount L a x (c 0) = if x = a then 1 else 0 := fun x hx => by
    rw [← h.base_eq, productCount_base_right hst h.even_branch (by rwa [da]), ha]
  have ba := bR a (L.mem_levelVertices.2 ⟨0, by omega⟩)
  have bb := bR b (L.mem_levelVertices.2 ⟨0, by omega⟩)
  rw [if_pos rfl] at ba
  rw [if_neg hab] at bb
  have l6 : ∀ {x : L.PrincipalVertex} (t : ℕ), x.1 + 2 * t = 6 → x ∈ L.levelVertices 6 :=
    fun t ht => L.mem_levelVertices.2 ⟨t, ht⟩
  have l7 : ∀ {x : L.PrincipalVertex} (t : ℕ), x.1 + 2 * t = 7 → x ∈ L.levelVertices 7 :=
    fun t ht => L.mem_levelVertices.2 ⟨t, ht⟩
  have l8 : ∀ {x : L.PrincipalVertex} (t : ℕ), x.1 + 2 * t = 8 → x ∈ L.levelVertices 8 :=
    fun t ht => L.mem_levelVertices.2 ⟨t, ht⟩
  have u0 := c2v (c 0) (l6 3 (by omega))
  have u2 := c2v (c 2) (l6 2 (by omega))
  have ua := c2v a (l6 1 (by omega))
  have ub := c2v b (l6 1 (by omega))
  have uTa := c2v Ta (l6 0 (by omega))
  have uTm := c2v Tm (l6 0 (by omega))
  have uTb := c2v Tb (l6 0 (by omega))
  have v1 := c3v (c 1) (l7 3 (by omega))
  have v3 := c3v (c 3) (l7 2 (by omega))
  have vA := c3v A (l7 1 (by omega))
  have vB := c3v B (l7 1 (by omega))
  have t0 := tot (c 0) (l8 4 (by omega))
  have t2 := tot (c 2) (l8 3 (by omega))
  have ta := tot a (l8 2 (by omega))
  have tb := tot b (l8 2 (by omega))
  have tTa := tot Ta (l8 1 (by omega))
  have tTm := tot Tm (l8 1 (by omega))
  have tTb := tot Tb (l8 1 (by omega))
  simp only [if_true, if_neg hab, if_neg (hne (x := c 0) (z := a) (by omega)),
    if_neg (hne (x := c 2) (z := a) (by omega)), if_neg (hne (x := Ta) (z := a) (by omega)),
    if_neg (hne (x := Tm) (z := a) (by omega)), if_neg (hne (x := Tb) (z := a) (by omega)),
    hsym (c 1) (c 0), hsym (c 3) (c 2), hsym (c 2) (c 1), hsym A a, hsym A b, hsym B a, hsym B b,
    hsym b (c 3), hsym Ta A, hsym Ta B, hsym Tm A, hsym Tm B, e01, e12, e23, a3, b3, aA, bA, aB,
    bB, ATa, BTa, ATm, BTm, ATb, BTb,
    hza (x := c 3) (z := c 0) (by omega) (by omega), hza (x := A) (z := c 0) (by omega) (by omega),
    hza (x := B) (z := c 0) (by omega) (by omega), hza (x := A) (z := c 2) (by omega) (by omega),
    hza (x := B) (z := c 2) (by omega) (by omega), hza (x := c 1) (z := a) (by omega) (by omega),
    hza (x := c 1) (z := b) (by omega) (by omega), hza (x := c 1) (z := Ta) (by omega) (by omega),
    hza (x := c 1) (z := Tm) (by omega) (by omega), hza (x := c 1) (z := Tb) (by omega) (by omega),
    hza (x := c 3) (z := Ta) (by omega) (by omega), hza (x := c 3) (z := Tm) (by omega) (by omega),
    hza (x := c 3) (z := Tb) (by omega) (by omega), hza (x := b) (z := c 1) (by omega) (by omega),
    hza (x := Ta) (z := c 1) (by omega) (by omega), hza (x := Tm) (z := c 1) (by omega) (by omega),
    hza (x := Ta) (z := c 3) (by omega) (by omega), hza (x := Tm) (z := c 3) (by omega) (by omega),
    hza (x := c 2) (z := A) (by omega) (by omega), hza (x := c 2) (z := B) (by omega) (by omega),
    Nat.mul_zero, mul_one, add_zero, zero_add]
    at u0 u2 ua ub uTa uTm uTb v1 v3 vA vB t0 t2 ta tb tTa tTm tTb
  have step : ∀ (x w : L.PrincipalVertex) (t : ℕ) (lx lw : List L.PrincipalVertex),
      w.1 + 2 * t = 4 + x.1 + 1 → lx.Nodup → (∀ z, L.wgraph.adj x z ≠ 0 → z ∈ lx) → lw.Nodup →
      (∀ z, L.wgraph.adj w z ≠ 0 → z ∈ lw) →
      (lx.map fun y => L.wgraph.adj x y * productCount L a y w).sum =
        (lw.map fun z => productCount L a x z * L.wgraph.adj w z).sum := fun x w t lx lw e =>
    sum_map_adj_mul_productCount hst h.even_branch (t := t) (by omega)
  have a1 := step a (c 1) 4 _ _ (by omega) k4 (n4 a da) k1 n1
  have a3' := step a (c 3) 3 _ _ (by omega) k4 (n4 a da) k3 n3
  have aA' := step a A 2 _ _ (by omega) k4 (n4 a da) k5 (n5 A dA)
  have aB' := step a B 2 _ _ (by omega) k4 (n4 a da) k5 (n5 B dB)
  have b1 := step b (c 1) 4 _ _ (by omega) k4 (n4 b db) k1 n1
  have b3' := step b (c 3) 3 _ _ (by omega) k4 (n4 b db) k3 n3
  have bA' := step b A 2 _ _ (by omega) k4 (n4 b db) k5 (n5 A dA)
  have bB' := step b B 2 _ _ (by omega) k4 (n4 b db) k5 (n5 B dB)
  have A0 := step A (c 0) 5 _ _ (by omega) k5 (n5 A dA) (List.nodup_singleton _) n0
  have A2 := step A (c 2) 4 _ _ (by omega) k5 (n5 A dA) k2 n2
  have Aa := step A a 3 _ _ (by omega) k5 (n5 A dA) k4 (n4 a da)
  have Ab := step A b 3 _ _ (by omega) k5 (n5 A dA) k4 (n4 b db)
  have ATm' := step A Tm 2 _ _ (by omega) k5 (n5 A dA) k6 (n6 Tm dTm)
  have ATa' := step A Ta 2 _ _ (by omega) k5 (n5 A dA) k6 (n6 Ta dTa)
  have BTm' := step B Tm 2 _ _ (by omega) k5 (n5 B dB) k6 (n6 Tm dTm)
  have Ba := step B a 3 _ _ (by omega) k5 (n5 B dB) k4 (n4 a da)
  have Ta1 := step Ta (c 1) 5 _ _ (by omega) k6 (n6 Ta dTa) k1 n1
  have Ta3 := step Ta (c 3) 4 _ _ (by omega) k6 (n6 Ta dTa) k3 n3
  have Tm1 := step Tm (c 1) 5 _ _ (by omega) k6 (n6 Tm dTm) k1 n1
  have Tm3 := step Tm (c 3) 4 _ _ (by omega) k6 (n6 Tm dTm) k3 n3
  have TmA := step Tm A 3 _ _ (by omega) k6 (n6 Tm dTm) k5 (n5 A dA)
  have TbA := step Tb A 3 _ _ (by omega) k6 (n6 Tb dTb) k5 (n5 A dA)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
    one_mul, mul_one, zero_mul, mul_zero, e01, e12, e23, a3, b3, aA, bA, aB, bB, ATa, BTa, ATm,
    BTm, ATb, BTb, TaW, TmW, TbW, hsym (c 1) (c 0), hsym (c 2) (c 1), hsym (c 3) (c 2),
    hsym a (c 3), hsym b (c 3), hsym A a, hsym A b, hsym B a, hsym B b, hsym Ta A, hsym Ta B,
    hsym Tm A, hsym Tm B, hsym Tb A, hsym Tb B]
    at a1 a3' aA' aB' b1 b3' bA' bB' A0 A2 Aa Ab ATm' ATa' BTm' Ba Ta1 Ta3 Tm1 Tm3 TmA TbA
  have WTa : productCount L a Tb Ta ≤ productCount L a W A := by
    have e := sum_adj_mul_productCount hst (v := a) (x := W) (w := Ta) h.even_branch
      (L.mem_levelVertices.2 ⟨3, by omega⟩)
    rw [sum_eq_sum_map_of_support (S := L.levelVertices (a.1 + W.1))
      (f := fun z => productCount L a W z * L.wgraph.adj z Ta) k6
      (fun z hz => n6 Ta dTa z (by rw [hsym]; exact right_ne_zero_of_mul hz))
      fun z _ hz => by_contra fun hn => left_ne_zero_of_mul hz (productCount_eq_zero hn)] at e
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsym W Ta,
      ATa, BTa, TaW, mul_one, mul_zero, add_zero] at e
    rw [← e]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (f := fun y => L.wgraph.adj W y * productCount L a y Ta) (fun _ _ => Nat.zero_le _)
      (L.mem_levelVertices.2 ⟨1, by omega⟩ : Tb ∈ L.levelVertices (W.1 + 1)))
    rw [hsym W, TbW, one_mul]
  have ua' : productCount L a (c 2) a = 1 := Nat.add_left_cancel ua
  rw [u2] at t2
  rw [ua'] at ta
  rw [ub] at tb
  rw [uTa] at tTa
  rw [uTm] at tTm
  rw [uTb] at tTb
  rw [v1, ba] at a1
  rw [v1, bb] at b1
  rw [v3] at a3' b3'
  rw [vA] at aA' bA'
  rw [vB] at aB' bB'
  rw [ba] at A0
  exact ⟨ba, weedTenThree_square_arith t2 ta tb tTa tTm tTb a1 a3' aA' aB' b1 b3' bA' bB' A0 A2
    Aa Ab ATm' ATa' BTm' Ba Ta1 Ta3 Tm1 Tm3 TmA TbA WTa⟩

end IsWeedTenThreeFour

/-- **No such graph at the fourth depth** with squared modulus in `(5, 21 / 4]`, if `a` is its
own dual and `A` has the weight that the graph with a univalent branch gives it. -/
theorem false_of_weedTenThree_four (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {c : ℕ → L.PrincipalVertex}
    {a b A B Ta Tm Tb W : L.PrincipalVertex} (h : IsWeedTenThreeFour L c a b A B Ta Tm Tb W)
    (ha : (evenDual L hst h.even_branch ⟨a, rfl⟩).1 = a)
    (hA : (L.modulus ^ 2 - 2) * L.wgraph.wt A =
      L.modulus * (L.modulus ^ 4 - 4 * L.modulus ^ 2 + 3)) : False := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨da, db⟩, -, -, dW⟩ := h.depths
  obtain ⟨-, -, -, -, -, -, -, -, ku⟩ := h.nodup
  obtain ⟨aA, bA, aB, bB⟩ := h.rows_five
  obtain ⟨ATa, BTa, ATm, BTm, ATb, BTb⟩ := h.rows_six
  obtain ⟨TaW, TmW, TbW⟩ := h.rows_seven
  obtain ⟨p0, p2, pab, hcase⟩ := h.square_cases hst ha
  have hsq := sum_productCount_mul_wt hst (v := a) (x := a) h.even_branch
  rw [sum_eq_sum_map_of_support ku
    (fun w hw => h.mem_of_productCount_ne_zero hst fun e => hw (by simp [e]))
    fun w _ hw => by_contra fun e => hw (by rw [productCount_eq_zero e]; simp)] at hsq
  have hG := L.isGraded_wgraph hst
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have hA₅ : IsLevelList L.wgraph (3 + 2) [A, B] := h.five
  have qa := sum_map_add_sum_map_eq hG (isLevelList_chain h.chain (by omega : 3 < 4)) hA₅
    (w := a) ((h.four.2 a).1 (by simp))
  have qb := sum_map_add_sum_map_eq hG (isLevelList_chain h.chain (by omega : 3 < 4)) hA₅
    (w := b) ((h.four.2 b).1 (by simp))
  have qA := sum_map_add_sum_map_eq hG h.four h.six (w := A) ((h.five.2 A).1 (by simp))
  have qB := sum_map_add_sum_map_eq hG h.four h.six (w := B) ((h.five.2 B).1 (by simp))
  have qTa := sum_map_add_sum_map_eq hG h.five h.seven (w := Ta) ((h.six.2 Ta).1 (by simp))
  have qTm := sum_map_add_sum_map_eq hG h.five h.seven (w := Tm) ((h.six.2 Tm).1 (by simp))
  have qTb := sum_map_add_sum_map_eq hG h.five h.seven (w := Tb) ((h.six.2 Tb).1 (by simp))
  have qW := sum_map_add_up_eq hG h.six (w := W) ((h.seven.2 W).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h.rows_four.1,
    h.rows_four.2, aA, bA, aB, bB, ATa, BTa, ATm, BTm, ATb, BTb, TaW, TmW, TbW, Nat.cast_one,
    Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero] at qa qb qA qB qTa qTm qTb qW
  have hsum := wt_add_wt_eq_cheb hG (by omega) h.chain
    (show a ≠ b by simpa using h.four.1) (fun w => by simp [← h.four.2]) h.rows_four.1
    h.rows_four.2
  have w0 : L.wgraph.wt (c 0) = 1 := by rw [← h.base_eq]; exact hG.wt_base
  have w2 := hG.wt_chain_eq_cheb h.chain 2 (by omega)
  rw [hG.wt_chain_eq_cheb h.chain 3 (by omega)] at qa qb
  set d := L.modulus
  have hd : 0 < d := L.modulus_pos
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, cheb_two]; ring
  obtain ⟨k, hk⟩ : ∃ k, L.wgraph.wt A = d * k := ⟨_, (mul_div_cancel₀ _ hd.ne').symm⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (d ^ 2) ^ 2 - 5 * d ^ 2 + 5 := ⟨_, rfl⟩
  have hTa : L.wgraph.wt Ta = k := mul_left_cancel₀ hd.ne' (qTa.symm.trans hk)
  have hwa : L.wgraph.wt a = d ^ 2 - 2 + k := mul_left_cancel₀ hd.ne' (by
    linear_combination -qa + c3 + hk)
  have hwb : L.wgraph.wt b = d ^ 2 - 2 + m - k := by
    linear_combination hsum + c4 - hwa - hm
  have hwB : L.wgraph.wt B = d * (m - k) := by linear_combination qb + d * hwb - c3
  have hTm : L.wgraph.wt Tm = m := mul_left_cancel₀ hd.ne' (by
    linear_combination -qTm + hk + hwB)
  have hTb : L.wgraph.wt Tb = (d ^ 2 - 1) * (m - k) - (d ^ 2 - 2) - m := by
    linear_combination qB + d * hwB - hwb - hTm
  have hW : L.wgraph.wt W = d * L.wgraph.wt Tb - d * (m - k) := by
    linear_combination qTb - hwB
  have hup : d ^ 2 * (m - k) ≤ (d ^ 2 - 1) * ((d ^ 2 - 1) * (m - k) - (d ^ 2 - 2) - m) := by
    rw [← hTb]
    nlinarith [hG.up_nonneg W, qW, hW]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, p0, p2,
    Nat.cast_one, one_mul, w0, w2, cheb_two, hwa, hwb, hTa, hTm, hTb] at hsq
  have pab' : (productCount L a a a : ℝ) + productCount L a a b = 3 := by exact_mod_cast pab
  exact weedTenThree_four_bounds h5 h21
    (mul_left_cancel₀ hd.ne' (by rw [hk] at hA; linear_combination hA)) hm hup hcase
    (by linear_combination hsq - (d ^ 2 - 2 + k) * pab')

end FarTopology.Subf
