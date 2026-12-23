import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.VertexProduct
import Canon.Lemmas.SmallIndexSubfactors.NormBound
import Canon.Lemmas.Subfactor.Gap.ChainWeight

/-!
# Eigenvectors that vanish at the base vertex

Left multiplication by a vertex `v` of even depth commutes with the adjacency and sends the base
vertex to `v`. Composed with it, an eigenvector `ψ` of the principal graph is an eigenvector for
the same eigenvalue with the value `ψ v` at the base vertex. So an eigenvalue whose eigenvectors
on the vertices behind a chain include one that vanishes at the end of the chain has also one
that is not zero at the base vertex, and along the chain that one has the values of the Chebyshev
polynomials: this ties the length of the chain to the eigenvalue.

## Main results

* `FarTopology.Subf.exists_eigenvector_base`: the eigenvector composed with the product.
* `FarTopology.Subf.chain_relation_of_tail_eigenvector`: the relation at the end of the chain.
-/

open LambdaLattice GapArithmetic SmallIndexSubfactors Subfactor.Gap Finset

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- On the principal graph the edges between vertices of neighbouring depths are all edges. -/
theorem nearAdj_wgraph (x w : L.PrincipalVertex) :
    nearAdj L.wgraph x w = L.wgraph.adj x w := by
  unfold nearAdj
  split_ifs with h
  · rfl
  · rw [not_or] at h
    exact (L.adj_eq_zero_of_fst h.1 h.2).symm

/-- The neighbours of a vertex are at the depth above or below it. -/
theorem depth_of_adj_ne_zero {x w : L.PrincipalVertex} (hw : L.wgraph.adj x w ≠ 0) :
    w.1 = x.1 + 1 ∨ x.1 = w.1 + 1 := by
  by_contra h
  rw [not_or] at h
  exact hw (L.adj_eq_zero_of_fst h.1 h.2)

/-- The neighbours of a vertex of the level `k` are on the level `k + 1`. -/
theorem mem_levelVertices_of_adj_ne_zero {k : ℕ} {x w : L.PrincipalVertex}
    (hx : x ∈ L.levelVertices k) (hw : L.wgraph.adj x w ≠ 0) :
    w ∈ L.levelVertices (k + 1) := by
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hx
  exact L.mem_levelVertices.2 ((depth_of_adj_ne_zero hw).elim (fun e => ⟨t, by omega⟩)
    fun e => ⟨t + 1, by omega⟩)

/-- A sum over the neighbours of a vertex, over any finite set that contains them. -/
theorem sum_adj_mul_eq (x : L.PrincipalVertex) (g : L.PrincipalVertex → ℝ)
    (u : Finset L.PrincipalVertex) (hu : ∀ w, L.wgraph.adj x w ≠ 0 → w ∈ u) :
    ∑ w ∈ L.levelVertices (x.1 + 1), (L.wgraph.adj x w : ℝ) * g w =
      ∑ w ∈ u, (L.wgraph.adj x w : ℝ) * g w := by
  have hl : ∀ w, L.wgraph.adj x w ≠ 0 → w ∈ L.levelVertices (x.1 + 1) := fun w hw =>
    mem_levelVertices_of_adj_ne_zero (L.mem_levelVertices.2 ⟨0, by omega⟩) hw
  rw [← sum_filter_of_ne (p := fun w => L.wgraph.adj x w ≠ 0) fun w _ h => by
      intro h0; exact h (by rw [h0, Nat.cast_zero, zero_mul]),
    ← sum_filter_of_ne (s := u) (p := fun w => L.wgraph.adj x w ≠ 0) fun w _ h => by
      intro h0; exact h (by rw [h0, Nat.cast_zero, zero_mul])]
  exact sum_congr (ext fun w => by simp only [mem_filter]; exact
    ⟨fun h => ⟨hu w h.2, h.2⟩, fun h => ⟨hl w h.2, h.2⟩⟩) fun _ _ => rfl

/-- **An eigenvector composed with the product by an even vertex.** From an eigenvector `ψ` it
makes one for the same eigenvalue with the value `ψ v` at the base vertex. -/
theorem exists_eigenvector_base (hst : L.IsStandard) {v : L.PrincipalVertex} (hv : Even v.1)
    {μ : ℝ} {ψ : L.PrincipalVertex → ℝ}
    (hψ : ∀ x, ∑ w ∈ L.levelVertices (x.1 + 1), (L.wgraph.adj x w : ℝ) * ψ w = μ * ψ x) :
    ∃ φ : L.PrincipalVertex → ℝ,
      (∀ x, ∑ w ∈ L.levelVertices (x.1 + 1), (L.wgraph.adj x w : ℝ) * φ w = μ * φ x) ∧
        φ L.wgraph.base = ψ v := by
  classical
  refine ⟨fun x => ∑ w ∈ L.levelVertices (v.1 + x.1), (productCount L v x w : ℝ) * ψ w,
    fun x => ?_, ?_⟩
  · have hext : ∀ x' ∈ L.levelVertices (x.1 + 1),
        ∑ w ∈ L.levelVertices (v.1 + x'.1), (productCount L v x' w : ℝ) * ψ w =
          ∑ w ∈ L.levelVertices (v.1 + x.1 + 1), (productCount L v x' w : ℝ) * ψ w := by
      intro x' hx'
      obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hx'
      refine sum_subset (fun w hw => ?_) fun w _ hw => by
        rw [productCount_eq_zero hw, Nat.cast_zero, zero_mul]
      obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hw
      exact L.mem_levelVertices.2 ⟨s + t, by omega⟩
    calc _ = ∑ x' ∈ L.levelVertices (x.1 + 1), ∑ w ∈ L.levelVertices (v.1 + x.1 + 1),
          ((L.wgraph.adj x x' * productCount L v x' w : ℕ) : ℝ) * ψ w :=
          sum_congr rfl fun x' hx' => by
            beta_reduce
            rw [hext x' hx', mul_sum]
            exact sum_congr rfl fun w _ => by push_cast; ring
      _ = ∑ w ∈ L.levelVertices (v.1 + x.1 + 1), ∑ z ∈ L.levelVertices (v.1 + x.1),
          (productCount L v x z : ℝ) * ((L.wgraph.adj z w : ℝ) * ψ w) := by
          rw [sum_comm]
          refine sum_congr rfl fun w hw => ?_
          rw [← sum_mul, ← Nat.cast_sum, sum_adj_mul_productCount hst hv hw, Nat.cast_sum, sum_mul]
          exact sum_congr rfl fun z _ => by push_cast; ring
      _ = _ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun z hz => ?_
          rw [← mul_sum, ← sum_adj_mul_eq z ψ _ fun w hw => mem_levelVertices_of_adj_ne_zero hz hw, hψ z]
          ring
  · change ∑ w ∈ L.levelVertices (v.1 + 0), _ = _
    rw [sum_eq_single_of_mem v (L.mem_levelVertices.2 ⟨0, by omega⟩) fun w _ hw => by
      rw [productCount_base hv, if_neg hw, Nat.cast_zero, zero_mul],
      productCount_base hv, if_pos rfl, Nat.cast_one, one_mul]

/-- **The relation at the end of a chain from an eigenvector behind it.** Let the vertices
deeper than `n` be the `f i`, with edges `a` to the end of the chain and `M` among them, let
`μ ≠ 0` have an eigenvector `ψ` of `M` orthogonal to `a`, and let `y (μ - M) = σ a`. Then
`σ * cheb μ (n + 1) = (y · a) * cheb μ n`. -/
theorem chain_relation_of_tail_eigenvector (hst : L.IsStandard) {n : ℕ}
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf (n + 1) c) {ι : Type*} [Fintype ι]
    (f : ι ↪ L.PrincipalVertex) (hrange : ∀ v, n < L.wgraph.depth v ↔ v ∈ Set.range f)
    (a : ι → ℕ) (M : ι → ι → ℕ) (ha : ∀ i, nearAdj L.wgraph (c n) (f i) = a i)
    (hM : ∀ i j, nearAdj L.wgraph (f i) (f j) = M i j) {μ : ℝ} (hμ : μ ≠ 0) {ψ : ι → ℝ}
    (hψ : ∀ i, ∑ j, (M i j : ℝ) * ψ j = μ * ψ i) (horth : ∑ i, (a i : ℝ) * ψ i = 0) {i₀ : ι}
    (hne : ψ i₀ ≠ 0) {y : ι → ℝ} {σ : ℝ}
    (hy : ∀ j, μ * y j - ∑ i, y i * M i j = σ * a j) :
    σ * cheb μ (n + 1) = (∑ i, y i * a i) * cheb μ n := by
  classical
  have hdeep : ∀ i, n < (f i).1 := fun i => (hrange _).2 ⟨i, rfl⟩
  have hck : ∀ k ≤ n, (c k).1 = k := fun k hk => (hc.1 k (by omega)).1
  have hchain : ∀ w : L.PrincipalVertex, w.1 ≤ n → w = c w.1 := fun w hw =>
    (hc.1 w.1 (by omega)).2 w rfl
  have hsym : ∀ u w : L.PrincipalVertex, L.wgraph.adj u w = L.wgraph.adj w u :=
    L.principalGraph.adj_comm
  -- the tail vector on the whole graph
  let Ψ : L.PrincipalVertex → ℝ := Function.extend f ψ 0
  have hΨ : ∀ i, Ψ (f i) = ψ i := fun i => f.injective.extend_apply _ _ _
  have hΨ0 : ∀ w : L.PrincipalVertex, w.1 ≤ n → Ψ w = 0 := fun w hw => by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨i, rfl⟩
    exact absurd (hdeep i) (by omega)
  have hΨeig : ∀ x : L.PrincipalVertex,
      ∑ w ∈ L.levelVertices (x.1 + 1), (L.wgraph.adj x w : ℝ) * Ψ w = μ * Ψ x := by
    intro x
    have hsum : ∑ w ∈ L.levelVertices (x.1 + 1), (L.wgraph.adj x w : ℝ) * Ψ w =
        ∑ i, (nearAdj L.wgraph x (f i) : ℝ) * ψ i := by
      rw [sum_adj_mul_eq x Ψ (univ.map f ∪ L.levelVertices (x.1 + 1)) fun w hw =>
          mem_union_right _ (mem_levelVertices_of_adj_ne_zero
            (L.mem_levelVertices.2 ⟨0, by omega⟩) hw),
        ← sum_subset (s₁ := univ.map f) subset_union_left fun w _ hw => ?_, sum_map]
      · exact sum_congr rfl fun i _ => by rw [hΨ, nearAdj_wgraph]
      · rw [show Ψ w = 0 from Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
          hw (hi ▸ mem_map_of_mem f (mem_univ i)), mul_zero]
    rw [hsum]
    by_cases hx : n < x.1
    · obtain ⟨i, rfl⟩ := (hrange x).1 hx
      simp only [hM, hΨ, hψ]
    · rw [not_lt] at hx
      rw [hΨ0 x hx, mul_zero]
      rcases hx.eq_or_lt with hx' | hx'
      · rw [hchain x hx, hx']
        simp only [ha, horth]
      · refine sum_eq_zero fun i _ => ?_
        have := hdeep i
        rw [nearAdj, if_neg, Nat.cast_zero, zero_mul]
        change ¬ ((f i).1 = x.1 + 1 ∨ x.1 = (f i).1 + 1)
        omega
  -- some vertex of even depth carries it
  obtain ⟨v, hv, hv0⟩ : ∃ v : L.PrincipalVertex, Even v.1 ∧ Ψ v ≠ 0 := by
    by_contra h
    push Not at h
    rcases Nat.even_or_odd (f i₀).1 with hp | hp
    · exact hne (hΨ i₀ ▸ h _ hp)
    · refine hne (hΨ i₀ ▸ (mul_eq_zero.1 ?_).resolve_left hμ)
      rw [← hΨeig]
      refine sum_eq_zero fun w hw => ?_
      obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
      obtain ⟨s, hs⟩ := hp
      rw [h w ⟨s + 1 - t, by omega⟩, mul_zero]
  obtain ⟨φ, hφ, hφb⟩ := exists_eigenvector_base hst hv hΨeig
  set z := φ L.wgraph.base
  have hz : z ≠ 0 := hφb ▸ hv0
  have hb : L.wgraph.base = c 0 := hchain _ (Nat.zero_le n)
  -- its values on the chain
  have hne' : ∀ {u w : L.PrincipalVertex}, u.1 ≠ w.1 → u ≠ w := fun h e => h (e ▸ rfl)
  have hval : ∀ k ≤ n, φ (c k) = z * cheb μ k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => exact fun _ => by rw [← hb, cheb_zero, mul_one]
    | one =>
      intro h1
      have e := hφ (c 0)
      rw [sum_adj_mul_eq _ φ {c 1} fun w hw => by
        have := depth_of_adj_ne_zero hw
        rw [hck 0 (Nat.zero_le n)] at this
        rw [mem_singleton, hchain w (by omega), show w.1 = 1 by omega],
        sum_singleton, hc.2 0 (by omega)] at e
      rw [cheb_one, mul_comm z, ← hb] at *
      simpa using e
    | more k ih0 ih1 =>
      intro hk
      have e := hφ (c (k + 1))
      rw [sum_adj_mul_eq _ φ {c k, c (k + 2)} fun w hw => by
          have := depth_of_adj_ne_zero hw
          rw [hck (k + 1) (by omega)] at this
          rw [mem_insert, mem_singleton, hchain w (by omega)]
          rcases this with h | h
          · exact Or.inr (by rw [h])
          · exact Or.inl (by rw [show w.1 = k by omega]),
        sum_pair (hne' (by rw [hck k (by omega), hck (k + 2) hk]; omega)), hsym (c (k + 1)) (c k),
        hc.2 k (by omega), hc.2 (k + 1) (by omega), ih0 (by omega), ih1 (by omega)] at e
      rw [cheb_add_two]
      push_cast at e
      linear_combination e
  -- at the end of the chain
  have hend : ∑ i, (a i : ℝ) * φ (f i) = z * cheb μ (n + 1) := by
    have e := hφ (c n)
    have hin : ∀ w, L.wgraph.adj (c n) w ≠ 0 → n < w.1 ∨ w.1 + 1 = n := fun w hw => by
      have := depth_of_adj_ne_zero hw
      rw [hck n le_rfl] at this
      omega
    simp only [← ha, nearAdj_wgraph]
    rcases n with _ | k
    · rw [sum_adj_mul_eq _ φ (univ.map f) fun w hw => by
        obtain ⟨i, rfl⟩ := (hrange w).1 (show 0 < w.1 by have := hin w hw; omega)
        exact mem_map_of_mem f (mem_univ i), sum_map, hval 0 le_rfl, cheb_zero, mul_one] at e
      rw [e, zero_add, cheb_one, mul_comm]
    · have hnot : c k ∉ univ.map f := fun h => by
        obtain ⟨i, -, hi⟩ := mem_map.1 h
        have := hdeep i
        rw [hi, hck k (by omega)] at this
        omega
      rw [sum_adj_mul_eq _ φ (insert (c k) (univ.map f)) fun w hw => by
        rcases hin w hw with h | h
        · obtain ⟨i, rfl⟩ := (hrange w).1 h
          exact mem_insert_of_mem (mem_map_of_mem f (mem_univ i))
        · rw [hchain w (by omega), show w.1 = k by omega]
          exact mem_insert_self _ _,
        sum_insert hnot, sum_map, hsym (c (k + 1)) (c k), hc.2 k (by omega), hval k (by omega),
        hval (k + 1) le_rfl] at e
      rw [cheb_add_two]
      push_cast at e
      linear_combination e
  -- behind it
  have hrow : ∀ i, μ * φ (f i) = a i * (z * cheb μ n) + ∑ j, (M i j : ℝ) * φ (f j) := by
    intro i
    have hnot : c n ∉ univ.map f := fun h => by
      obtain ⟨j, -, hj⟩ := mem_map.1 h
      have := hdeep j
      rw [hj, hck n le_rfl] at this
      omega
    rw [← hφ, sum_adj_mul_eq _ φ (insert (c n) (univ.map f)) fun w hw => by
      by_cases h : n < w.1
      · obtain ⟨j, rfl⟩ := (hrange w).1 h
        exact mem_insert_of_mem (mem_map_of_mem f (mem_univ j))
      · have := depth_of_adj_ne_zero hw
        have := hdeep i
        rw [hchain w (by omega), show w.1 = n by omega]
        exact mem_insert_self _ _,
      sum_insert hnot, sum_map, hsym (f i) (c n), hval n le_rfl]
    simp only [← nearAdj_wgraph, ha, hM]
  have h1 : ∑ j, (μ * y j - ∑ i, y i * M i j) * φ (f j) = (∑ i, y i * a i) * (z * cheb μ n) := by
    simp only [sub_mul, sum_sub_distrib, sum_mul]
    rw [sum_comm (f := fun j i => y i * (M i j : ℝ) * φ (f j)), ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show μ * y i * φ (f i) = y i * (μ * φ (f i)) by ring, hrow, mul_add, mul_sum,
      show ∑ j, y i * (M i j : ℝ) * φ (f j) = ∑ j, y i * ((M i j : ℝ) * φ (f j)) from
        sum_congr rfl fun j _ => mul_assoc _ _ _]
    ring
  simp only [hy, mul_assoc σ, ← mul_sum] at h1
  rw [hend] at h1
  exact mul_left_cancel₀ hz (by linear_combination h1)

end FarTopology.Subf
