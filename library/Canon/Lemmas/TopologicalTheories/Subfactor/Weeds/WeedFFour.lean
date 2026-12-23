import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.VertexProduct
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedGraphs
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice

/-!
# The weed F at the fourth depth

Let the principal graph of a standard λ-lattice be a chain to depth `3` that forks into `P`, `Q`
at depth `4`, continued as in the weed F up to depth `7`, so that the vertex `u` above the neighbour
of `P` is an end. If `u` is lighter than the other vertices of depth `6`, and
`(wt u) ^ 2 < 2 + wt P`, `(wt u) ^ 2 < 1 + wt Q`, then `u * u = 1 + P`, and no multiset of
vertices has the weight of `u * P` and commutes with the adjacency: there is no such lattice.

## Main definitions

* `FarTopology.Subf.IsWeedFFour`: the graph up to depth `7`.

## Main results

* `FarTopology.Subf.false_of_weedF_four`: there is no such lattice.
-/

open Module LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A sum over a finite set as the sum over a list of the places where the terms live. -/
theorem sum_eq_sum_map_of_support {α M : Type*} [AddCommMonoid M] {f : α → M} {S : Finset α}
    {l : List α} (hl : l.Nodup) (h1 : ∀ z, f z ≠ 0 → z ∈ l) (h2 : ∀ z ∈ l, f z ≠ 0 → z ∈ S) :
    ∑ z ∈ S, f z = (l.map f).sum := by
  classical
  rw [← List.sum_toFinset f hl]
  exact Finset.sum_congr_of_eq_on_inter
    (fun z _ hz => by_contra fun hne => hz (List.mem_toFinset.2 (h1 z hne)))
    (fun z hz hz' => by_contra fun hne => hz' (h2 z (List.mem_toFinset.1 hz) hne))
    fun _ _ _ => rfl

variable {L : LambdaLattice 𝔄}

/-- The commutation with the adjacency, read on lists of the neighbours. -/
theorem sum_map_adj_mul_productCount (hst : L.IsStandard) {v x w : L.PrincipalVertex}
    (hv : Even v.1) {t : ℕ} (hw : w.1 + 2 * t = v.1 + x.1 + 1) {lx lw : List L.PrincipalVertex}
    (hlx : lx.Nodup) (hx' : ∀ z, L.wgraph.adj x z ≠ 0 → z ∈ lx)
    (hlw : lw.Nodup) (hw' : ∀ z, L.wgraph.adj w z ≠ 0 → z ∈ lw) :
    (lx.map fun y => L.wgraph.adj x y * productCount L v y w).sum =
      (lw.map fun z => productCount L v x z * L.wgraph.adj w z).sum := by
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  simp only [hsym w] at hw' ⊢
  rw [← sum_eq_sum_map_of_support (S := L.levelVertices (x.1 + 1)) hlx
    (fun z hz => hx' z (left_ne_zero_of_mul hz)) fun z _ hz => ?_,
    sum_adj_mul_productCount hst hv (L.mem_levelVertices.2 ⟨t, hw⟩),
    sum_eq_sum_map_of_support (S := L.levelVertices (v.1 + x.1)) hlw
      (fun z hz => hw' z (right_ne_zero_of_mul hz)) fun z _ hz => by_contra fun hn =>
        left_ne_zero_of_mul hz (productCount_eq_zero hn)]
  by_contra hn
  refine left_ne_zero_of_mul hz (adj_eq_zero_of_not_next L fun h => hn ?_)
  rcases h with h | h
  · exact L.mem_levelVertices.2 ⟨1, by change x.1 = z.1 + 1 at h; omega⟩
  · exact L.mem_levelVertices.2 ⟨0, by change z.1 = x.1 + 1 at h; omega⟩

/-- The principal graph is the weed F up to depth `7`, the fork being at depth `4`. -/
structure IsWeedFFour (L : LambdaLattice 𝔄) (c : ℕ → L.PrincipalVertex)
    (P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃ : L.PrincipalVertex) : Prop where
  /-- The chain up to depth `3`. -/
  chain : L.wgraph.IsChainOf 4 c
  /-- The depth `4`. -/
  four : IsLevelList L.wgraph 4 [P, Q]
  /-- The depth `5`. -/
  five : IsLevelList L.wgraph 5 [A₁, A₂]
  /-- The depth `6`. -/
  six : IsLevelList L.wgraph 6 [U₁, U₂, U₃, U₄]
  /-- The depth `7`. -/
  seven : IsLevelList L.wgraph 7 [V₁, V₂, V₃]
  /-- The edges from depth `3`. -/
  rows_four : L.wgraph.adj (c 3) P = 1 ∧ L.wgraph.adj (c 3) Q = 1
  /-- The edges from depth `4`. -/
  rows_five : L.wgraph.adj P A₁ = 1 ∧ L.wgraph.adj Q A₁ = 0 ∧ L.wgraph.adj P A₂ = 0 ∧
    L.wgraph.adj Q A₂ = 1
  /-- The edges from `A₁`. -/
  rows_left : L.wgraph.adj A₁ U₁ = 1 ∧ L.wgraph.adj A₁ U₂ = 1 ∧ L.wgraph.adj A₁ U₃ = 0 ∧
    L.wgraph.adj A₁ U₄ = 0
  /-- The edges from `A₂`. -/
  rows_right : L.wgraph.adj A₂ U₁ = 0 ∧ L.wgraph.adj A₂ U₂ = 0 ∧ L.wgraph.adj A₂ U₃ = 1 ∧
    L.wgraph.adj A₂ U₄ = 1
  /-- The edges up from the two lightest vertices of depth `6`. -/
  rows_seven : (L.wgraph.adj U₁ V₁ = 0 ∧ L.wgraph.adj U₁ V₂ = 0 ∧ L.wgraph.adj U₁ V₃ = 0) ∧
    L.wgraph.adj U₂ V₁ = 1 ∧ L.wgraph.adj U₂ V₂ = 0 ∧ L.wgraph.adj U₂ V₃ = 0

namespace IsWeedFFour

variable {c : ℕ → L.PrincipalVertex} {P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃ : L.PrincipalVertex}

/-- Edges join consecutive depths. -/
theorem adj_eq_zero {x z : L.PrincipalVertex} (h₁ : z.1 ≠ x.1 + 1) (h₂ : x.1 ≠ z.1 + 1) :
    L.wgraph.adj x z = 0 :=
  adj_eq_zero_of_not_next L fun h => h.elim h₂ h₁

/-- The depths of the named vertices. -/
theorem depths (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) :
    ((c 0).1 = 0 ∧ (c 1).1 = 1 ∧ (c 2).1 = 2 ∧ (c 3).1 = 3) ∧ (P.1 = 4 ∧ Q.1 = 4) ∧
      (A₁.1 = 5 ∧ A₂.1 = 5) ∧ (U₁.1 = 6 ∧ U₂.1 = 6 ∧ U₃.1 = 6 ∧ U₄.1 = 6) ∧
      V₁.1 = 7 ∧ V₂.1 = 7 ∧ V₃.1 = 7 :=
  ⟨⟨(h.chain.1 0 (by omega)).1, (h.chain.1 1 (by omega)).1, (h.chain.1 2 (by omega)).1,
    (h.chain.1 3 (by omega)).1⟩, ⟨(h.four.2 P).1 (by simp), (h.four.2 Q).1 (by simp)⟩,
    ⟨(h.five.2 A₁).1 (by simp), (h.five.2 A₂).1 (by simp)⟩,
    ⟨(h.six.2 U₁).1 (by simp), (h.six.2 U₂).1 (by simp), (h.six.2 U₃).1 (by simp),
      (h.six.2 U₄).1 (by simp)⟩,
    (h.seven.2 V₁).1 (by simp), (h.seven.2 V₂).1 (by simp), (h.seven.2 V₃).1 (by simp)⟩

/-- The neighbours along the chain. -/
theorem nbr_chain (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) :
    (∀ z, L.wgraph.adj (c 0) z ≠ 0 → z ∈ [c 1]) ∧
      (∀ z, L.wgraph.adj (c 1) z ≠ 0 → z ∈ [c 0, c 2]) ∧
      (∀ z, L.wgraph.adj (c 2) z ≠ 0 → z ∈ [c 1, c 3]) ∧
      (∀ z, L.wgraph.adj (c 3) z ≠ 0 → z ∈ [c 2, P, Q]) := by
  obtain ⟨⟨d0, d1, d2, d3⟩, -⟩ := h.depths
  have uC : ∀ k, k < 4 → ∀ z : L.PrincipalVertex, z.1 = k → z = c k :=
    fun k hk => (h.chain.1 k hk).2
  have hne : ∀ {x z : L.PrincipalVertex}, L.wgraph.adj x z ≠ 0 →
      z.1 = x.1 + 1 ∨ x.1 = z.1 + 1 := fun {x z} hxz => by
    by_contra hn
    rw [not_or] at hn
    exact hxz (adj_eq_zero hn.1 hn.2)
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
    rcases hne hz with e | e
  · simp [uC 1 (by omega) z (by omega)]
  · omega
  · simp [uC 2 (by omega) z (by omega)]
  · simp [uC 0 (by omega) z (by omega)]
  · simp [uC 3 (by omega) z (by omega)]
  · simp [uC 1 (by omega) z (by omega)]
  · have : z ∈ [P, Q] := (h.four.2 z).2 (show z.1 = 4 by omega)
    exact List.mem_cons_of_mem _ this
  · simp [uC 2 (by omega) z (by omega)]

/-- The neighbours of the vertices of depths `4`, `5`, `6`. -/
theorem nbr_fork (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) :
    (∀ x : L.PrincipalVertex, x.1 = 4 → ∀ z, L.wgraph.adj x z ≠ 0 → z ∈ [c 3, A₁, A₂]) ∧
      (∀ x : L.PrincipalVertex, x.1 = 5 → ∀ z, L.wgraph.adj x z ≠ 0 →
        z ∈ [P, Q, U₁, U₂, U₃, U₄]) ∧
      (∀ x : L.PrincipalVertex, x.1 = 6 → ∀ z, L.wgraph.adj x z ≠ 0 →
        z ∈ [A₁, A₂, V₁, V₂, V₃]) := by
  have hne : ∀ {x z : L.PrincipalVertex}, L.wgraph.adj x z ≠ 0 →
      z.1 = x.1 + 1 ∨ x.1 = z.1 + 1 := fun {x z} hxz => by
    by_contra hn
    rw [not_or] at hn
    exact hxz (adj_eq_zero hn.1 hn.2)
  refine ⟨fun x hx z hz => ?_, fun x hx z hz => ?_, fun x hx z hz => ?_⟩ <;>
    rcases hne hz with e | e
  · have : z ∈ [A₁, A₂] := (h.five.2 z).2 (show z.1 = 5 by omega)
    exact List.mem_cons_of_mem _ this
  · simp [(h.chain.1 3 (by omega)).2 z (show z.1 = 3 by omega)]
  · have : z ∈ [U₁, U₂, U₃, U₄] := (h.six.2 z).2 (show z.1 = 6 by omega)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)
  · exact List.mem_append_left [U₁, U₂, U₃, U₄] ((h.four.2 z).2 (show z.1 = 4 by omega))
  · have : z ∈ [V₁, V₂, V₃] := (h.seven.2 z).2 (show z.1 = 7 by omega)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)
  · exact List.mem_append_left [V₁, V₂, V₃] ((h.five.2 z).2 (show z.1 = 5 by omega))

/-- The lists of neighbours have no repetitions. -/
theorem nodup (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) :
    [c 1].Nodup ∧ [c 0, c 2].Nodup ∧ [c 1, c 3].Nodup ∧ [c 2, P, Q].Nodup ∧
      [c 3, A₁, A₂].Nodup ∧ [P, Q, U₁, U₂, U₃, U₄].Nodup ∧
      [A₁, A₂, V₁, V₂, V₃].Nodup ∧ [c 0, P].Nodup ∧ [P, U₂].Nodup := by
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨dP, -⟩, -, ⟨-, dU2, -⟩, -⟩ := h.depths
  have two : ∀ {x y : L.PrincipalVertex}, x.1 ≠ y.1 → [x, y].Nodup := fun hxy => by
    exact List.nodup_cons.2 ⟨fun he => hxy (by rw [List.mem_singleton.1 he]),
      List.nodup_singleton _⟩
  refine ⟨List.nodup_singleton _, two (by omega), two (by omega),
    List.nodup_cons.2 ⟨fun hm => ?_, h.four.1⟩, List.nodup_cons.2 ⟨fun hm => ?_, h.five.1⟩,
    List.nodup_append.2 ⟨h.four.1, h.six.1, fun a ha b hb he => ?_⟩,
    List.nodup_append.2 ⟨h.five.1, h.seven.1, fun a ha b hb he => ?_⟩, two (by omega),
    two (by omega)⟩
  · have : (c 2).1 = 4 := (h.four.2 _).1 hm
    omega
  · have : (c 3).1 = 5 := (h.five.2 _).1 hm
    omega
  · have : a.1 = 4 := (h.four.2 a).1 ha
    have : b.1 = 6 := (h.six.2 b).1 hb
    rw [he] at *
    omega
  · have : a.1 = 5 := (h.five.2 a).1 ha
    have : b.1 = 7 := (h.seven.2 b).1 hb
    rw [he] at *
    omega

/-- The depth of `U₁` is even. -/
theorem even_left (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) : Even U₁.1 :=
  ⟨3, h.depths.2.2.2.1.1⟩

/-- The base vertex starts the chain. -/
theorem base_eq (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) : L.wgraph.base = c 0 :=
  (h.chain.1 0 (by omega)).2 _ rfl

open Classical in
/-- The products of `U₁` with the first three vertices of the chain. -/
theorem productCount_low (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃)
    (hst : L.IsStandard) :
    (∀ w, productCount L U₁ (c 0) w = if w = U₁ then 1 else 0) ∧
      (∀ w : L.PrincipalVertex, ∀ t, w.1 + 2 * t = 7 →
        productCount L U₁ (c 1) w = L.wgraph.adj U₁ w) ∧
      ∀ z, productCount L U₁ (c 2) z = if z = P ∨ z = U₂ then 1 else 0 := by
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨dP, -⟩, ⟨dA1, -⟩, ⟨dU1, dU2, -⟩, -⟩ := h.depths
  obtain ⟨n0, n1, -, -⟩ := h.nbr_chain
  obtain ⟨-, n5, n6⟩ := h.nbr_fork
  obtain ⟨k0, k1, -⟩ := h.nodup
  obtain ⟨pA1, qA1, -⟩ := h.rows_five
  obtain ⟨a1U1, a1U2, a1U3, a1U4⟩ := h.rows_left
  obtain ⟨⟨u1V1, u1V2, u1V3⟩, -⟩ := h.rows_seven
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e01 := h.chain.2 0 (by omega)
  have e12 := h.chain.2 1 (by omega)
  have hPU : P ≠ U₁ := fun e => by rw [e] at dP; omega
  have hUU : U₂ ≠ U₁ := fun e => by
    have := h.six.1
    simp [e] at this
  have b0 : ∀ w, productCount L U₁ (c 0) w = if w = U₁ then 1 else 0 := fun w => by
    rw [← h.base_eq, productCount_base h.even_left]
  have c1v : ∀ w : L.PrincipalVertex, ∀ t, w.1 + 2 * t = 7 →
      productCount L U₁ (c 1) w = L.wgraph.adj U₁ w := fun w t ht => by
    have e := sum_adj_mul_productCount hst (v := U₁) (x := c 0) (w := w) h.even_left
      (L.mem_levelVertices.2 ⟨t, by omega⟩)
    rw [sum_eq_sum_map_of_support k0 (fun z hz => n0 z (left_ne_zero_of_mul hz))
        (fun z hz _ => by
          rw [List.mem_singleton.1 hz]
          exact L.mem_levelVertices.2 ⟨0, by omega⟩),
      Finset.sum_eq_single_of_mem U₁ (L.mem_levelVertices.2 ⟨0, by omega⟩)
        (fun z _ hz => by rw [b0, if_neg hz, zero_mul])] at e
    simpa [e01, b0] using e
  refine ⟨b0, c1v, fun z => ?_⟩
  by_cases hl : z ∈ L.levelVertices 8
  swap
  · rw [productCount_eq_zero (by rwa [dU1, d2]), if_neg]
    rintro (rfl | rfl)
    · exact hl (L.mem_levelVertices.2 ⟨2, by omega⟩)
    · exact hl (L.mem_levelVertices.2 ⟨1, by omega⟩)
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hl
  have e := sum_adj_mul_productCount hst (v := U₁) (x := c 1) (w := z) h.even_left
    (L.mem_levelVertices.2 ⟨t, by omega⟩)
  rw [sum_eq_sum_map_of_support k1 (fun y hy => n1 y (left_ne_zero_of_mul hy))
      (fun y hy _ => by
        rcases List.mem_pair.1 hy with rfl | rfl
        · exact L.mem_levelVertices.2 ⟨1, by omega⟩
        · exact L.mem_levelVertices.2 ⟨0, by omega⟩),
    Finset.sum_eq_single_of_mem A₁ (L.mem_levelVertices.2 ⟨1, by omega⟩)
      (fun y hy hne' => by
        obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hy
        rw [c1v y s (by omega)]
        by_contra hn
        have := n6 U₁ dU1 y (left_ne_zero_of_mul hn)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact hne' rfl
        · exact left_ne_zero_of_mul hn (by rw [hsym, h.rows_right.1])
        · exact left_ne_zero_of_mul hn u1V1
        · exact left_ne_zero_of_mul hn u1V2
        · exact left_ne_zero_of_mul hn u1V3)] at e
  rw [c1v A₁ 1 (by omega), hsym U₁, a1U1, one_mul] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0,
    hsym (c 1) (c 0), e01, e12, one_mul] at e
  by_cases hz : L.wgraph.adj A₁ z = 0
  · rw [hz] at e
    rw [show productCount L U₁ (c 2) z = 0 by omega, if_neg]
    rintro (rfl | rfl) <;> simp [hsym A₁, pA1] at hz
    simp [hsym, a1U2] at hz
  · have := n5 A₁ dA1 z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hsym A₁, pA1, if_neg hPU] at e
      simp
      omega
    · exact absurd (by rw [hsym, qA1]) hz
    · rw [a1U1, if_pos rfl] at e
      rw [if_neg (by rintro (h' | h') <;> [exact hPU h'.symm; exact hUU h'.symm])]
      omega
    · rw [a1U2, if_neg hUU] at e
      simp
      omega
    · exact absurd a1U3 hz
    · exact absurd a1U4 hz

/-- The product of `U₁` with the vertex of depth `3`, at the places needed. -/
theorem productCount_three (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃)
    (hst : L.IsStandard) :
    productCount L U₁ (c 3) (c 1) = 0 ∧ productCount L U₁ (c 3) (c 3) = 1 ∧
      productCount L U₁ (c 3) A₁ = 1 ∧ productCount L U₁ (c 3) A₂ = 0 ∧
      productCount L U₁ (c 3) V₁ = 1 := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨dP, -⟩, ⟨dA1, dA2⟩, ⟨dU1, dU2, -⟩, dV1, -⟩ := h.depths
  obtain ⟨-, -, n2, -⟩ := h.nbr_chain
  obtain ⟨-, -, k2, -, -, -, -, -, kPU⟩ := h.nodup
  obtain ⟨pA1, -, pA2, -⟩ := h.rows_five
  obtain ⟨a1U1, a1U2, -⟩ := h.rows_left
  obtain ⟨a2U1, a2U2, -⟩ := h.rows_right
  obtain ⟨⟨u1V1, -⟩, u2V1, -⟩ := h.rows_seven
  obtain ⟨-, c1v, c2v⟩ := h.productCount_low hst
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e12 := h.chain.2 1 (by omega)
  have e23 := h.chain.2 2 (by omega)
  have c3v : ∀ w : L.PrincipalVertex, ∀ t, w.1 + 2 * t = 7 →
      L.wgraph.adj U₁ w + productCount L U₁ (c 3) w =
        L.wgraph.adj P w + L.wgraph.adj U₂ w := fun w t ht => by
    have e := sum_adj_mul_productCount hst (v := U₁) (x := c 2) (w := w) h.even_left
      (L.mem_levelVertices.2 ⟨t + 1, by omega⟩)
    rw [sum_eq_sum_map_of_support k2 (fun y hy => n2 y (left_ne_zero_of_mul hy))
        (fun y hy _ => by
          rcases List.mem_pair.1 hy with rfl | rfl
          · exact L.mem_levelVertices.2 ⟨1, by omega⟩
          · exact L.mem_levelVertices.2 ⟨0, by omega⟩),
      sum_eq_sum_map_of_support kPU
        (fun y hy => by
          have := left_ne_zero_of_mul hy
          rw [c2v] at this
          by_contra hn
          exact this (if_neg (by simpa using hn)))
        (fun y hy _ => by
          rcases List.mem_pair.1 hy with rfl | rfl
          · exact L.mem_levelVertices.2 ⟨2, by omega⟩
          · exact L.mem_levelVertices.2 ⟨1, by omega⟩)] at e
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hsym (c 2) (c 1), e12, e23, one_mul, c2v, true_or, or_true, if_true, c1v w t ht] at e
    exact e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := c3v (c 1) 3 (by omega)
    rw [adj_eq_zero (x := U₁) (by omega) (by omega), adj_eq_zero (x := P) (by omega) (by omega),
      adj_eq_zero (x := U₂) (by omega) (by omega)] at e
    omega
  · have e := c3v (c 3) 2 (by omega)
    rw [adj_eq_zero (x := U₁) (by omega) (by omega), hsym P, h.rows_four.1,
      adj_eq_zero (x := U₂) (by omega) (by omega)] at e
    omega
  · have e := c3v A₁ 1 (by omega)
    rw [hsym U₁, hsym U₂, a1U1, pA1, a1U2] at e
    omega
  · have e := c3v A₂ 1 (by omega)
    rw [hsym U₁, hsym U₂, a2U1, pA2, a2U2] at e
    omega
  · have e := c3v V₁ 0 (by omega)
    rw [u1V1, u2V1, adj_eq_zero (x := P) (by omega) (by omega)] at e
    omega

/-- The linear relations between the products, from the commutation with the adjacency and the
places of the base vertex. -/
theorem relations (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) (hst : L.IsStandard)
    (hU : (evenDual L hst h.even_left ⟨U₁, rfl⟩).1 = U₁) :
    (productCount L U₁ U₁ (c 0) = 1 ∧
      1 ≤ productCount L U₁ U₁ P + productCount L U₁ U₁ Q) ∧
      productCount L U₁ P (c 0) = 0 ∧ productCount L U₁ P (c 2) = 1 ∧
      productCount L U₁ P P + productCount L U₁ P U₂ = 1 ∧
      productCount L U₁ P P + productCount L U₁ P Q = productCount L U₁ A₁ (c 3) ∧
      productCount L U₁ P U₁ ≤ productCount L U₁ A₁ A₁ := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨dP, dQ⟩, ⟨dA1, dA2⟩, ⟨dU1, dU2, -⟩, -⟩ := h.depths
  obtain ⟨n0, n1, n2, n3⟩ := h.nbr_chain
  obtain ⟨n4, n5, n6⟩ := h.nbr_fork
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, -, -⟩ := h.nodup
  obtain ⟨p0, q0⟩ := h.rows_four
  obtain ⟨pA1, qA1, pA2, qA2⟩ := h.rows_five
  obtain ⟨a1U1, a1U2, a1U3, a1U4⟩ := h.rows_left
  obtain ⟨a2U1, a2U2, a2U3, a2U4⟩ := h.rows_right
  obtain ⟨⟨u1V1, u1V2, u1V3⟩, u2V1, u2V2, u2V3⟩ := h.rows_seven
  obtain ⟨c30, c33, c35, c36, c37⟩ := h.productCount_three hst
  obtain ⟨-, -, c2v⟩ := h.productCount_low hst
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  have e01 := h.chain.2 0 (by omega)
  have e12 := h.chain.2 1 (by omega)
  have e23 := h.chain.2 2 (by omega)
  have bR : ∀ x : L.PrincipalVertex, ∀ t, x.1 + 2 * t = 6 →
      productCount L U₁ x (c 0) = if x = U₁ then 1 else 0 := fun x t ht => by
    rw [← h.base_eq, productCount_base_right hst h.even_left
      (L.mem_levelVertices.2 ⟨t, by omega⟩), hU]
  have step : ∀ (x w : L.PrincipalVertex) (t : ℕ) (lx lw : List L.PrincipalVertex),
      w.1 + 2 * t = 6 + x.1 + 1 → lx.Nodup → (∀ z, L.wgraph.adj x z ≠ 0 → z ∈ lx) → lw.Nodup →
      (∀ z, L.wgraph.adj w z ≠ 0 → z ∈ lw) →
      (lx.map fun y => L.wgraph.adj x y * productCount L U₁ y w).sum =
        (lw.map fun z => productCount L U₁ x z * L.wgraph.adj w z).sum := fun x w t lx lw e =>
    sum_map_adj_mul_productCount hst h.even_left (t := t) (by omega)
  have E1 := step (c 3) P 3 _ _ (by omega) k3 n3 k4 (n4 P dP)
  have E2 := step (c 3) U₂ 2 _ _ (by omega) k3 n3 k6 (n6 U₂ dU2)
  have E3 := step P A₁ 3 _ _ (by omega) k4 (n4 P dP) k5 (n5 A₁ dA1)
  have E4 := step A₁ U₁ 3 _ _ (by omega) k5 (n5 A₁ dA1) k6 (n6 U₁ dU1)
  have E5 := step Q A₁ 3 _ _ (by omega) k4 (n4 Q dQ) k5 (n5 A₁ dA1)
  have E6 := step A₂ U₁ 3 _ _ (by omega) k5 (n5 A₂ dA2) k6 (n6 U₁ dU1)
  have E7 := step P (c 1) 5 _ _ (by omega) k4 (n4 P dP) k1 n1
  have E8 := step A₁ (c 0) 6 _ _ (by omega) k5 (n5 A₁ dA1) k0 n0
  have E9 := step U₁ (c 1) 6 _ _ (by omega) k6 (n6 U₁ dU1) k1 n1
  have E9' := step U₁ (c 3) 5 _ _ (by omega) k6 (n6 U₁ dU1) k3 n3
  have E10 := step P (c 3) 4 _ _ (by omega) k4 (n4 P dP) k3 n3
  have E11 := step A₁ (c 2) 5 _ _ (by omega) k5 (n5 A₁ dA1) k2 n2
  have E12 := step U₂ (c 1) 6 _ _ (by omega) k6 (n6 U₂ dU2) k1 n1
  have hP : P ≠ U₁ := fun e => by rw [e] at dP; omega
  have hUU : U₂ ≠ U₁ := fun e => by
    have := h.six.1
    simp [e] at this
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
    one_mul, mul_one, zero_mul, mul_zero, p0, q0, e01, e12, e23, pA1, qA1, pA2, qA2, a1U1, a2U1,
    a1U2, a2U2, a1U3, a2U3, a1U4, a2U4, u1V1, u1V2, u1V3, u2V1, u2V2, u2V3, hsym P (c 3),
    hsym Q (c 3), hsym (c 1) (c 0), hsym (c 2) (c 1), hsym (c 3) (c 2), hsym A₁ P, hsym A₁ Q,
    hsym A₂ P, hsym A₂ Q, hsym U₁ A₁, hsym U₁ A₂, hsym U₂ A₁, hsym U₂ A₂, c33, c35, c36, c37,
    c30, c2v, true_or, or_true, if_true]
    at E1 E2 E3 E4 E5 E6 E7 E8 E9 E9' E10 E11 E12
  have bP := bR P 1 (by omega)
  have bU2 := bR U₂ 0 (by omega)
  have bU1 := bR U₁ 0 (by omega)
  rw [if_neg hP] at bP
  rw [if_neg hUU] at bU2
  rw [if_pos rfl] at bU1
  omega

/-- `U₁ * U₁ = 1 + P`: the weight and the product with `A₁`. -/
theorem square_eq (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃) (hst : L.IsStandard)
    (hU : (evenDual L hst h.even_left ⟨U₁, rfl⟩).1 = U₁)
    (hsQ : L.wgraph.wt U₁ ^ 2 < 1 + L.wgraph.wt Q)
    (hsP : L.wgraph.wt U₁ ^ 2 < 2 + L.wgraph.wt P) :
    L.wgraph.wt U₁ ^ 2 = 1 + L.wgraph.wt P ∧ ∀ z ∈ L.levelVertices 13,
      productCount L U₁ A₁ z = L.wgraph.adj (c 0) z + L.wgraph.adj P z := by
  classical
  obtain ⟨⟨d0, -⟩, ⟨dP, dQ⟩, ⟨dA1, -⟩, ⟨dU1, -⟩, -⟩ := h.depths
  obtain ⟨-, -, n6⟩ := h.nbr_fork
  obtain ⟨-, -, -, -, -, -, k6, k0P, -⟩ := h.nodup
  obtain ⟨a1U1, -⟩ := h.rows_left
  obtain ⟨a2U1, -⟩ := h.rows_right
  obtain ⟨⟨u1V1, u1V2, u1V3⟩, -⟩ := h.rows_seven
  obtain ⟨⟨hone, hPQ⟩, -⟩ := h.relations hst hU
  have hG := L.isGraded_wgraph hst
  have hsum := sum_productCount_mul_wt hst (v := U₁) (x := U₁) h.even_left
  have hle : ∀ l : List L.PrincipalVertex, l.Nodup → (∀ w ∈ l, productCount L U₁ U₁ w ≠ 0) →
      (l.map fun w => (productCount L U₁ U₁ w : ℝ) * L.wgraph.wt w).sum ≤
        L.wgraph.wt U₁ ^ 2 := fun l hl hn => by
    rw [sq, ← hsum, ← List.sum_toFinset _ hl]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
      fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (hG.wt_pos w).le
    by_contra hl'
    exact hn w (List.mem_toFinset.1 hw) (productCount_eq_zero hl')
  have hw0 : L.wgraph.wt (c 0) = 1 := by rw [← h.base_eq]; exact hG.wt_base
  have h0Q : c 0 ≠ Q := fun e => by rw [e] at d0; omega
  have h0P : c 0 ≠ P := fun e => by rw [e] at d0; omega
  have hSQ : productCount L U₁ U₁ Q = 0 := by
    by_contra hn
    have := hle [c 0, Q] (by simpa using h0Q) (by simpa [hone] using hn)
    have h1 : (1 : ℝ) ≤ productCount L U₁ U₁ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hone,
      Nat.cast_one, one_mul, hw0] at this
    nlinarith [le_mul_of_one_le_left (hG.wt_pos Q).le h1]
  have hSP : productCount L U₁ U₁ P = 1 := by
    by_contra hn
    have := hle [c 0, P] k0P (by simp [hone]; omega)
    have h1 : (2 : ℝ) ≤ productCount L U₁ U₁ P := by
      exact_mod_cast (show 2 ≤ productCount L U₁ U₁ P by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hone,
      Nat.cast_one, one_mul, hw0] at this
    nlinarith [mul_le_mul_of_nonneg_right h1 (hG.wt_pos P).le, hG.one_le_wt P]
  have hS : ∀ w, productCount L U₁ U₁ w ≠ 0 → w ∈ [c 0, P] := fun w hw => by
    by_contra hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    have := hle [w, c 0, P] (by simp [hm.1, hm.2, h0P]) (by simp [hw, hone, hSP])
    have h1 : (1 : ℝ) ≤ productCount L U₁ U₁ w := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hw
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hone, hSP,
      Nat.cast_one, one_mul, hw0] at this
    nlinarith [le_mul_of_one_le_left (hG.wt_pos w).le h1, hG.one_le_wt w]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [sq, ← hsum, sum_eq_sum_map_of_support (l := [c 0, P]) k0P
      (fun w hw => hS w fun e => hw (by simp [e])) fun w _ hw => by_contra fun e =>
        hw (by rw [productCount_eq_zero e]; simp)]
    simp [hone, hSP, hw0]
  · have e := sum_adj_mul_productCount hst (v := U₁) (x := U₁) (w := z) h.even_left
      (by rwa [dU1])
    rw [sum_eq_sum_map_of_support k6 (fun y hy => n6 U₁ dU1 y (left_ne_zero_of_mul hy))
        (fun y _ hn => by
          by_contra hm
          refine left_ne_zero_of_mul hn (adj_eq_zero (fun e => hm ?_) fun e => hm ?_)
          · exact L.mem_levelVertices.2 ⟨0, by omega⟩
          · exact L.mem_levelVertices.2 ⟨1, by omega⟩),
      sum_eq_sum_map_of_support (l := [c 0, P]) k0P
        (fun y hy => hS y (left_ne_zero_of_mul hy)) fun y _ hy => by_contra fun hn =>
          left_ne_zero_of_mul hy (productCount_eq_zero hn)] at e
    have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
    simpa [hsym U₁ A₁, hsym U₁ A₂, a1U1, a2U1, u1V1, u1V2, u1V3, hone, hSP] using e

/-- The vertices in the product of `U₁` and `P`. -/
theorem mem_of_productCount_ne_zero (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃)
    (hst : L.IsStandard) (hbase : productCount L U₁ P (c 0) = 0)
    (hA : ∀ z ∈ L.levelVertices 13,
      productCount L U₁ A₁ z = L.wgraph.adj (c 0) z + L.wgraph.adj P z)
    {w : L.PrincipalVertex} (hw : productCount L U₁ P w ≠ 0) :
    w ∈ [c 2, P, Q, U₁, U₂] := by
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨dP, -⟩, ⟨dA1, -⟩, ⟨dU1, -⟩, -⟩ := h.depths
  obtain ⟨n0, n1, -, n3⟩ := h.nbr_chain
  obtain ⟨n4, n5, -⟩ := h.nbr_fork
  obtain ⟨-, -, -, -, -, k5, -⟩ := h.nodup
  have hsym : ∀ y z, L.wgraph.adj y z = L.wgraph.adj z y := L.principalGraph.adj_comm
  by_contra hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  have hlev : w ∈ L.levelVertices 10 := by
    by_contra hn
    exact hw (productCount_eq_zero (by rwa [dU1, dP]))
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hlev
  have e := sum_adj_mul_productCount hst (v := U₁) (x := A₁) (w := w) h.even_left
    (L.mem_levelVertices.2 ⟨t + 1, by omega⟩)
  rw [sum_eq_sum_map_of_support k5 (fun y hy => n5 A₁ dA1 y (left_ne_zero_of_mul hy))
      (fun y _ hn => by
        by_contra hm
        refine left_ne_zero_of_mul hn (adj_eq_zero (fun e => hm ?_) fun e => hm ?_)
        · exact L.mem_levelVertices.2 ⟨0, by omega⟩
        · exact L.mem_levelVertices.2 ⟨1, by omega⟩),
    Finset.sum_eq_zero fun z hz => ?_] at e
  · simp [hsym A₁ P, h.rows_five.1, hw] at e
  by_contra hz'
  have hzl : z ∈ L.levelVertices 11 := by rwa [dU1, dA1] at hz
  obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hzl
  rw [hA z (L.mem_levelVertices.2 ⟨s + 1, by omega⟩)] at hz'
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
  rcases add_ne_zero.1 h1 with h' | h'
  · have := n0 z h'
    simp only [List.mem_singleton] at this
    subst this
    have := n1 w h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact hw hbase
    · exact hl.1 rfl
  · have := n4 P dP z h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl
    · simpa [hl.1, hl.2.1, hl.2.2.1] using n3 w h2
    · have := n5 _ dA1 w h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hl.2.1 rfl
      · exact hl.2.2.1 rfl
      · exact hl.2.2.2.1 rfl
      · exact hl.2.2.2.2 rfl
      · exact h2 h.rows_left.2.2.1
      · exact h2 h.rows_left.2.2.2
    · exact h' h.rows_five.2.2.1

end IsWeedFFour

/-- **No weed F at the fourth depth** whose weights compare as stated. -/
theorem false_of_weedF_four (hst : L.IsStandard) {c : ℕ → L.PrincipalVertex}
    {P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃ : L.PrincipalVertex}
    (h : IsWeedFFour L c P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃)
    {τ : ℝ} (hwc : L.wgraph.wt (c 2) = τ + 1) (hwP : L.wgraph.wt P = τ + L.wgraph.wt U₁)
    (hwU : L.wgraph.wt U₂ = τ * L.wgraph.wt U₁ - τ)
    (hU₂ : L.wgraph.wt U₁ < L.wgraph.wt U₂) (hU₃ : L.wgraph.wt U₁ < L.wgraph.wt U₃)
    (hU₄ : L.wgraph.wt U₁ < L.wgraph.wt U₄)
    (hsQ : L.wgraph.wt U₁ ^ 2 < 1 + L.wgraph.wt Q)
    (hsP : L.wgraph.wt U₁ ^ 2 < 2 + L.wgraph.wt P) : False := by
  classical
  obtain ⟨⟨d0, d1, d2, d3⟩, ⟨dP, dQ⟩, ⟨dA1, -⟩, ⟨dU1, dU2, -⟩, -⟩ := h.depths
  have hself : (evenDual L hst h.even_left ⟨U₁, rfl⟩).1 = U₁ := by
    have hw := traceWeight_evenDual hst h.even_left ⟨U₁, rfl⟩
    change L.wgraph.wt (evenDual L hst h.even_left ⟨U₁, rfl⟩).1 = L.wgraph.wt U₁ at hw
    have hm := (h.six.2 (evenDual L hst h.even_left ⟨U₁, rfl⟩).1).2
      ((evenDual L hst h.even_left ⟨U₁, rfl⟩).2.trans dU1)
    rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hm
    rcases hm with e | e | e | e
    · exact e
    all_goals
      exfalso
      have := (congrArg L.wgraph.wt e).symm.trans hw
      linarith
  obtain ⟨-, hbase, t2, tPU, tPQ, tU⟩ := h.relations hst hself
  obtain ⟨hsq, hA⟩ := h.square_eq hst hself hsQ hsP
  have hA3 : productCount L U₁ A₁ (c 3) = 1 := by
    rw [hA _ (L.mem_levelVertices.2 ⟨5, by omega⟩),
      show L.wgraph.adj P (c 3) = 1 from (L.principalGraph.adj_comm _ _).trans h.rows_four.1,
      IsWeedFFour.adj_eq_zero (x := c 0) (by omega) (by omega)]
  have hA5 : productCount L U₁ A₁ A₁ = 1 := by
    rw [hA _ (L.mem_levelVertices.2 ⟨4, by omega⟩), h.rows_five.1,
      IsWeedFFour.adj_eq_zero (x := c 0) (by omega) (by omega)]
  have hsumT := sum_productCount_mul_wt hst (v := U₁) (x := P) h.even_left
  rw [sum_eq_sum_map_of_support (l := [c 2, P, Q, U₁, U₂])
    (List.nodup_cons.2 ⟨fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e | e <;> rw [e] at d2 <;> omega,
      List.nodup_append.2 ⟨h.four.1, h.six.1.sublist (by simp), fun a ha b hb he => by
        have : a.1 = 4 := (h.four.2 a).1 ha
        rw [← he] at hb
        rcases List.mem_pair.1 hb with e | e <;> rw [e] at this <;> omega⟩⟩)
    (fun w hw => h.mem_of_productCount_ne_zero hst hbase hA fun e => hw (by simp [e]))
    fun w _ hw => by_contra fun e => hw (by rw [productCount_eq_zero e]; simp)] at hsumT
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hwc, t2,
    Nat.cast_one, one_mul] at hsumT
  rw [hA3] at tPQ
  rw [hA5] at tU
  have hr := (L.isGraded_wgraph hst).wt_pos U₁
  have tq : productCount L U₁ P Q = 1 - productCount L U₁ P P := by omega
  have tu : productCount L U₁ P U₂ = 1 - productCount L U₁ P P := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1
      (show productCount L U₁ P P ≤ 1 by omega) with e | e <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 tU with e' | e' <;>
    · rw [e] at tq tu
      simp only [e, e', tq, tu, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, zero_mul,
        one_mul, zero_add, add_zero] at hsumT
      nlinarith [hwP, hwU, hU₂, hsq]

/-- The inequalities at the fourth depth for a squared modulus `X` in `(5, 21 / 4]`, the weights
of `P`, `Q` being `τ + r`, `τ + q` and `r` that of `U₁`: as `r < X - 5 / 2`, the square `r ^ 2` is
below `1 + τ + q` and `2 + τ + r`, and `r` is below the weight `(X - 1) q - τ r` of `U₄`. -/
theorem weedF_four_bounds {X τ R r q : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4)
    (hR : R = X ^ 2 - 4 * X + 3) (hτ : τ = X - 2) (hr : 0 < r) (hq : q = R - τ - r)
    (hquad : X * r ^ 2 + (X * τ - 2 * R) * r - τ * R = 0) :
    r ^ 2 < 1 + (τ + q) ∧ r ^ 2 < 2 + (τ + r) ∧ r < (X - 1) * q - τ * r := by
  subst hR hτ hq
  have hlt : r < X - 5 / 2 := by
    by_contra hge
    push Not at hge
    set c := X - 5 / 2 with hc
    have hfc : 0 < X * c ^ 2 + (X * (X - 2) - 2 * (X ^ 2 - 4 * X + 3)) * c -
        (X - 2) * (X ^ 2 - 4 * X + 3) := by
      rw [hc]
      nlinarith [mul_pos (sub_pos.2 h5) (sub_pos.2 h5)]
    nlinarith [mul_nonneg (sub_nonneg.2 hge)
      (show 0 ≤ X * (r + c) + (X * (X - 2) - 2 * (X ^ 2 - 4 * X + 3)) by
        rw [hc]; nlinarith [mul_nonneg (show 0 ≤ X by linarith) (sub_nonneg.2 hge)])]
  have h1 : r < X ^ 2 - 4 * X + 3 - (X - 2) - r := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [mul_pos (show 0 < X - 1 by linarith) (sub_pos.2 h1)]

end FarTopology.Subf
