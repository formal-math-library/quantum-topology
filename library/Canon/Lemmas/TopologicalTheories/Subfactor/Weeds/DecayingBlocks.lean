import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Blocks of two graphs that force a smaller copy above them

Two weighted graded graphs with a matching satisfy, at every pair of vertices of equal parity of
depth, an equality of path numbers. A block is two vertices of an even depth of the first graph,
over two of the depth below, together with four vertices of the second graph that continue while
all others of their depth stop, with weights fixed by a scale `ξ` and a ratio `μ` with
`μ ^ 2 + 1 = (d ^ 2 - 3) * μ`. These equalities and the eigenvector equations leave one
possibility for each of the two depths above: a block at the scale `μ * ξ`. Since weights are at
least one, a block with `μ < 1` is impossible.

## Main definitions

* `FarTopology.Subf.IsWeightedTwist`: the matching keeps weights and gives the twisted edges.
* `FarTopology.Subf.IsDecayingBlock`: the block.

## Main results

* `FarTopology.Subf.exists_decayingBlock_above`: a block has a block two depths above it.
* `FarTopology.Subf.false_of_decayingBlock`: there is no block.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

open scoped Classical

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'}
  {T : V' → V → ℕ} {d : ℝ}

/-- Two weighted graded graphs of one eigenvalue, a matching that keeps the weights and twisted
edges that are read through it. -/
structure IsWeightedTwist (D : DepthMatching G G') (T : V' → V → ℕ) (d : ℝ) : Prop where
  /-- The first graph is graded. -/
  graded : G.IsGraded d
  /-- The second graph is graded. -/
  graded' : G'.IsGraded d
  /-- The twisted edges. -/
  twist : IsTwist D T
  /-- The involutions of the first graph keep weights. -/
  wt_left : ∀ v, G.wt (D.leftMap v) = G.wt v
  /-- The involutions of the second graph keep weights. -/
  wt_right : ∀ v, G'.wt (D.rightMap v) = G'.wt v
  /-- Matched vertices have equal weights. -/
  wt_matched : ∀ z z', D.Matched z z' → G'.wt z' = G.wt z

/-- With the two graphs exchanged the hypotheses still hold. -/
theorem IsWeightedTwist.exchange (h : IsWeightedTwist D T d) :
    IsWeightedTwist D.exchange (fun v w => T w v) d := by
  have hswap : ∀ {z : V'} {z' : V}, D.exchange.Matched z z' → D.Matched z' z :=
    fun {z z'} ⟨n, hn, x, hx, hx'⟩ => ⟨n, hn, (D.across n hn).symm x, hx', by
      rw [Equiv.apply_symm_apply, hx]⟩
  refine ⟨h.graded', h.graded, ⟨fun z z' w hm hw hd => ?_, fun z z' v hm hv hd => ?_,
    fun v w l l' hl hl' hmem hmem' => ?_⟩, h.wt_right, h.wt_left, fun z z' hm => ?_⟩
  · obtain ⟨he, -⟩ := (hswap hm).depth
    exact (h.twist.twist_right z' z w (hswap hm) hw hd).trans (h.graded'.adj_comm _ _)
  · obtain ⟨he, -⟩ := (hswap hm).depth
    exact (h.twist.twist_left z' z v (hswap hm) hv hd).trans (h.graded.adj_comm _ _)
  · have key := h.twist.assoc w v l' l hl' hl (fun x => (hmem' x).trans and_comm)
      fun x => (hmem x).trans and_comm
    refine Eq.trans ?_ (key.symm.trans ?_)
    · exact congrArg List.sum (List.map_congr_left fun x _ => by
        rw [h.graded'.adj_comm x w, mul_comm])
    · exact congrArg List.sum (List.map_congr_left fun x _ => by
        rw [h.graded.adj_comm v x, mul_comm])
  · exact (h.wt_matched z' z (hswap hm)).symm

/-- The vertex matched to a vertex of odd depth; the base off the odd depths. -/
noncomputable def acrossMap (D : DepthMatching G G') (z : V) : V' :=
  if h : Odd (G.depth z) then (D.across _ h ⟨z, rfl⟩).1 else G'.base

/-- It is matched. -/
theorem matched_acrossMap {z : V} (h : Odd (G.depth z)) : D.Matched z (acrossMap D z) :=
  ⟨_, h, ⟨z, rfl⟩, rfl, by rw [acrossMap, dif_pos h]⟩

/-- On one odd depth it is the bijection of that depth. -/
theorem acrossMap_coe {n : ℕ} (hn : Odd n) (x : {v // G.depth v = n}) :
    acrossMap D x.1 = (D.across n hn x).1 := by
  obtain ⟨v, rfl⟩ := x
  rw [acrossMap, dif_pos hn]

/-- It keeps the depth. -/
theorem depth_acrossMap {z : V} (h : Odd (G.depth z)) : G'.depth (acrossMap D z) = G.depth z :=
  (matched_acrossMap h).depth.1

/-- It is the only matched vertex. -/
theorem acrossMap_eq_of_matched {z : V} {z' : V'} (h : D.Matched z z') : acrossMap D z = z' := by
  obtain ⟨n, hn, x, rfl, rfl⟩ := h
  exact acrossMap_coe hn x

variable (hW : IsWeightedTwist D T d)
include hW

/-- A sum over an odd depth of the second graph, pulled back to the first. -/
theorem sum_level_acrossMap {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : Odd k) (f : V' → M) :
    ∑ z ∈ G.level k, f (acrossMap D z) = ∑ z' ∈ G'.level k, f z' := by
  refine Finset.sum_bij (fun z _ => acrossMap D z) (fun z hz => ?_) (fun z hz w hw he => ?_)
    (fun z' hz' => ?_) fun _ _ => rfl
  · rw [hW.graded.mem_level] at hz
    rw [hW.graded'.mem_level, depth_acrossMap (hz ▸ hk), hz]
  · rw [hW.graded.mem_level] at hz hw
    rw [acrossMap_coe hk ⟨z, hz⟩, acrossMap_coe hk ⟨w, hw⟩] at he
    exact congrArg Subtype.val ((D.across k hk).injective (Subtype.ext he))
  · rw [hW.graded'.mem_level] at hz'
    refine ⟨((D.across k hk).symm ⟨z', hz'⟩).1, hW.graded.mem_level.2
      ((D.across k hk).symm ⟨z', hz'⟩).2, ?_⟩
    rw [acrossMap_coe hk, Equiv.apply_symm_apply]

omit hW in
/-- Different depths are disjoint. -/
theorem pairwiseDisjoint_level {W : Type*} {H : WGraph W} (hH : H.IsGraded d) (F : Set ℕ) :
    F.PairwiseDisjoint H.level := fun _ _ _ _ hij => Finset.disjoint_left.2 fun _ hx hx' =>
  hij ((hH.mem_level.1 hx).symm.trans (hH.mem_level.1 hx'))

/-- A sum over a depth of the second graph, along the involution. -/
theorem sum_level_rightMap {M : Type*} [AddCommMonoid M] (k : ℕ) (f : V' → M) :
    ∑ y ∈ G'.level k, f (D.rightMap y) = ∑ y ∈ G'.level k, f y :=
  Finset.sum_nbij' D.rightMap D.rightMap
    (fun y hy => by rw [hW.graded'.mem_level] at hy ⊢; rw [D.depth_rightMap, hy])
    (fun y hy => by rw [hW.graded'.mem_level] at hy ⊢; rw [D.depth_rightMap, hy])
    (fun y _ => D.rightMap_rightMap y) (fun y _ => D.rightMap_rightMap y) fun _ _ => rfl

/-- Equal numbers of paths between two vertices of even depth, over the odd depths next to
both. -/
theorem twist_even {v : V'} {w : V} (hv : Even (G'.depth v)) (hw : Even (G.depth w))
    (F : Finset ℕ) (hF : ∀ k, k ∈ F ↔ (k = G'.depth v + 1 ∨ G'.depth v = k + 1) ∧
      (k = G.depth w + 1 ∨ G.depth w = k + 1)) :
    ∑ k ∈ F, ∑ z ∈ G.level k, G.adj w z * G'.adj (acrossMap D z) (D.rightMap v) =
      ∑ k ∈ F, ∑ z ∈ G.level k, G.adj (D.leftMap w) z * G'.adj v (acrossMap D z) := by
  have hodd : ∀ k ∈ F, Odd k := fun k hk => by
    obtain ⟨a, ha⟩ := hw
    rcases ((hF k).1 hk).2 with h | h
    · exact ⟨a, by omega⟩
    · exact ⟨a - 1, by omega⟩
  have hdisj : (F : Set ℕ).PairwiseDisjoint G.level ∧ (F : Set ℕ).PairwiseDisjoint G'.level :=
    ⟨pairwiseDisjoint_level hW.graded _, pairwiseDisjoint_level hW.graded' _⟩
  have key := hW.twist.assoc v w (F.biUnion G.level).toList (F.biUnion G'.level).toList
    (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun x => by
      simp only [Finset.mem_toList, Finset.mem_biUnion, hW.graded.mem_level, exists_eq_right',
        hF])
    fun x => by
      simp only [Finset.mem_toList, Finset.mem_biUnion, hW.graded'.mem_level, exists_eq_right',
        hF]
  rw [Finset.sum_map_toList, Finset.sum_map_toList,
    Finset.sum_biUnion hdisj.1, Finset.sum_biUnion hdisj.2] at key
  refine (Eq.trans ?_ key).trans (Finset.sum_congr rfl fun k hk => ?_)
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun z hz => ?_
    have hz' := hW.graded.mem_level.1 hz
    have := ((hF k).1 hk).1
    rw [hW.twist.twist_right z _ v (matched_acrossMap (hz' ▸ hodd k hk)) hv
      (by rw [depth_acrossMap (hz' ▸ hodd k hk)]; omega), hW.graded.adj_comm w z, mul_comm]
  · rw [← sum_level_acrossMap hW (hodd k hk)]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := hW.graded.mem_level.1 hz
    have := ((hF k).1 hk).2
    rw [hW.twist.twist_left z _ w (matched_acrossMap (hz' ▸ hodd k hk)) hw (by omega), mul_comm]

/-- Equal numbers of paths between two vertices of odd depth, over the even depths next to
both. -/
theorem twist_odd {z₁ z₂ : V} (h₁ : Odd (G.depth z₁)) (h₂ : Odd (G.depth z₂))
    (F : Finset ℕ) (hF : ∀ k, k ∈ F ↔ (k = G.depth z₁ + 1 ∨ G.depth z₁ = k + 1) ∧
      (k = G.depth z₂ + 1 ∨ G.depth z₂ = k + 1)) :
    ∑ k ∈ F, ∑ x ∈ G.level k, G.adj (D.leftMap x) z₁ * G.adj x z₂ =
      ∑ k ∈ F, ∑ y ∈ G'.level k,
        G'.adj (acrossMap D z₁) y * G'.adj (acrossMap D z₂) (D.rightMap y) := by
  have heven : ∀ k ∈ F, Even k := fun k hk => by
    obtain ⟨a, ha⟩ := h₁
    rcases ((hF k).1 hk).1 with h | h
    · exact ⟨a + 1, by omega⟩
    · exact ⟨a, by omega⟩
  have hdisj : (F : Set ℕ).PairwiseDisjoint G.level ∧ (F : Set ℕ).PairwiseDisjoint G'.level :=
    ⟨pairwiseDisjoint_level hW.graded _, pairwiseDisjoint_level hW.graded' _⟩
  have key := hW.twist.assoc (acrossMap D z₁) z₂ (F.biUnion G.level).toList
    (F.biUnion G'.level).toList (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun x => by
      simp only [Finset.mem_toList, Finset.mem_biUnion, hW.graded.mem_level, exists_eq_right',
        hF, depth_acrossMap h₁])
    fun x => by
      simp only [Finset.mem_toList, Finset.mem_biUnion, hW.graded'.mem_level, exists_eq_right',
        hF, depth_acrossMap h₁]
  rw [Finset.sum_map_toList, Finset.sum_map_toList,
    Finset.sum_biUnion hdisj.1, Finset.sum_biUnion hdisj.2] at key
  refine (Eq.trans ?_ key).trans ?_
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun x hx => ?_
    have hx' := hW.graded.mem_level.1 hx
    have := ((hF k).1 hk).1
    rw [hW.twist.twist_left z₁ _ x (matched_acrossMap h₁) (hx' ▸ heven k hk) (by omega)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun y hy => ?_
    have hy' := hW.graded'.mem_level.1 hy
    have := ((hF k).1 hk).2
    rw [hW.twist.twist_right z₂ _ y (matched_acrossMap h₂) (hy' ▸ heven k hk)
      (by rw [depth_acrossMap h₂]; omega)]

/-- A block at the depths `j` and `j + 1` with scale `ξ`: `e` gives the involutions. -/
structure IsDecayingBlock (d μ ξ : ℝ) (D : DepthMatching G G') (j : ℕ) (e : Fin 2)
    (B x : Fin 2 → V) (p q : Fin 2 → V') : Prop where
  /-- The depth below is odd. -/
  odd : Odd j
  /-- The depth of the vertices below. -/
  depth_B : ∀ i, G.depth (B i) = j
  /-- The depth of the vertices of the first graph. -/
  depth_x : ∀ i, G.depth (x i) = j + 1
  /-- The depth of the continuing vertices of the second graph. -/
  depth_p : ∀ i, G'.depth (p i) = j + 1
  /-- The depth of the other two continuing vertices. -/
  depth_q : ∀ i, G'.depth (q i) = j + 1
  /-- The two vertices are different. -/
  injective_x : Function.Injective x
  /-- They exhaust their depth. -/
  exhaust_x : ∀ v, G.depth v = j + 1 → ∃ i, v = x i
  /-- Each has one edge to the depth below. -/
  adj_x : ∀ i z, G.depth z = j → G.adj (x i) z = if z = B i then 1 else 0
  /-- The edges to `p`. -/
  adj_p : ∀ i k, G'.adj (acrossMap D (B i)) (p k) = if i = k then 1 else 0
  /-- No edges to `q`. -/
  adj_q : ∀ i k, G'.adj (acrossMap D (B i)) (q k) = 0
  /-- The edges to the duals of `q`. -/
  adj_dual_q : ∀ i k, G'.adj (acrossMap D (B i)) (D.rightMap (q k)) = if i = k then 1 else 0
  /-- There are no other edges. -/
  adj_only : ∀ i y, G'.depth y = j + 1 → G'.adj (acrossMap D (B i)) y ≠ 0 →
    y = p i ∨ y = D.rightMap (q i)
  /-- The other vertices stop. -/
  leaf : ∀ y, G'.depth y = j + 1 → (∀ i, y ≠ p i ∧ y ≠ q i) → G'.up y = 0
  /-- The involution on `p`. -/
  dual_p : ∀ i, D.rightMap (p i) = p (i + e)
  /-- The involution on `x`. -/
  dual_x : ∀ i, D.leftMap (x i) = x (i + e + 1)
  /-- The weight of `x`. -/
  wt_x : ∀ i, G.wt (x i) = ξ
  /-- The weight of `p`. -/
  wt_p : ∀ i, d ^ 2 * G'.wt (p i) = (d ^ 2 - 1) * ξ
  /-- The weight of `q`. -/
  wt_q : ∀ i, μ * d ^ 2 * G'.wt (q i) = (μ + 1) * ξ
  /-- The weight above `p`. -/
  up_p : ∀ i, d * G'.up (p i) = (μ + 1) * ξ
  /-- The weight above `q`. -/
  up_q : ∀ i, d * G'.up (q i) = ξ

/-- The parent in the second graph of a vertex of the depth above a block. -/
def blockParent (p q : Fin 2 → V') (e : Fin 2) : Bool × Fin 2 → V'
  | (true, i) => p (i + 1)
  | (false, i) => q (i + e + 1)

/-- The four vertices one depth above a block: the heavy ones are those of `true`. -/
structure IsBlockChildren (d μ ξ : ℝ) (D : DepthMatching G G') (j : ℕ) (e : Fin 2)
    (x : Fin 2 → V) (p q : Fin 2 → V') (z : Bool × Fin 2 → V) : Prop where
  /-- Their depth. -/
  depth : ∀ a, G.depth (z a) = j + 2
  /-- They are different. -/
  injective : Function.Injective z
  /-- They exhaust their depth. -/
  exhaust : ∀ v, G.depth v = j + 2 → ∃ a, v = z a
  /-- The edges in the first graph. -/
  adj_x : ∀ a i, G.adj (x i) (z a) = if a.2 = i then 1 else 0
  /-- The edges in the second graph. -/
  adj_parent : ∀ a y, G'.depth y = j + 1 →
    G'.adj (acrossMap D (z a)) y = if y = blockParent p q e a then 1 else 0
  /-- The weight of the heavy ones. -/
  wt_true : ∀ i, d * G.wt (z (true, i)) = (μ + 1) * ξ
  /-- The weight of the light ones. -/
  wt_false : ∀ i, d * G.wt (z (false, i)) = ξ

omit hW in
/-- A sum of squares that is one has one term, equal to one. -/
theorem exists_eq_one_of_sum_mul_self {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∑ i ∈ s, f i * f i = 1) : ∃ i ∈ s, ∀ k ∈ s, f k = if k = i then 1 else 0 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ s, f i * f i ≠ 0)
  rw [← Finset.add_sum_erase _ _ hi] at h
  refine ⟨i, hi, fun k hk => ?_⟩
  rcases eq_or_ne k i with rfl | hki
  · rw [if_pos rfl]
    exact Nat.eq_one_of_mul_eq_one_left (show f k * f k = 1 by omega)
  · have := Finset.single_le_sum (fun a _ => Nat.zero_le (f a * f a))
      (Finset.mem_erase.2 ⟨hki, hk⟩)
    rw [if_neg hki]
    exact mul_self_eq_zero.1 (show f k * f k = 0 by omega)

omit hW in
/-- A pairing that is one has one pair of nonzero terms, both equal to one. -/
theorem existsUnique_of_sum_mul_eq_one {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (h : ∑ i ∈ s, f i * g i = 1) :
    ∃ i ∈ s, f i = 1 ∧ g i = 1 ∧ ∀ k ∈ s, f k ≠ 0 → g k ≠ 0 → k = i := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ s, f i * g i ≠ 0)
  rw [← Finset.add_sum_erase _ _ hi] at h
  have h1 : f i * g i = 1 := by omega
  refine ⟨i, hi, Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1,
    fun k hk hf hg => ?_⟩
  by_contra hki
  have := Finset.single_le_sum (fun a _ => Nat.zero_le (f a * g a))
    (Finset.mem_erase.2 ⟨hki, hk⟩)
  have := Nat.pos_of_ne_zero (mul_ne_zero hf hg)
  omega

variable {μ ξ : ℝ} {j : ℕ} {e : Fin 2} {B x : Fin 2 → V} {p q : Fin 2 → V'}

/-- **The depth above a block** has exactly four vertices. -/
theorem exists_blockChildren (hb : IsDecayingBlock d μ ξ D j e B x p q) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) : ∃ z, IsBlockChildren d μ ξ D j e x p q z := by
  have hG := hW.graded
  have hG' := hW.graded'
  have hd : 0 < d := by
    have := hb.up_q 0
    have := hG.one_le_wt (x 0)
    have := hG'.up_nonneg (q 0)
    rw [hb.wt_x] at *
    nlinarith
  have hξ : 0 < ξ := (hb.wt_x 0) ▸ hG.wt_pos _
  have ho : Odd (j + 2) := hb.odd.add_even even_two
  have he : Even (j + 1) := hb.odd.add_one
  have f2 : ∀ i a : Fin 2, i + a + 1 + a + 1 = i ∧ i + 1 + a = i + a + 1 ∧ i + 1 + 1 = i ∧
      i + a + a = i ∧ i + a + 1 ≠ i + a ∧ i + 1 ≠ i := by decide
  -- the duals of `q` stop
  have qq : ∀ i k, D.rightMap (q i) ≠ q k := fun i k h => by
    have := hb.adj_dual_q i i
    rw [h, hb.adj_q, if_pos rfl] at this
    omega
  have qp : ∀ i k, D.rightMap (q i) ≠ p k := fun i k h => by
    have h' := congrArg D.rightMap h
    rw [D.rightMap_rightMap, hb.dual_p] at h'
    have := hb.adj_q (k + e) i
    rw [h', hb.adj_p, if_pos rfl] at this
    omega
  have hqleaf : ∀ i, G'.up (D.rightMap (q i)) = 0 := fun i =>
    hb.leaf _ (by rw [D.depth_rightMap, hb.depth_q]) fun k => ⟨qp i k, qq i k⟩
  set s := G.level (j + 2) with hs
  have hsd : ∀ z ∈ s, G.depth z = j + 2 := fun z hz => hG.mem_level.1 hz
  have hadd : ∀ z ∈ s, G'.depth (acrossMap D z) = j + 2 := fun z hz => by
    rw [depth_acrossMap ((hsd z hz).symm ▸ ho), hsd z hz]
  -- the edges in the first graph are those to two of the four in the second
  have hrule : ∀ i, ∀ z ∈ s, G.adj (x (i + e + 1)) z =
      G'.adj (acrossMap D z) (q i) + G'.adj (acrossMap D z) (p (i + e)) := by
    intro i z hz
    have key := twist_odd hW (z₁ := z) (z₂ := B i) ((hsd z hz).symm ▸ ho)
      ((hb.depth_B i).symm ▸ hb.odd) {j + 1} fun k => by
        rw [Finset.mem_singleton, hsd z hz, hb.depth_B]; omega
    rw [Finset.sum_singleton, Finset.sum_singleton] at key
    have hL : G.level (j + 1) = Finset.univ.image x := by
      ext v
      rw [hG.mem_level, Finset.mem_image]
      exact ⟨fun h => (hb.exhaust_x v h).imp fun k hk => ⟨Finset.mem_univ _, hk.symm⟩,
        fun ⟨k, _, hk⟩ => hk ▸ hb.depth_x k⟩
    rw [hL, Finset.sum_image fun a _ b _ h => hb.injective_x h,
      Finset.sum_eq_single i (fun k _ hk => by
        rw [hG.adj_comm (x k) (B i), hG.adj_comm (B i), hb.adj_x k _ (hb.depth_B i)]
        rw [if_neg fun h => hk ?_, mul_zero]
        by_contra hne
        have h1 := hb.adj_p i k
        rw [h, hb.adj_p k k, if_pos rfl, if_neg (Ne.symm hne)] at h1
        omega) fun h => absurd (Finset.mem_univ i) h,
      hb.adj_x i _ (hb.depth_B i), if_pos rfl, mul_one, hb.dual_x] at key
    rw [key, ← Finset.sum_subset (s₁ := {q i, p (i + e)}) (fun y hy => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hG'.mem_level.2 (hb.depth_q i)
        · exact hG'.mem_level.2 (hb.depth_p _)) fun y hy hy' => ?_,
      Finset.sum_pair fun h => by
        have := congrArg D.rightMap h
        rw [hb.dual_p, (f2 i e).2.2.2.1] at this
        exact qp i i this,
      hb.adj_dual_q, if_pos rfl, hb.dual_p, (f2 i e).2.2.2.1, hb.adj_p, if_pos rfl, mul_one,
      mul_one]
    by_cases h0 : G'.adj (acrossMap D (B i)) (D.rightMap y) = 0
    · rw [h0, mul_zero]
    · exfalso
      apply hy'
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hb.adj_only i _ (by rw [D.depth_rightMap, hG'.mem_level.1 hy]) h0 with h | h
      · right
        rw [← hb.dual_p, ← h, D.rightMap_rightMap]
      · left
        rw [← D.rightMap_rightMap y, h, D.rightMap_rightMap]
  set P : Fin 2 → V → ℕ := fun i z => G'.adj (acrossMap D z) (p i) with hP
  set Q : Fin 2 → V → ℕ := fun i z => G'.adj (acrossMap D z) (q i) with hQ
  have hu : ∀ i, ∀ z ∈ s, G.adj (x i) z = Q (i + e + 1) z + P (i + 1) z := fun i z hz => by
    have h := hrule (i + e + 1) z hz
    rw [(f2 i e).1, show i + e + 1 + e = i + 1 by omega] at h
    exact h
  -- the equalities at the vertices of the block
  have hpath : ∀ i, ∀ y, G'.depth y = j + 1 →
      G'.adj (acrossMap D (B i)) (D.rightMap y) +
        ∑ z ∈ s, G.adj (x i) z * G'.adj (acrossMap D z) (D.rightMap y) =
      G'.adj (acrossMap D (B (i + e + 1))) y +
        ∑ z ∈ s, G.adj (x (i + e + 1)) z * G'.adj (acrossMap D z) y := by
    intro i y hy
    have key := twist_even hW (v := y) (w := x i) (hy.symm ▸ he) ((hb.depth_x i).symm ▸ he)
      {j, j + 2} fun k => by
        rw [Finset.mem_insert, Finset.mem_singleton, hy, hb.depth_x]; omega
    rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega),
      Finset.sum_eq_single (B i) (fun z hz hne => by
        rw [hb.adj_x i z (hG.mem_level.1 hz), if_neg hne, zero_mul])
        (fun h => absurd (hG.mem_level.2 (hb.depth_B i)) h),
      Finset.sum_eq_single (B (i + e + 1)) (fun z hz hne => by
        rw [hb.dual_x, hb.adj_x _ z (hG.mem_level.1 hz), if_neg hne, zero_mul])
        (fun h => absurd (hG.mem_level.2 (hb.depth_B _)) h),
      hb.dual_x, hb.adj_x i _ (hb.depth_B i), hb.adj_x _ _ (hb.depth_B _), if_pos rfl,
      if_pos rfl, one_mul, one_mul] at key
    simp only [hG'.adj_comm y] at key
    exact key
  have hup0 : ∀ i, ∀ z ∈ s, G'.adj (acrossMap D z) (D.rightMap (q i)) = 0 := fun i z hz => by
    rw [hG'.adj_comm]
    exact (hG'.up_eq_zero_iff _).1 (hqleaf i) _
      (by rw [hadd z hz, D.depth_rightMap, hb.depth_q])
  -- `q` has one neighbour above, orthogonal to those of `p`
  have hqu : ∀ i k, ∑ z ∈ s, G.adj (x i) z * Q k z = if i + e + 1 = k then 1 else 0 := by
    intro i k
    have h := hpath i (D.rightMap (q k)) (by rw [D.depth_rightMap, hb.depth_q])
    rw [D.rightMap_rightMap, hb.adj_q, zero_add, hb.adj_dual_q,
      Finset.sum_eq_zero (s := s) (f := fun z => G.adj (x (i + e + 1)) z *
        G'.adj (acrossMap D z) (D.rightMap (q k))) fun z hz => by rw [hup0 k z hz, mul_zero],
      add_zero] at h
    exact h
  have hexp : ∀ i (f : V → ℕ), ∑ z ∈ s, G.adj (x i) z * f z =
      ∑ z ∈ s, Q (i + e + 1) z * f z + ∑ z ∈ s, P (i + 1) z * f z := fun i f => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z hz => by rw [hu i z hz, add_mul]
  have hne : ∀ (w : V'), G'.depth w = j + 1 → 0 < G'.up w →
      ∃ z ∈ s, G'.adj (acrossMap D z) w ≠ 0 := fun w hw hpos => by
    by_contra hall
    push Not at hall
    refine hpos.ne' ((hG'.up_eq_zero_iff w).2 fun y hy => ?_)
    have h := sum_level_acrossMap hW ho fun z' => G'.adj z' w
    rw [Finset.sum_eq_zero fun z hz => hall z hz] at h
    rw [hG'.adj_comm]
    exact Finset.sum_eq_zero_iff.1 h.symm y (hG'.mem_level.2 (by omega))
  have hupp : ∀ i, 0 < G'.up (p i) := fun i => by nlinarith [hb.up_p i]
  have hupq : ∀ i, 0 < G'.up (q i) := fun i => by nlinarith [hb.up_q i]
  have hQ1 : ∀ k, ∑ z ∈ s, Q k z * Q k z = 1 ∧ ∑ z ∈ s, P (k + e) z * Q k z = 0 ∧
      ∑ z ∈ s, Q (k + 1) z * Q k z = 0 ∧ ∑ z ∈ s, P (k + e + 1) z * Q k z = 0 := by
    intro k
    have h1 := hqu (k + e + 1) k
    have h2 := hqu (k + e) k
    rw [hexp, (f2 k e).1, if_pos rfl, show k + e + 1 + 1 = k + e by omega] at h1
    rw [hexp, show k + e + e + 1 = k + 1 by omega, if_neg (f2 k e).2.2.2.2.2] at h2
    obtain ⟨z, hz, hne'⟩ := hne (q k) (hb.depth_q k) (hupq k)
    have := Finset.single_le_sum (fun a _ => Nat.zero_le (Q k a * Q k a)) hz
    have := Nat.pos_of_ne_zero (mul_ne_zero hne' hne')
    simp only [hQ] at *
    omega
  have hPQ : ∀ i k, ∀ z ∈ s, P i z * Q k z = 0 := fun i k z hz => by
    rcases (show ∀ i k a : Fin 2, i = k + a ∨ i = k + a + 1 by decide) i k e with rfl | rfl
    · exact Finset.sum_eq_zero_iff.1 (hQ1 k).2.1 z hz
    · exact Finset.sum_eq_zero_iff.1 (hQ1 k).2.2.2 z hz
  -- `p` has one neighbour above
  have hsep : ∀ z ∈ s, ¬(P 0 z ≠ 0 ∧ P 1 z ≠ 0) := by
    rintro z hz ⟨h0, h1⟩
    have hd' := hadd z hz
    have ha := wt_le_up_and_wt_le_mul hG' (x := p 0) (y := acrossMap D z)
      (by rw [hd', hb.depth_p]) (by rwa [hG'.adj_comm])
    rw [hW.wt_matched _ _ (matched_acrossMap ((hsd z hz).symm ▸ ho))] at ha
    have hb2 := hG.sum_adj_mul_wt_le z {x 0, x 1}
    rw [Finset.sum_pair fun h => absurd (hb.injective_x h) (by decide), hb.wt_x, hb.wt_x] at hb2
    have e0 : (1 : ℝ) ≤ G.adj z (x 0) := by
      rw [hG.adj_comm, hu 0 z hz]
      exact_mod_cast Nat.le_add_left_of_le (Nat.pos_of_ne_zero (show P (0 + 1) z ≠ 0 from h1))
    have e1 : (1 : ℝ) ≤ G.adj z (x 1) := by
      rw [hG.adj_comm, hu 1 z hz]
      exact_mod_cast Nat.le_add_left_of_le (Nat.pos_of_ne_zero (show P (1 + 1) z ≠ 0 from h0))
    have := hb.up_p 0
    nlinarith [mul_le_mul_of_nonneg_left ha.1 hd.le, mul_le_mul_of_nonneg_right e0 hξ.le,
      mul_le_mul_of_nonneg_right e1 hξ.le]
  have hPP : ∀ i, ∀ z ∈ s, P (i + 1) z * P i z = 0 := fun i z hz => by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · by_contra h
      exact hsep z hz ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
    · by_contra h
      exact hsep z hz ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  have hQQ : ∀ i, ∀ z ∈ s, Q (i + 1) z * Q i z = 0 := fun i z hz =>
    Finset.sum_eq_zero_iff.1 (hQ1 i).2.2.1 z hz
  have hP1 : ∀ k, ∑ z ∈ s, P k z * P k z = 1 := by
    intro k
    have h := hpath (k + e) (p k) (hb.depth_p k)
    rw [hb.dual_p, (f2 k e).2.2.2.1 |> fun _ => hb.adj_p (k + e) (k + e), if_pos rfl,
      hb.adj_p, if_neg (by omega), zero_add] at h
    rw [show k + e + e + 1 = k + 1 by omega] at h
    change 1 + ∑ z ∈ s, G.adj (x (k + e)) z * P (k + e) z =
      ∑ z ∈ s, G.adj (x (k + 1)) z * P k z at h
    rw [hexp, hexp, (f2 k e).2.2.1] at h
    rw [Finset.sum_eq_zero (fun z hz => (mul_comm _ _).trans (hPQ (k + e) _ z hz)),
      Finset.sum_eq_zero (fun z hz => (mul_comm _ _).trans (hPQ k _ z hz)),
      Finset.sum_eq_zero (fun z hz => hPP (k + e) z hz), zero_add, add_zero, zero_add] at h
    exact h.symm
  obtain ⟨zp, hzp⟩ := Classical.axiomOfChoice fun k => exists_eq_one_of_sum_mul_self (hP1 k)
  obtain ⟨zq, hzq⟩ := Classical.axiomOfChoice fun k => exists_eq_one_of_sum_mul_self (hQ1 k).1
  refine ⟨fun a => if a.1 then zp (a.2 + 1) else zq (a.2 + e + 1), ?_⟩
  have zP : ∀ i z, z ∈ s → P i z = if z = zp i then 1 else 0 := fun i z hz => (hzp i).2 z hz
  have zQ : ∀ i z, z ∈ s → Q i z = if z = zq i then 1 else 0 := fun i z hz => (hzq i).2 z hz
  have npq : ∀ i k, zp i ≠ zq k := fun i k h => by
    have := hPQ i k _ (hzp i).1
    rw [zP i _ (hzp i).1, zQ k _ (hzp i).1, if_pos rfl, if_pos h] at this
    omega
  have npp : Function.Injective zp := fun i k h => by
    by_contra hne'
    have := hPP k _ (hzp i).1
    rw [show k + 1 = i by omega, zP i _ (hzp i).1, zP k _ (hzp i).1,
      if_pos rfl, if_pos h] at this
    omega
  have nqq : Function.Injective zq := fun i k h => by
    by_contra hne'
    have := hQQ k _ (hzq i).1
    rw [show k + 1 = i by omega, zQ i _ (hzq i).1, zQ k _ (hzq i).1,
      if_pos rfl, if_pos h] at this
    omega
  have hwt : ∀ (w : V') (z₀ : V), G'.depth w = j + 1 → z₀ ∈ s →
      (∀ z ∈ s, G'.adj (acrossMap D z) w = if z = z₀ then 1 else 0) → G'.up w = G.wt z₀ := by
    intro w z₀ hw hz₀ hrow
    rw [WGraph.up, hw, ← sum_level_acrossMap hW ho, Finset.sum_eq_single z₀
      (fun z hz hne' => by rw [hG'.adj_comm, hrow z hz, if_neg hne', Nat.cast_zero, zero_mul])
      (fun h => absurd hz₀ h), hG'.adj_comm, hrow z₀ hz₀, if_pos rfl, Nat.cast_one, one_mul,
      hW.wt_matched _ _ (matched_acrossMap ((hsd z₀ hz₀).symm ▸ ho))]
  have hmem : ∀ a : Bool × Fin 2, (if a.1 then zp (a.2 + 1) else zq (a.2 + e + 1)) ∈ s := by
    rintro ⟨_ | _, i⟩
    exacts [(hzq _).1, (hzp _).1]
  refine ⟨fun a => hsd _ (hmem a), ?_, fun v hv => ?_, fun a i => ?_, fun a y hy => ?_,
    fun i => ?_, fun i => ?_⟩
  · rintro ⟨_ | _, i⟩ ⟨_ | _, k⟩ h <;>
      simp only [Bool.false_eq_true, if_false, if_true] at h
    · exact congrArg _ (add_right_cancel (add_right_cancel (nqq h)))
    · exact absurd h.symm (npq _ _)
    · exact absurd h (npq _ _)
    · exact congrArg _ (add_right_cancel (npp h))
  · have hv' : v ∈ s := hG.mem_level.2 hv
    obtain ⟨u, hu', hne'⟩ := hG.exists_parent v (by omega)
    obtain ⟨i, rfl⟩ := hb.exhaust_x u (by omega)
    rw [hu i v hv', zP _ v hv', zQ _ v hv'] at hne'
    by_cases h : v = zp (i + 1)
    · exact ⟨(true, i), by simpa using h⟩
    · refine ⟨(false, i), ?_⟩
      by_contra h'
      simp only [Bool.false_eq_true, if_false] at h'
      rw [if_neg h, if_neg h'] at hne'
      exact hne' rfl
  · rw [hu i _ (hmem a), zP _ _ (hmem a), zQ _ _ (hmem a)]
    rcases a with ⟨_ | _, k⟩ <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [if_neg (npq _ _).symm, add_zero]
      exact if_congr ⟨fun h => add_right_cancel (add_right_cancel (nqq h)),
        fun h => by rw [h]⟩ rfl rfl
    · rw [if_neg (npq _ _), zero_add]
      exact if_congr ⟨fun h => add_right_cancel (npp h), fun h => by rw [h]⟩ rfl rfl
  · by_cases hy1 : ∀ i, y ≠ p i ∧ y ≠ q i
    · have hny : y ≠ blockParent p q e a := by
        rcases a with ⟨_ | _, k⟩
        exacts [(hy1 _).2, (hy1 _).1]
      rw [if_neg hny, hG'.adj_comm]
      exact (hG'.up_eq_zero_iff y).1 (hb.leaf y hy hy1) _ (by rw [hadd _ (hmem a), hy])
    · simp only [not_forall, not_and_or, not_not] at hy1
      have ne_pq : ∀ i k, p i ≠ q k := fun i k h => by
        have := hb.adj_q i k
        rw [← h, hb.adj_p, if_pos rfl] at this
        omega
      obtain ⟨i, rfl | rfl⟩ := hy1
      · change P i _ = _
        rw [zP i _ (hmem a)]
        rcases a with ⟨_ | _, k⟩ <;> simp only [Bool.false_eq_true, if_false, if_true, blockParent]
        · rw [if_neg (npq _ _).symm]
          exact (if_neg (ne_pq i _)).symm
        · refine if_congr ⟨fun h => by rw [npp h], fun h => ?_⟩ rfl rfl
          have h' := hb.adj_p i i
          rw [h, hb.adj_p, if_pos rfl] at h'
          split_ifs at h' with hik
          rw [hik]
      · change Q i _ = _
        rw [zQ i _ (hmem a)]
        rcases a with ⟨_ | _, k⟩ <;> simp only [Bool.false_eq_true, if_false, if_true, blockParent]
        · refine if_congr ⟨fun h => by rw [nqq h], fun h => ?_⟩ rfl rfl
          have h' := hb.adj_dual_q i i
          rw [h, hb.adj_dual_q, if_pos rfl] at h'
          split_ifs at h' with hik
          rw [hik]
        · rw [if_neg (npq _ _)]
          exact (if_neg (ne_pq _ i).symm).symm
  · simp only [if_true]
    rw [← hwt (p (i + 1)) _ (hb.depth_p _) (hzp _).1 (fun z hz => zP _ z hz), hb.up_p]
  · simp only [Bool.false_eq_true, if_false]
    rw [← hwt (q (i + e + 1)) _ (hb.depth_q _) (hzq _).1 (fun z hz => zQ _ z hz), hb.up_q]

/-- The first graph above a block: two vertices, one over each heavy child, exchanged as `e`
says, and pairings of one between the children through the second graph. -/
theorem exists_block_above_left (hb : IsDecayingBlock d μ ξ D j e B x p q)
    (hd : 0 < d) (hμ0 : 0 < μ) (hμ : μ ^ 2 + 1 = (d ^ 2 - 3) * μ) (hμ1 : μ ≤ 3 / 4)
    (hμ2 : 0 < μ ^ 2 + μ - 1) {z : Bool × Fin 2 → V}
    (hz : IsBlockChildren d μ ξ D j e x p q z) :
    ∃ x' : Fin 2 → V, (∀ i, G.depth (x' i) = j + 3) ∧ Function.Injective x' ∧
      (∀ v, G.depth v = j + 3 → ∃ i, v = x' i) ∧
      (∀ i a, G.adj (x' i) (z a) = if a = (true, i) then 1 else 0) ∧
      (∀ i, D.leftMap (x' i) = x' (i + e)) ∧ (∀ i, G.wt (x' i) = μ * ξ) ∧
      ∀ a c : Bool × Fin 2, ∑ y ∈ G'.level (j + 3),
          G'.adj (acrossMap D (z a)) y * G'.adj (acrossMap D (z c)) (D.rightMap y) =
        if c.2 = a.2 + e + 1 then 1 else 0 := by
  have hG := hW.graded
  have hG' := hW.graded'
  have hξ : 0 < ξ := (hb.wt_x 0) ▸ hG.wt_pos _
  have ho : Odd (j + 2) := hb.odd.add_even even_two
  set s := G.level (j + 3) with hs
  have hsd : ∀ v ∈ s, G.depth v = j + 3 := fun v hv => hG.mem_level.1 hv
  have hinj := hz.injective
  have hL : G.level (j + 2) = Finset.univ.image z := by
    ext v
    rw [hG.mem_level, Finset.mem_image]
    exact ⟨fun h => (hz.exhaust v h).imp fun k hk => ⟨Finset.mem_univ _, hk.symm⟩,
      fun ⟨k, _, hk⟩ => hk ▸ hz.depth k⟩
  have hLx : G.level (j + 1) = Finset.univ.image x := by
    ext v
    rw [hG.mem_level, Finset.mem_image]
    exact ⟨fun h => (hb.exhaust_x v h).imp fun k hk => ⟨Finset.mem_univ _, hk.symm⟩,
      fun ⟨k, _, hk⟩ => hk ▸ hb.depth_x k⟩
  -- the weight above each child
  have hupz : ∀ a, G.up (z a) = d * G.wt (z a) - ξ := fun a => by
    have h := hG.up_add_sum_level (hz.depth a : G.depth (z a) = j + 1 + 1)
    rw [hLx, Finset.sum_image fun a _ b _ h => hb.injective_x h,
      Finset.sum_eq_single a.2
        (fun i _ hi => by rw [hG.adj_comm, hz.adj_x a i, if_neg hi.symm, Nat.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
      hG.adj_comm, hz.adj_x, if_pos rfl, Nat.cast_one, one_mul, hb.wt_x] at h
    linarith
  have hupT : ∀ i, G.up (z (true, i)) = μ * ξ := fun i => by
    rw [hupz, hz.wt_true]; ring
  have hupF : ∀ i, G.up (z (false, i)) = 0 := fun i => by
    rw [hupz, hz.wt_false]; ring
  have hFleaf : ∀ i, ∀ v ∈ s, G.adj (z (false, i)) v = 0 := fun i v hv =>
    (hG.up_eq_zero_iff _).1 (hupF i) v (by rw [hsd v hv, hz.depth])
  set g : Fin 2 → V → ℕ := fun i v => G.adj (z (true, i)) v with hg
  -- the involution
  have hp2 : ∀ i k, p i = p k → i = k := fun i k h => by
    have h' := hb.adj_p i i
    rw [h, hb.adj_p, if_pos rfl] at h'
    by_contra hne
    rw [if_neg hne] at h'
    omega
  have hq2 : ∀ i k, p i ≠ q k := fun i k h => by
    have := hb.adj_q i k
    rw [← h, hb.adj_p, if_pos rfl] at this
    omega
  have hsel : ∀ k, ∀ a, (p k = blockParent p q e a) ↔ a = (true, k + 1) := by
    rintro k ⟨_ | _, i⟩
    · simp [blockParent, hq2]
    · simp only [blockParent, Prod.mk.injEq, true_and]
      exact ⟨fun h => by rw [hp2 _ _ h]; omega,
        fun h => by rw [h]; congr 1; omega⟩
  have hdual : ∀ i, ∀ v ∈ s, g (i + e) v = g i (D.leftMap v) := by
    intro i v hv
    have he : Even (j + 1) := hb.odd.add_one
    have key := twist_even hW (v := p (i + 1)) (w := v) ((hb.depth_p _).symm ▸ he)
      (by rw [hsd v hv]; exact he.add even_two) {j + 2} fun k => by
        rw [Finset.mem_singleton, hb.depth_p, hsd v hv]; omega
    rw [Finset.sum_singleton, Finset.sum_singleton, hL,
      Finset.sum_image fun a _ b _ h => hinj h, Finset.sum_image fun a _ b _ h => hinj h,
      hb.dual_p, Finset.sum_eq_single (true, i + e) ?_ (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (true, i) ?_ (fun h => absurd (Finset.mem_univ _) h),
      hG'.adj_comm (p (i + 1)), hz.adj_parent _ _ (hb.depth_p _),
      hz.adj_parent _ _ (hb.depth_p _),
      if_pos ((hsel (i + 1 + e) (true, i + e)).2 (by simp only [Prod.mk.injEq, true_and]; omega)),
      if_pos ((hsel (i + 1) (true, i)).2 (by simp only [Prod.mk.injEq, true_and]; omega)), mul_one, mul_one,
      hG.adj_comm v, hG.adj_comm (D.leftMap v)] at key
    · exact key
    · intro a _ ha
      rw [hG'.adj_comm (p (i + 1)), hz.adj_parent _ _ (hb.depth_p _),
        if_neg fun h => ha (((hsel _ _).1 h).trans (by simp only [Prod.mk.injEq, true_and]; omega)),
        mul_zero]
    · intro a _ ha
      rw [hz.adj_parent _ _ (hb.depth_p _),
        if_neg fun h => ha (((hsel _ _).1 h).trans (by simp only [Prod.mk.injEq, true_and]; omega)),
        mul_zero]
  -- each heavy child has one neighbour above
  have hone : ∀ i, (∑ v ∈ s, g i v * g i v = 1) ∧ ∑ v ∈ s, g i v * g (i + 1) v = 0 := by
    intro i
    have hN : 1 ≤ ∑ v ∈ s, g i v * g i v := by
      by_contra h
      have hzero := Finset.sum_eq_zero_iff.1
        (show ∑ v ∈ s, g i v * g i v = 0 by omega)
      have : G.up (z (true, i)) = 0 := (hG.up_eq_zero_iff _).2 fun v hv =>
        mul_self_eq_zero.1 (hzero v (hG.mem_level.2 (by rw [hv, hz.depth])))
      rw [hupT] at this
      nlinarith
    set K := ∑ v ∈ s, g i v * g i v + ∑ v ∈ s, g i v * g (i + 1) v with hK
    set U := ∑ v ∈ s, (g i v : ℝ) * G.up v with hU
    have heq : d ^ 2 * μ * ξ = (K : ℝ) * ((μ + 1) * ξ) + d * U := by
      have h1 : ∀ v ∈ s, d * G.wt v =
          ((g i v : ℝ) + g (i + 1) v) * G.wt (z (true, i)) + G.up v := by
        intro v hv
        have h := hG.up_add_sum_level (hsd v hv : G.depth v = j + 2 + 1)
        rw [hL, Finset.sum_image fun a _ b _ h => hinj h, Fintype.sum_prod_type,
          Fintype.sum_bool, Finset.sum_eq_zero (fun k _ => by
            rw [hG.adj_comm, hFleaf k v hv, Nat.cast_zero, zero_mul] :
            ∀ k ∈ (Finset.univ : Finset (Fin 2)),
              (G.adj v (z (false, k)) : ℝ) * G.wt (z (false, k)) = 0), add_zero] at h
        have hwt : ∀ k, G.wt (z (true, k)) = G.wt (z (true, i)) := fun k =>
          mul_left_cancel₀ hd.ne' (by rw [hz.wt_true, hz.wt_true])
        have hsum : ∀ f : Fin 2 → ℝ, ∑ k, f k = f i + f (i + 1) := fun f => by
          rw [Fin.sum_univ_two]
          rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
          · rfl
          · exact add_comm _ _
        rw [hsum, hwt (i + 1), hG.adj_comm v, hG.adj_comm v, ← add_mul] at h
        simp only [hg]
        linarith
      have h2 : d * (μ * ξ) = ∑ v ∈ s, (g i v : ℝ) * (d * G.wt v) := by
        rw [← hupT i, WGraph.up, hz.depth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      have h3 : d * (μ * ξ) = (K : ℝ) * G.wt (z (true, i)) + U := by
        rw [h2, Finset.sum_congr rfl fun v hv => by rw [h1 v hv], hU, hK]
        push_cast
        rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      linear_combination d * h3 + (K : ℝ) * hz.wt_true i
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun v _ =>
      mul_nonneg (Nat.cast_nonneg _) (hG.up_nonneg v)
    have hX : d ^ 2 * μ = μ ^ 2 + 3 * μ + 1 := by linear_combination -hμ
    rw [hX] at heq
    have hK2 : (K : ℝ) < 3 := by
      by_contra hge
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hge) (by positivity : 0 ≤ (μ + 1) * ξ),
        mul_nonneg hd.le hU0, mul_lt_mul_of_pos_right
          (show μ ^ 2 + 3 * μ + 1 < 3 * (μ + 1) by nlinarith) hξ]
    have hK' : K < 3 := by exact_mod_cast hK2
    by_cases hKeq : K = 2
    · exfalso
      rw [hKeq] at heq
      have hdU : d * U = (μ ^ 2 + μ - 1) * ξ := by push_cast at heq; linarith
      have hUpos : U ≠ 0 := fun h => by rw [h] at hdU; nlinarith
      obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hUpos
      obtain ⟨w, hw, hvw⟩ : ∃ w, G.depth w = G.depth v + 1 ∧ G.adj v w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact right_ne_zero_of_mul hne ((hG.up_eq_zero_iff v).2 hall)
      have hgv : g i v ≠ 0 := fun h => left_ne_zero_of_mul hne (by rw [h, Nat.cast_zero])
      have a1 := wt_le_up_and_wt_le_mul hG hw hvw
      have a2 := wt_le_up_and_wt_le_mul hG (x := z (true, i)) (y := v)
        (by rw [hsd v hv, hz.depth]) hgv
      have a3 : G.up v ≤ U := le_trans
        (le_mul_of_one_le_left (hG.up_nonneg v)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hgv))
        (Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg (g i u)) (hG.up_nonneg u))
          hv)
      have hlow : (μ + 1) * ξ ≤ d ^ 2 * (d * U) := by
        rw [← hz.wt_true i]
        calc d * G.wt (z (true, i)) ≤ d * (d * G.wt v) := mul_le_mul_of_nonneg_left a2.2 hd.le
          _ ≤ d * (d * (d * G.wt w)) := by
            gcongr
            exact a1.2
          _ ≤ d * (d * (d * U)) := by
            gcongr
            exact a1.1.trans a3
          _ = d ^ 2 * (d * U) := by ring
      rw [hdU] at hlow
      have h5 : d ^ 2 * μ * (μ ^ 2 + μ - 1) < (μ + 1) * μ := by
        rw [hX]
        nlinarith [mul_nonneg (sub_nonneg.2 hμ1) hμ0.le, mul_nonneg (sub_nonneg.2 hμ1)
          (sq_nonneg μ)]
      nlinarith [mul_lt_mul_of_pos_right h5 hξ, mul_le_mul_of_nonneg_left hlow hμ0.le]
    · omega
  obtain ⟨x', hx'⟩ := Classical.axiomOfChoice fun i => exists_eq_one_of_sum_mul_self (hone i).1
  have hgx : ∀ i, ∀ v ∈ s, g i v = if v = x' i then 1 else 0 := fun i v hv => (hx' i).2 v hv
  have hxinj : Function.Injective x' := fun i k h => by
    by_contra hne
    have := Finset.sum_eq_zero_iff.1 (hone i).2 (x' i) (hx' i).1
    rw [show i + 1 = k by omega, hgx i _ (hx' i).1, hgx k _ (hx' i).1,
      if_pos rfl, if_pos h] at this
    omega
  have hxd : ∀ i, G.depth (x' i) = j + 3 := fun i => hsd _ (hx' i).1
  have hconj : ∀ i, D.leftMap (x' i) = x' (i + e) := fun i => by
    have hm : D.leftMap (x' i) ∈ s := hG.mem_level.2 (by rw [D.depth_leftMap, hxd])
    have h := hdual (i + e) (x' i) (hx' i).1
    rw [show i + e + e = i by omega, hgx i _ (hx' i).1, if_pos rfl,
      hgx (i + e) _ hm] at h
    by_contra hne
    rw [if_neg hne] at h
    omega
  refine ⟨x', hxd, hxinj, fun v hv => ?_, fun i a => ?_, hconj, fun i => ?_, fun a c => ?_⟩
  · obtain ⟨u, hu, hne⟩ := hG.exists_parent v (by omega)
    obtain ⟨⟨_ | _, i⟩, rfl⟩ := hz.exhaust u (by omega)
    · exact absurd (hFleaf i v (hG.mem_level.2 hv)) hne
    · refine ⟨i, ?_⟩
      by_contra h
      exact hne (by rw [show G.adj (z (true, i)) v = g i v from rfl,
        hgx i v (hG.mem_level.2 hv), if_neg h])
  · rw [hG.adj_comm]
    rcases a with ⟨_ | _, k⟩
    · rw [hFleaf k _ (hx' i).1, if_neg (by simp)]
    · rw [show G.adj (z (true, k)) (x' i) = g k (x' i) from rfl, hgx k _ (hx' i).1]
      simp only [Prod.mk.injEq, true_and]
      exact if_congr ⟨fun h => (hxinj h).symm, fun h => by rw [h]⟩ rfl rfl
  · rw [← hupT i, WGraph.up, hz.depth, Finset.sum_eq_single (x' i)
      (fun v hv hne => by
        rw [show G.adj (z (true, i)) v = g i v from rfl, hgx i v hv, if_neg hne, Nat.cast_zero,
          zero_mul])
      (fun h => absurd (hx' i).1 h),
      show G.adj (z (true, i)) (x' i) = g i (x' i) from rfl, hgx i _ (hx' i).1, if_pos rfl,
      Nat.cast_one, one_mul]
  · -- the pairings
    have key := twist_odd hW (z₁ := z a) (z₂ := z c) ((hz.depth a).symm ▸ ho)
      ((hz.depth c).symm ▸ ho) {j + 1, j + 3} fun k => by
        rw [Finset.mem_insert, Finset.mem_singleton, hz.depth, hz.depth]; omega
    rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega), hLx,
      Finset.sum_image fun a _ b _ h => hb.injective_x h] at key
    have l1 : ∑ i, G.adj (D.leftMap (x i)) (z a) * G.adj (x i) (z c) =
        if c.2 = a.2 + e + 1 then 1 else 0 := by
      rw [Finset.sum_eq_single c.2 (fun i _ hi => by
          rw [hz.adj_x c i, if_neg hi.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hz.adj_x, if_pos rfl, mul_one, hb.dual_x,
        hz.adj_x]
      refine if_congr ?_ rfl rfl
      generalize a.2 = i
      generalize c.2 = k
      omega
    have l2 : ∑ v ∈ s, G.adj (D.leftMap v) (z a) * G.adj v (z c) =
        if a.1 = true ∧ c.1 = true ∧ c.2 = a.2 + e then 1 else 0 := by
      rcases a with ⟨_ | _, i⟩
      · rw [if_neg (by simp)]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hG.adj_comm (D.leftMap v),
          hFleaf i _ (hG.mem_level.2 (by rw [D.depth_leftMap, hsd v hv])), zero_mul]
      rcases c with ⟨_ | _, k⟩
      · rw [if_neg (by simp)]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hG.adj_comm v, hFleaf k v hv, mul_zero]
      have e1 : ∀ v ∈ s, G.adj (D.leftMap v) (z (true, i)) * G.adj v (z (true, k)) =
          g (i + e) v * g k v := fun v hv => by
        rw [hG.adj_comm (D.leftMap v), hG.adj_comm v, hdual i v hv]
      rw [Finset.sum_congr rfl e1]
      simp only [true_and]
      rcases (show ∀ i k a : Fin 2, k = i + a ∨ i + a + 1 = k by decide) i k e with rfl | rfl
      · rw [if_pos rfl]; exact (hone _).1
      · rw [if_neg (by omega)]; exact (hone _).2
    have r1 : ∑ y ∈ G'.level (j + 1),
        G'.adj (acrossMap D (z a)) y * G'.adj (acrossMap D (z c)) (D.rightMap y) =
        if a.1 = true ∧ c.1 = true ∧ c.2 = a.2 + e then 1 else 0 := by
      have hpar : G'.depth (blockParent p q e a) = j + 1 := by
        rcases a with ⟨_ | _, i⟩
        exacts [hb.depth_q _, hb.depth_p _]
      rw [Finset.sum_eq_single (blockParent p q e a) (fun y hy hne => by
          rw [hz.adj_parent a y (hG'.mem_level.1 hy), if_neg hne, zero_mul])
        (fun h => absurd (hG'.mem_level.2 hpar) h), hz.adj_parent a _ hpar, if_pos rfl, one_mul,
        hz.adj_parent c _ (by rw [D.depth_rightMap, hpar])]
      refine if_congr ?_ rfl rfl
      rcases a with ⟨_ | _, i⟩
      · refine iff_of_false (fun h => ?_) (by simp)
        have hd' := hb.adj_dual_q (i + e + 1) (i + e + 1)
        change D.rightMap (q (i + e + 1)) = _ at h
        rw [h, if_pos rfl] at hd'
        rcases c with ⟨_ | _, k⟩ <;> simp only [blockParent] at hd' h
        · rw [hb.adj_q] at hd'; omega
        · have h' := congrArg D.rightMap h
          rw [D.rightMap_rightMap, hb.dual_p] at h'
          exact hq2 _ _ h'.symm
      · change D.rightMap (p (i + 1)) = _ ↔ _
        rw [hb.dual_p, hsel]
        simp only [true_and]
        rcases c with ⟨_ | _, k⟩
        · simp
        · simp only [Prod.mk.injEq, true_and]
          constructor <;> intro h
          · rw [h]; omega
          · rw [h]; omega
    rw [l1, l2, r1] at key
    linarith

/-- **A block has a block above it**, of scale `μ * ξ`. -/
theorem exists_decayingBlock_above (hb : IsDecayingBlock d μ ξ D j e B x p q) (hd : 0 < d)
    (hμ0 : 0 < μ) (hμ : μ ^ 2 + 1 = (d ^ 2 - 3) * μ) (hμ1 : μ ≤ 3 / 4)
    (hμ2 : 0 < μ ^ 2 + μ - 1) :
    ∃ B' x' p' q', IsDecayingBlock d μ (μ * ξ) D (j + 2) (e + 1) B' x' p' q' := by
  have hG' := hW.graded'
  have hξ : 0 < ξ := (hb.wt_x 0) ▸ hW.graded.wt_pos _
  obtain ⟨z, hz⟩ := exists_blockChildren hW hb hμ0 (by linarith)
  obtain ⟨x', hxd, hxinj, hxex, hxadj, hxdual, hxwt, hpair⟩ :=
    exists_block_above_left hW hb hd hμ0 hμ hμ1 hμ2 hz
  have ho : Odd (j + 2) := hb.odd.add_even even_two
  have hX : d ^ 2 * μ = μ ^ 2 + 3 * μ + 1 := by linear_combination -hμ
  set τ : Fin 2 → Fin 2 := fun i => i + e + 1 with hτ
  have ττ : ∀ i, τ (τ i) = i := fun i => by simp only [hτ]; omega
  have hpos : ∀ i, τ i = i + e + 1 := fun _ => rfl
  set s := G'.level (j + 3) with hs
  have hsd : ∀ y ∈ s, G'.depth y = j + 3 := fun y hy => hG'.mem_level.1 hy
  have hconj : ∀ y ∈ s, D.rightMap y ∈ s := fun y hy =>
    hG'.mem_level.2 (by rw [D.depth_rightMap, hsd y hy])
  set f : Bool × Fin 2 → V' → ℕ := fun a y => G'.adj (acrossMap D (z a)) y with hf
  -- edges into the new depth from the four vertices
  have hsum : ∀ (F : V' → ℝ), ∑ z' ∈ G'.level (j + 2), F z' =
      ∑ a, F (acrossMap D (z a)) := fun F => by
    rw [← sum_level_acrossMap hW ho, show G.level (j + 2) = Finset.univ.image z from by
      ext v
      rw [hW.graded.mem_level, Finset.mem_image]
      exact ⟨fun h => (hz.exhaust v h).imp fun k hk => ⟨Finset.mem_univ _, hk.symm⟩,
        fun ⟨k, _, hk⟩ => hk ▸ hz.depth k⟩, Finset.sum_image fun a _ b _ h => hz.injective h]
  have hzd : ∀ a, G'.depth (acrossMap D (z a)) = j + 2 := fun a => by
    rw [depth_acrossMap ((hz.depth a).symm ▸ ho), hz.depth]
  have hzw : ∀ a, G'.wt (acrossMap D (z a)) = G.wt (z a) := fun a =>
    hW.wt_matched _ _ (matched_acrossMap ((hz.depth a).symm ▸ ho))
  have heig : ∀ y ∈ s, d * G'.wt y = ∑ a, (f a y : ℝ) * G.wt (z a) + G'.up y := fun y hy => by
    rw [← hG'.up_add_sum_level (hsd y hy : G'.depth y = j + 2 + 1), add_comm,
      hsum fun z' => (G'.adj y z' : ℝ) * G'.wt z']
    simp only [hzw, hf, hG'.adj_comm y]
  have hparent : ∀ y ∈ s, ∃ a, f a y ≠ 0 := fun y hy => by
    by_contra hall
    push Not at hall
    obtain ⟨u, hu, hne⟩ := hG'.exists_parent y (by rw [hsd y hy]; omega)
    have h := hsum fun z' => if z' = u then (1 : ℝ) else 0
    rw [Finset.sum_ite_eq', if_pos (hG'.mem_level.2 (by have := hsd y hy; omega))] at h
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← h]; norm_num :
      ∑ a, (if acrossMap D (z a) = u then (1 : ℝ) else 0) ≠ 0)
    obtain rfl : acrossMap D (z a) = u := by by_contra h'; exact ha (if_neg h')
    exact hne (hall a)
  -- vertices meet only pairs of indices exchanged by `τ`
  have hblock : ∀ a c, ∀ y ∈ s, f a y ≠ 0 → f c (D.rightMap y) ≠ 0 → c.2 = τ a.2 := by
    intro a c y hy ha hc
    by_contra hne
    have h := hpair a c
    rw [if_neg hne] at h
    exact mul_ne_zero ha hc (Finset.sum_eq_zero_iff.1 h y hy)
  have hsame : ∀ a c, ∀ y ∈ s, f a y ≠ 0 → f c y ≠ 0 → c.2 = a.2 := by
    intro a c y hy ha hc
    obtain ⟨b, hb'⟩ := hparent _ (hconj y hy)
    rw [← ττ c.2, ← hblock c b y hy hc hb', hblock a b y hy ha hb', ττ]
  obtain ⟨cov, hcov⟩ := Classical.axiomOfChoice fun a : Bool × Bool × Fin 2 =>
    existsUnique_of_sum_mul_eq_one (f := f (a.1, a.2.2))
      (g := fun y => f (a.2.1, τ a.2.2) (D.rightMap y))
      ((hpair (a.1, a.2.2) (a.2.1, τ a.2.2)).trans (if_pos rfl))
  have cmem : ∀ a b i, cov (a, b, i) ∈ s := fun a b i => (hcov (a, b, i)).1
  have c1 : ∀ a b i, f (a, i) (cov (a, b, i)) = 1 := fun a b i => (hcov (a, b, i)).2.1
  have c2 : ∀ a b i, f (b, τ i) (D.rightMap (cov (a, b, i))) = 1 := fun a b i =>
    (hcov (a, b, i)).2.2.1
  have cuniq : ∀ a b i, ∀ y ∈ s, f (a, i) y ≠ 0 → f (b, τ i) (D.rightMap y) ≠ 0 →
      y = cov (a, b, i) := fun a b i => (hcov (a, b, i)).2.2.2
  have ctwin : ∀ a b i, D.rightMap (cov (a, b, i)) = cov (b, a, τ i) := fun a b i =>
    cuniq b a (τ i) _ (hconj _ (cmem a b i)) (by rw [c2]; omega)
      (by rw [D.rightMap_rightMap, ττ, c1]; omega)
  have hfin2 : ∀ i k : Fin 2, k = i ∨ k = i + 1 := by decide
  have hrows : ∀ a i, ∀ y ∈ s, f (a, i) y ≠ 0 →
      y = cov (a, true, i) ∨ y = cov (a, false, i) := by
    intro a i y hy ha
    obtain ⟨⟨b, k⟩, hb'⟩ := hparent _ (hconj y hy)
    obtain rfl : k = τ i := hblock (a, i) (b, k) y hy ha hb'
    cases b
    · exact Or.inr (cuniq a false i y hy ha hb')
    · exact Or.inl (cuniq a true i y hy ha hb')
  have hwblock : ∀ i, ∀ y ∈ s, (∃ a, f (a, i) y ≠ 0) → d * G'.wt y =
      (f (true, i) y : ℝ) * G.wt (z (true, i)) + (f (false, i) y : ℝ) * G.wt (z (false, i)) +
        G'.up y := by
    rintro i y hy ⟨a, ha⟩
    rw [heig y hy, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : ∀ b, f (b, i + 1) y = 0 := fun b => by
      by_contra h
      exact absurd (hsame (a, i) (b, i + 1) y hy ha h) (show i + 1 ≠ i by omega)
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · simp only [show (0 : Fin 2) + 1 = 1 from rfl] at h0
      simp [h0 true, h0 false]
    · simp only [show (1 : Fin 2) + 1 = 0 from rfl] at h0
      simp [h0 true, h0 false]
  have hwT : ∀ i, d * G.wt (z (true, i)) = (μ + 1) * ξ := hz.wt_true
  have hwF : ∀ i, d * G.wt (z (false, i)) = ξ := hz.wt_false
  -- the weights above the four vertices
  have hupR : ∀ a, G'.up (acrossMap D (z a)) =
      d * G.wt (z a) - G'.wt (blockParent p q e a) := fun a => by
    have h := hG'.up_add_sum_level (hzd a : G'.depth (acrossMap D (z a)) = j + 1 + 1)
    have hpar : G'.depth (blockParent p q e a) = j + 1 := by
      rcases a with ⟨_ | _, i⟩
      exacts [hb.depth_q _, hb.depth_p _]
    rw [Finset.sum_eq_single (blockParent p q e a) (fun y hy hne => by
        rw [hz.adj_parent a y (hG'.mem_level.1 hy), if_neg hne, Nat.cast_zero, zero_mul])
      (fun h => absurd (hG'.mem_level.2 hpar) h), hz.adj_parent a _ hpar, if_pos rfl,
      Nat.cast_one, one_mul, hzw] at h
    linarith
  have hupT : ∀ i, d ^ 2 * G'.up (acrossMap D (z (true, i))) = (d ^ 2 * μ + 1) * ξ := fun i => by
    rw [hupR, hwT]
    have := hb.wt_p (i + 1)
    change _ * (_ - G'.wt (p (i + 1))) = _
    linear_combination -this
  have hupF : ∀ i, μ * d ^ 2 * G'.up (acrossMap D (z (false, i))) =
      (μ ^ 2 + 2 * μ) * ξ := fun i => by
    rw [hupR, hwF]
    have := hb.wt_q (i + e + 1)
    change _ * (_ - G'.wt (q (i + e + 1))) = _
    linear_combination -this + ξ * hX
  -- the duals of the neighbours above the light vertices stop
  have hstop : ∀ i, ∀ y ∈ s, f (false, i) y ≠ 0 → G'.up (D.rightMap y) = 0 := by
    intro i y hy hfy
    have h1 : d * G'.up (acrossMap D (z (false, i))) = G.wt (z (true, τ i)) + G.wt (z (false, τ i))
        + ∑ w ∈ s, (f (false, i) w : ℝ) * G'.up (D.rightMap w) := by
      rw [WGraph.up, hzd, Finset.mul_sum]
      calc ∑ w ∈ s, d * ((f (false, i) w : ℝ) * G'.wt w)
          = ∑ w ∈ s, (∑ c, (f (false, i) w * f c (D.rightMap w) : ℝ) * G.wt (z c) +
              (f (false, i) w : ℝ) * G'.up (D.rightMap w)) :=
            Finset.sum_congr rfl fun w hw => by
              rw [← hW.wt_right w, ← mul_assoc, mul_comm d, mul_assoc,
                heig _ (hconj w hw), mul_add, Finset.mul_sum]
              simp only [mul_assoc]
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          simp only [← Finset.sum_mul]
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          have hv : ∀ c, (∑ w ∈ s, (f (false, i) w : ℝ) * f c (D.rightMap w)) =
              if c.2 = τ i then 1 else 0 := fun c => by
            have := congrArg (Nat.cast (R := ℝ)) (hpair (false, i) c)
            push_cast at this
            exact this
          simp only [hv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hU : ∑ w ∈ s, (f (false, i) w : ℝ) * G'.up (D.rightMap w) = 0 := by
      have h2 := hupF i
      have h3 := hwT (τ i)
      have h4 := hwF (τ i)
      refine mul_left_cancel₀ (mul_pos hμ0 hd).ne' ?_
      rw [mul_zero]
      linear_combination (-μ * d) * h1 + h2 - μ * h3 - μ * h4
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun w _ => mul_nonneg (Nat.cast_nonneg (f (false, i) w)) (hG'.up_nonneg _)).1 hU y hy
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hfy)
  have hne : ∀ i, cov (false, false, i) ≠ cov (false, true, i) := by
    intro i h
    set y := cov (false, false, i) with hy
    have hys : y ∈ s := cmem _ _ _
    have hl' : G'.up (D.rightMap y) = 0 := hstop i y hys (by rw [c1]; omega)
    have hl : G'.up y = 0 := by
      have := hstop (τ i) (D.rightMap y) (hconj y hys) (by rw [hy, c2]; omega)
      rwa [D.rightMap_rightMap] at this
    have hw' := hwblock (τ i) (D.rightMap y) (hconj y hys) ⟨false, by rw [hy, c2]; omega⟩
    have hw := hwblock i y hys ⟨false, by rw [hy, c1]; omega⟩
    rw [hW.wt_right, hl', hy, c2, ← hy, h, c2, ← h] at hw'
    rw [hl, hy, c1, ← hy] at hw
    have hfT : f (true, i) y = 1 := by
      have e1 := hwT i
      have e2 := hwT (τ i)
      have e3 := hwF i
      have e4 := hwF (τ i)
      have : ((f (true, i) y : ℝ) - 1) * ((μ + 1) * ξ) = 0 := by
        linear_combination d * hw' - d * hw - (f (true, i) y : ℝ) * e1 + e2 - e3 + e4
      exact_mod_cast sub_eq_zero.1
        ((mul_eq_zero.1 this).resolve_right (mul_pos (by linarith) hξ).ne')
    have hall : ∀ w ∈ s, f (true, i) w ≠ 0 → w = y := fun w hw'' hne' => by
      rcases hrows true i w hw'' hne' with rfl | rfl
      · refine (cuniq true true i y hys (by omega) ?_).symm
        rw [h, c2]; omega
      · refine (cuniq true false i y hys (by omega) ?_).symm
        rw [c2]; omega
    have hup : G'.up (acrossMap D (z (true, i))) = G'.wt y := by
      rw [WGraph.up, hzd, Finset.sum_eq_single y
        (fun w hw'' hne' => by
          rw [show G'.adj (acrossMap D (z (true, i))) w = f (true, i) w from rfl,
            not_not.1 (fun h' => hne' (hall w hw'' h') : ¬ f (true, i) w ≠ 0),
            Nat.cast_zero, zero_mul])
        (fun h' => absurd hys h'),
        show G'.adj (acrossMap D (z (true, i))) y = f (true, i) y from rfl, hfT, Nat.cast_one,
        one_mul]
    have := hupT i
    rw [hup] at this
    rw [hfT] at hw
    have e1 := hwT i
    have e3 := hwF i
    push_cast at hw
    nlinarith [mul_pos hξ hμ0]
  -- the rows of the covers
  have hFT : ∀ i, f (true, τ i) (D.rightMap (cov (false, false, i))) = 0 := fun i => by
    by_contra h
    exact hne i (cuniq false true i _ (cmem _ _ _) (by rw [c1]; omega) h)
  have hFF : ∀ i, f (true, i) (cov (false, false, i)) = 0 := fun i => by
    have := hFT (τ i)
    rwa [ττ, ctwin, ττ] at this
  have hQF : ∀ i, f (false, τ i) (D.rightMap (cov (false, true, i))) = 0 := fun i => by
    by_contra h
    exact hne i (cuniq false false i _ (cmem _ _ _) (by rw [c1]; omega) h).symm
  have hqw : ∀ i, d * G'.wt (cov (false, true, i)) = G.wt (z (true, τ i)) := fun i => by
    have h := hwblock (τ i) _ (hconj _ (cmem false true i)) ⟨true, by rw [c2]; omega⟩
    rw [hW.wt_right, c2, hQF, hstop i _ (cmem _ _ _) (by rw [c1]; omega)] at h
    simpa using h
  have hQT : ∀ i, f (true, i) (cov (false, true, i)) = 0 := fun i => by
    by_contra hpos'
    set y := cov (false, true, i) with hy
    have hys : y ∈ s := cmem _ _ _
    have htt : y = cov (true, true, i) := cuniq true true i y hys hpos' (by rw [hy, c2]; omega)
    have hall : ∀ w ∈ s, f (true, τ i) w ≠ 0 → w = D.rightMap y := fun w hw'' hne' => by
      rcases hrows true (τ i) w hw'' hne' with rfl | rfl
      · rw [htt, ctwin]
      · rw [hy, ctwin]
    have hup : G'.up (acrossMap D (z (true, τ i))) = G'.wt y := by
      rw [WGraph.up, hzd, Finset.sum_eq_single (D.rightMap y)
        (fun w hw'' hne' => by
          rw [show G'.adj (acrossMap D (z (true, τ i))) w = f (true, τ i) w from rfl,
            not_not.1 (fun h' => hne' (hall w hw'' h') : ¬ f (true, τ i) w ≠ 0),
            Nat.cast_zero, zero_mul])
        (fun h' => absurd (hconj y hys) h'),
        show G'.adj (acrossMap D (z (true, τ i))) (D.rightMap y) = f (true, τ i) (D.rightMap y)
          from rfl, hy, c2, Nat.cast_one, one_mul, hW.wt_right]
    have h1 := hupT (τ i)
    have h2 := hqw i
    rw [hup, hy] at h1
    have e2 := hwT (τ i)
    nlinarith [mul_pos hξ hμ0]
  have hPF : ∀ i, f (false, i) (cov (true, true, i)) = 0 := fun i => by
    by_contra h
    rcases hrows false i _ (cmem true true i) h with h' | h'
    · have := c1 true true i
      rw [h', hQT] at this
      omega
    · have := c1 true true i
      rw [h', hFF] at this
      omega
  have hdiff : ∀ i, cov (true, true, i) ≠ cov (true, false, i) := fun i h => by
    have := c2 true false i
    rw [← h, ctwin, hPF] at this
    omega
  have hupP : ∀ i, G'.up (acrossMap D (z (true, i))) =
      G'.wt (cov (true, true, i)) + G'.wt (cov (true, false, i)) := fun i => by
    rw [WGraph.up, hzd, ← Finset.sum_subset
      (s₁ := {cov (true, true, i), cov (true, false, i)})
      (fun w hw => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> exact cmem _ _ _)
      (fun w hw hw' => ?_), Finset.sum_pair (hdiff i)]
    · change (f (true, i) _ : ℝ) * _ + (f (true, i) _ : ℝ) * _ = _
      rw [c1, c1, Nat.cast_one, one_mul, one_mul]
    · rw [Finset.mem_insert, Finset.mem_singleton] at hw'
      rw [not_not.1 (fun h => hw' (hrows true i w hw h) :
        ¬ G'.adj (acrossMap D (z (true, i))) w ≠ 0), Nat.cast_zero, zero_mul]
  have hpw : ∀ i, d ^ 2 * G'.wt (cov (true, true, i)) = (d ^ 2 - 1) * (μ * ξ) := fun i => by
    have h1 := hupT i
    have h2 := hqw (τ i)
    rw [hupP] at h1
    rw [ττ] at h2
    have h3 := hW.wt_right (cov (true, false, i))
    have h4 := hwT i
    rw [ctwin true false i] at h3
    linear_combination h1 - d * h2 - h4 + d ^ 2 * h3
  refine ⟨fun i => z (true, i), x', fun i => cov (true, true, i),
    fun i => cov (false, true, τ i), ?_⟩
  refine ⟨ho, fun i => hz.depth _, hxd, fun i => hsd _ (cmem _ _ _),
    fun i => hsd _ (cmem _ _ _), hxinj, hxex, fun i v hv => ?_, fun i k => ?_, fun i k => ?_,
    fun i k => ?_, fun i y hy hfy => ?_, fun y hy hy' => ?_, fun i => ?_, fun i => ?_, hxwt,
    hpw, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨a, rfl⟩ := hz.exhaust v hv
    rw [hxadj i a]
    exact if_congr ⟨fun h => by rw [h], fun h => hz.injective h⟩ rfl rfl
  · rcases eq_or_ne i k with rfl | hik
    · rw [if_pos rfl]
      exact c1 _ _ _
    · rw [if_neg hik]
      by_contra h
      exact hik (hsame (true, k) (true, i) _ (cmem _ _ _) (by rw [c1]; omega) h)
  · change f (true, i) _ = 0
    by_contra h
    obtain rfl : i = τ k := hsame (false, τ k) (true, i) _ (cmem _ _ _) (by rw [c1]; omega) h
    exact h (hQT _)
  · rw [ctwin, ττ]
    rcases eq_or_ne i k with rfl | hik
    · rw [if_pos rfl]
      exact c1 _ _ _
    · rw [if_neg hik]
      by_contra h
      exact hik (hsame (true, k) (true, i) _ (cmem _ _ _) (by rw [c1]; omega) h)
  · rw [ctwin, ττ]
    exact hrows true i y (hG'.mem_level.2 hy) hfy
  · have hys : y ∈ s := hG'.mem_level.2 hy
    obtain ⟨⟨a, i⟩, ha⟩ := hparent y hys
    cases a
    · rcases hrows false i y hys ha with rfl | rfl
      · exact absurd (by rw [ττ]) (hy' (τ i)).2
      · have := hstop (τ i) (D.rightMap (cov (false, false, i))) (hconj _ hys)
          (by rw [c2]; omega)
        rwa [D.rightMap_rightMap] at this
    · rcases hrows true i y hys ha with rfl | rfl
      · exact absurd rfl (hy' i).1
      · have := hstop (τ i) (cov (false, true, τ i)) (cmem _ _ _) (by rw [c1]; omega)
        rwa [ctwin, ττ] at this
  · rw [ctwin]
    congr 1
    simp only [hpos, add_assoc]
  · rw [hxdual]
    congr 1
    omega
  · have h2 := hqw (τ i)
    rw [ττ] at h2
    have h4 := hwT i
    linear_combination (μ * d) * h2 + μ * h4
  · have h1 := hwblock i _ (cmem true true i) ⟨true, by rw [c1]; omega⟩
    rw [c1, hPF] at h1
    push_cast at h1
    have h2 := hpw i
    have h3 := hwT i
    linear_combination -d * h1 + h2 - h3 + ξ * hX
  · have h1 := hwblock (τ i) _ (cmem false true (τ i)) ⟨false, by rw [c1]; omega⟩
    rw [c1, hQT] at h1
    push_cast at h1
    have h2 := hqw (τ i)
    rw [ττ] at h2
    have h3 := hwT i
    have h4 := hwF (τ i)
    linear_combination -d * h1 + d * h2 + h3 - h4

/-- **No block.** The scales of the blocks above a block decay, but weights are at least one. -/
theorem false_of_decayingBlock (hb : IsDecayingBlock d μ ξ D j e B x p q) (hd : 0 < d)
    (hμ0 : 0 < μ) (hμ : μ ^ 2 + 1 = (d ^ 2 - 3) * μ) (hμ1 : μ ≤ 3 / 4)
    (hμ2 : 0 < μ ^ 2 + μ - 1) : False := by
  have hall : ∀ n : ℕ, ∃ i e' B' x' p' q',
      IsDecayingBlock d μ (μ ^ n * ξ) D i e' B' x' p' q' := by
    intro n
    induction n with
    | zero => exact ⟨j, e, B, x, p, q, by rwa [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨i, e', B', x', p', q', h⟩ := ih
      obtain ⟨B'', x'', p'', q'', h'⟩ :=
        exists_decayingBlock_above hW h hd hμ0 hμ hμ1 hμ2
      exact ⟨i + 2, e' + 1, B'', x'', p'', q'', by rwa [pow_succ', mul_assoc]⟩
  have hξ : 0 < ξ := (hb.wt_x 0) ▸ hW.graded.wt_pos _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hξ) (show μ < 1 by linarith)
  obtain ⟨i, e', B', x', p', q', h⟩ := hall n
  have h1 := hW.graded.one_le_wt (x' 0)
  rw [h.wt_x] at h1
  have := mul_lt_mul_of_pos_right hn hξ
  rw [inv_mul_cancel₀ hξ.ne'] at this
  linarith

end FarTopology.Subf
