/-
The constants and powers of a joined graph.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitGraph
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPerms

/-!
# Constants of a joined graph

The constants and the power of `ħ` of a crossed pairing that two pairings with seam points join to
are those of both graphs, one factor for each seam point and one for each pair of residual
coordinates.

## Main results

* `QuantisationTheory.BVBFV.edgeCount_joinedPairing`
* `QuantisationTheory.BVBFV.crossedWeight_joinedPairing`
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {V₁ : Interaction n M₁ ι}
  {G₁ : GaugeData n M₁ N₁} {V₂ : Interaction n M₂ ι} {G₂ : GaugeData n M₂ N₂}
  {K K₁ K₂ : ℕ} {side : G.Res → Bool} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point} {k : ℕ}
  (S : PartSplit side τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

section Counting

/-- A sum over arguments, those that meet numbered points counted there. -/
theorem sum_elim_seam {H R : Type*} [Fintype H] {m : ℕ} (t : H → (H ⊕ R) ⊕ Fin m)
    (e : Fin m → H ⊕ R) (h : ∀ g r, t g = Sum.inr r ↔ e r = Sum.inl g) (φ : H ⊕ R → ℕ)
    (q : Fin m → ℕ) :
    ∑ g, (t g).elim φ q = ∑ g, (t g).elim φ 0 + ∑ r, (e r).elim (fun _ => q r) 0 := by
  classical
  have h1 : ∀ g, (t g).elim φ q =
      (t g).elim φ 0 + ∑ r, if t g = Sum.inr r then q r else 0 := fun g => by
    rcases t g with x | s <;> simp
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
  simp only [h]
  rcases e r with g | j
  · simp [Sum.inl.injEq]
  · simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The insertions on edges, counted along the list of insertions. -/
theorem card_edges_eq_sum {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    (Finset.univ.filter fun h => (P h).isLeft).card = ∑ h, ((P h).isLeft).toNat := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun h _ => by cases (P h).isLeft <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Sums over the insertions with fields in front. -/
theorem sum_halfEdge_frontRef {K k : ℕ} {τ : Fin K → V.Monomial} (inA : Bool) (i : Fin k → ι)
    (b : List (G.variables ι).Point) (f : HalfEdge V G τ (frontRef inA i b) → ℕ) :
    ∑ h, f h =
      ∑ g, f (behindInsertion inA i b τ g) + ∑ r, f (seamInsertion inA i b τ r) := by
  classical
  have huniv : ∀ (L : List (G.variables ι).Point) (F : HalfEdge V G τ L → ℕ),
      ∑ h, F h = ((insertionList V G τ L).map F).sum := fun L F => by
    rw [← List.sum_toFinset F nodup_insertionList]
    exact Finset.sum_congr (Finset.ext fun h => by simp [mem_insertionList]) fun _ _ => rfl
  rw [huniv, huniv, ((insertionList_frontRef_perm inA i b τ).map f).sum_eq, List.map_append,
    List.sum_append, List.map_map, List.map_map, Fin.sum_univ_def]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The insertions on edges of a graph with fields in front. -/
theorem card_edges_frontGraph {K k : ℕ} {τ : Fin K → V.Monomial} (inA : Bool) (i : Fin k → ι)
    (b : List (G.variables ι).Point) (p : GraphEnd V G τ b ⊕ Fin k → GraphEnd V G τ b ⊕ Fin k)
    (e : Fin k → GraphEnd V G τ b) (hseam : ∀ r, p (Sum.inr r) = Sum.inl (e r))
    (hmeet : ∀ g r, p (Sum.inl (Sum.inl g)) = Sum.inr r ↔ e r = Sum.inl g) :
    (Finset.univ.filter fun h => (frontGraph inA i b τ p h).isLeft).card =
      ∑ g, (p (Sum.inl (Sum.inl g))).elim (fun x => x.isLeft.toNat) 0 +
        2 * ∑ r, (e r).isLeft.toNat := by
  have h0 : ∀ z : GraphEnd V G τ b ⊕ Fin k,
      (behindJoin inA i b τ z).isLeft.toNat = z.elim (fun x => x.isLeft.toNat) fun _ => 1 := by
    rintro ((g | j) | r) <;> rfl
  rw [card_edges_eq_sum, sum_halfEdge_frontRef]
  simp only [frontGraph_behind, frontGraph_seam, h0, hseam, Sum.elim_inl]
  rw [sum_elim_seam (fun g => p (Sum.inl (Sum.inl g))) e hmeet, two_mul, ← add_assoc]
  refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_))
  rcases e r with g | j <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The constants and word lengths of the boundary vertices with fields in front. -/
theorem prod_blockConstant_frontRef {k : ℕ} (inA : Bool) (i : Fin k → ι)
    (b : List (G.variables ι).Point) :
    (∏ x, blockConstant n (blockAt G (frontRef inA i b) x).1
        (blockAt G (frontRef inA i b) x).2.length) =
      (blockConstant n inA 1) ^ k *
        ∏ x, blockConstant n (blockAt G b x).1 (blockAt G b x).2.length ∧
    (∑ x, ((blockAt G (frontRef inA i b) x).2.length : ℤ)) =
      k + ∑ x, ((blockAt G b x).2.length : ℤ) := by
  constructor
  · simp only [Fin.prod_univ_def, finRange_boundaryCount_frontRef, List.map_append, List.map_map,
      List.prod_append, Function.comp_def, blockAt_frontSeamVertex, blockAt_frontBehindVertex,
      List.length_singleton, List.map_const', List.length_finRange, List.prod_replicate]
  · simp only [Fin.sum_univ_def, finRange_boundaryCount_frontRef, List.map_append, List.map_map,
      List.sum_append, Function.comp_def, blockAt_frontSeamVertex, blockAt_frontBehindVertex,
      List.length_singleton, List.map_const', List.length_finRange, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_one, mul_one]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The number of pairs of residual coordinates at seam points. -/
theorem length_crossedPairs_joined :
    (crossedPairs side (joinedPairing S D)).length =
      ∑ r, ((D.end₂ r).isRight && (D.end₁ r).isRight).toNat := by
  rw [(crossedPairs_perm S D).length_eq, List.length_flatMap, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j' <;>
    simp [seamResidualPair, e₁, e₂]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The edges of a joined graph**: those of both graphs, one less for each seam point, and one
more for each pair of residual coordinates. -/
theorem edgeCount_joinedPairing :
    edgeCount V G τ l (pairingGraph (joinedPairing S D)) + k =
      edgeCount V₁ G₁ τ₁ (frontRef false D.1.1 a) (graphFst D) +
        edgeCount V₂ G₂ τ₂ (frontRef true D.1.1 c) (graphSnd D) +
          (crossedPairs side (joinedPairing S D)).length := by
  classical
  have m₁ : ∀ g r, D.1.2.1 (Sum.inl (Sum.inl g)) = Sum.inr r ↔ D.end₁ r = Sum.inl g := fun g r =>
    ⟨fun e => (eq_end₁_of_apply D e).symm, fun e => e ▸ seamPairings_apply_end₁ D r⟩
  have m₂ : ∀ g r, D.1.2.2 (Sum.inl (Sum.inl g)) = Sum.inr r ↔ D.end₂ r = Sum.inl g := fun g r =>
    ⟨fun e => (eq_end₂_of_apply D e).symm, fun e => e ▸ seamPairings_apply_end₂ D r⟩
  have d₁ := Union.two_dvd_card_edges (P := graphFst D)
    (isGraph_pairingGraph ((isEndPairing_frontEnds_iff false D.1.1 a τ₁ (fun _ => 0) 0 _).2 D.2.1))
  have d₂ := Union.two_dvd_card_edges (P := graphSnd D)
    (isGraph_pairingGraph ((isEndPairing_frontEnds_iff true D.1.1 c τ₂ (fun _ => 0) 0 _).2 D.2.2))
  have c₁ : (Finset.univ.filter fun h => (graphFst D h).isLeft).card = _ :=
    card_edges_frontGraph false D.1.1 a D.1.2.1 D.end₁ D.apply_inr₁ m₁
  have c₂ : (Finset.univ.filter fun h => (graphSnd D h).isLeft).card = _ :=
    card_edges_frontGraph true D.1.1 c D.1.2.2 D.end₂ D.apply_inr₂ m₂
  have hj : (Finset.univ.filter fun h => (pairingGraph (joinedPairing S D) h).isLeft).card =
      ∑ g, (D.1.2.1 (Sum.inl (Sum.inl g))).elim (fun x => x.isLeft.toNat) 0 +
        ∑ g, (D.1.2.2 (Sum.inl (Sum.inl g))).elim (fun x => x.isLeft.toNat) 0 +
          2 * ∑ r, ((D.end₁ r).isLeft && (D.end₂ r).isLeft).toNat := by
    rw [card_edges_eq_sum, ← S.halfEdgeEquiv.sum_comp, Fintype.sum_sum_type]
    have j₁ : ∀ g, (pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inl g))).isLeft.toNat =
        (D.1.2.1 (Sum.inl (Sum.inl g))).elim (fun x => x.isLeft.toNat)
          fun r => (D.end₂ r).isLeft.toNat := fun g => by
      have e : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
        joinedPairing_fst S D (Sum.inl g)
      rw [pairingGraph, e, Sum.isLeft_map, isLeft_endEquiv]
      rcases D.1.2.1 (Sum.inl (Sum.inl g)) with x | r <;> rfl
    have j₂ : ∀ g, (pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inr g))).isLeft.toNat =
        (D.1.2.2 (Sum.inl (Sum.inl g))).elim (fun x => x.isLeft.toNat)
          fun r => (D.end₁ r).isLeft.toNat := fun g => by
      have e : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g))) = _ :=
        joinedPairing_snd S D (Sum.inl g)
      rw [pairingGraph, e, Sum.isLeft_map, isLeft_endEquiv]
      rcases D.1.2.2 (Sum.inl (Sum.inl g)) with x | r <;> rfl
    simp only [j₁, j₂]
    rw [sum_elim_seam _ D.end₁ m₁, sum_elim_seam _ D.end₂ m₂]
    have b₁ : ∑ r, (D.end₁ r).elim (fun _ => (D.end₂ r).isLeft.toNat) 0 =
        ∑ r, ((D.end₁ r).isLeft && (D.end₂ r).isLeft).toNat :=
      Finset.sum_congr rfl fun r _ => by
        rcases D.end₁ r with g | j <;> rcases D.end₂ r with h | j' <;> rfl
    have b₂ : ∑ r, (D.end₂ r).elim (fun _ => (D.end₁ r).isLeft.toNat) 0 =
        ∑ r, ((D.end₁ r).isLeft && (D.end₂ r).isLeft).toNat :=
      Finset.sum_congr rfl fun r _ => by
        rcases D.end₁ r with g | j <;> rcases D.end₂ r with h | j' <;> rfl
    omega
  have hr : ∑ r, (D.end₁ r).isLeft.toNat + ∑ r, (D.end₂ r).isLeft.toNat +
      ∑ r, ((D.end₂ r).isRight && (D.end₁ r).isRight).toNat =
        ∑ r, ((D.end₁ r).isLeft && (D.end₂ r).isLeft).toNat + k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := fun r =>
      ((D.end₁ r).isLeft && (D.end₂ r).isLeft).toNat + 1) fun r _ => ?_).trans ?_
    · rcases D.end₁ r with g | j <;> rcases D.end₂ r with h | j' <;> rfl
    · simp [Finset.sum_add_distrib]
  rw [length_crossedPairs_joined, edgeCount, edgeCount, edgeCount]
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The values of the pairs of residual coordinates, one factor for each seam point. -/
theorem prod_value_crossedPairs (u : ℂ)
    (value : (G.variables ι).Point → (G.variables ι).Point → ℂ) :
    (∏ r, Sum.elim (fun _ => (1 : ℂ))
      (fun j => Sum.elim (fun _ => (1 : ℂ))
        (fun j' => u * value (l.get (S.posSnd j.1)) (l.get (S.posFst j'.1))) (D.end₁ r))
      (D.end₂ r)) =
      u ^ (crossedPairs side (joinedPairing S D)).length *
        ((crossedPairs side (joinedPairing S D)).map
          fun ab => value (l.get ab.1) (l.get ab.2)).prod := by
  rw [← List.prod_replicate, ← List.map_const', ← List.prod_map_mul,
    ((crossedPairs_perm S D).map _).prod_eq, List.map_flatMap,
    List.flatMap_def, List.prod_flatten, List.map_map, Fin.prod_univ_def]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j' <;>
    simp [seamResidualPair, e₁, e₂]

end Counting

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The weight of a joined graph by the constants and powers of both graphs.** -/
theorem crossedWeight_joinedPairing (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (bulk : Bool → Set M) (bdry : Bool → Set N)
    (value : (G.variables ι).Point → (G.variables ι).Point → ℂ) :
    crossedWeight V G τ l oM oN bulk bdry side value S.part (joinedPairing S D) =
      hbarMonomial ((-1) ^ ((n + 1) * k) *
          (graphConstant (graphFst D) * graphConstant (graphSnd D) *
            ((-1) ^ (n + 1) * Complex.I) ^ k * (-1) ^ k) *
          (∏ r, Sum.elim (fun _ => (1 : ℂ))
            (fun j => Sum.elim (fun _ => (1 : ℂ))
              (fun j' => (-1) ^ (n + 1) * Complex.I *
                value (l.get (S.posSnd j.1)) (l.get (S.posFst j'.1))) (D.end₁ r)) (D.end₂ r)) *
          configurationIntegral oM oN
            (crossedIntegrand V G τ l bulk bdry side S.part (joinedPairing S D)))
        (graphExponent (graphFst D) + graphExponent (graphSnd D) + k) := by
  have hE := edgeCount_joinedPairing S D
  have hK : K = K₁ + K₂ := by simpa using (Fintype.card_congr S.bulk).symm
  obtain ⟨p₁, s₁⟩ := prod_blockConstant_frontRef (G := G₁) false D.1.1 a
  obtain ⟨p₂, s₂⟩ := prod_blockConstant_frontRef (G := G₂) true D.1.1 c
  have hb : ∀ {R : Type} [CommMonoid R] (f : Bool × List ι → R), ∏ b, f (blockAt G l b) =
      (∏ b, f (blockAt G₁ a b)) * ∏ b, f (blockAt G₂ c b) := fun f => by
    rw [← S.boundary.prod_comp, Fintype.prod_sum_type]
    simp only [S.blockAt_boundary, Sum.elim_inl, Sum.elim_inr]
  have hs : (∑ b, ((blockAt G l b).2.length : ℤ)) =
      ∑ b, ((blockAt G₁ a b).2.length : ℤ) + ∑ b, ((blockAt G₂ c b).2.length : ℤ) := by
    rw [← S.boundary.sum_comp, Fintype.sum_sum_type]
    simp only [S.blockAt_boundary, Sum.elim_inl, Sum.elim_inr]
  rw [prod_value_crossedPairs, crossedWeight, graphConstant, graphConstant, graphExponent,
    graphExponent, hb fun z => blockConstant n z.1 z.2.length, hs, p₁, p₂, s₁, s₂]
  refine congrArg₂ hbarMonomial (congrArg (· * _) ?_) (by omega)
  set u : ℂ := (-1) ^ (n + 1) * Complex.I
  have hu : u ^ 2 = -1 := by
    rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul,
      Complex.I_sq]
  have hseam : blockConstant n false 1 * blockConstant n true 1 = (-1) ^ (n + 1) := by
    simp [blockConstant, pow_succ, mul_assoc, Complex.I_mul_I]
  have hkey : (-1 : ℂ) ^ ((n + 1) * k) *
      (blockConstant n false 1 ^ k * blockConstant n true 1 ^ k) = 1 := by
    rw [← mul_pow, hseam, pow_mul, ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow]
  have hexp : u ^ edgeCount V G τ l (pairingGraph (joinedPairing S D)) =
      u ^ (edgeCount V₁ G₁ τ₁ (frontRef false D.1.1 a) (graphFst D)) *
        u ^ (edgeCount V₂ G₂ τ₂ (frontRef true D.1.1 c) (graphSnd D)) * u ^ k * (-1) ^ k *
          u ^ (crossedPairs side (joinedPairing S D)).length := by
    rw [← pow_add, ← pow_add, mul_assoc, mul_comm ((-1 : ℂ) ^ k), ← mul_assoc, ← pow_add,
      show edgeCount V₁ G₁ τ₁ (frontRef false D.1.1 a) (graphFst D) +
        edgeCount V₂ G₂ τ₂ (frontRef true D.1.1 c) (graphSnd D) + k +
          (crossedPairs side (joinedPairing S D)).length =
        edgeCount V G τ l (pairingGraph (joinedPairing S D)) + 2 * k by omega,
      pow_add, pow_mul, hu, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rw [hexp, show Complex.I ^ K = Complex.I ^ K₁ * Complex.I ^ K₂ from
    (congrArg (Complex.I ^ ·) hK).trans (pow_add _ _ _)]
  linear_combination -(Complex.I ^ K₁ * Complex.I ^ K₂ *
    (∏ b, blockConstant n (blockAt G₁ a b).1 (blockAt G₁ a b).2.length) *
    (∏ b, blockConstant n (blockAt G₂ c b).1 (blockAt G₂ c b).2.length) *
    u ^ (edgeCount V₁ G₁ τ₁ (frontRef false D.1.1 a) (graphFst D)) *
    u ^ (edgeCount V₂ G₂ τ₂ (frontRef true D.1.1 c) (graphSnd D)) * u ^ k * (-1) ^ k *
    u ^ (crossedPairs side (joinedPairing S D)).length *
    ((crossedPairs side (joinedPairing S D)).map
      fun ab => value (l.get ab.1) (l.get ab.2)).prod) * hkey

end QuantisationTheory.BVBFV
