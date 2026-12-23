import Canon.Lemmas.SmallIndexSubfactors.Duality.TwistedGraphs
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation

/-!
# The matching of the depths given by duality

For a standard λ-lattice the involutions of the even depths of the two principal graphs and the
bijections of their odd depths form a `DepthMatching`: the form in which the search over pairs of
truncated graphs reads duality. It preserves the weights, and the twisted edges are the edges of
the graphs through it.

## Main results

* `SmallIndexSubfactors.depthMatching`: the matching.
* `SmallIndexSubfactors.wt_depthMatching_left`, `wt_depthMatching_right`,
  `wt_depthMatching_across`: the weights.
* `SmallIndexSubfactors.twistedAdj_eq_adj_matching`,
  `SmallIndexSubfactors.twistedAdj_eq_dual_adj_matching`: the twisted edges.
-/

namespace SmallIndexSubfactors

open LambdaLattice Enumeration

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The involution of each depth of the principal graph: duality at an even depth, the identity at
an odd one. -/
noncomputable def depthDual (hst : L.IsStandard) (n : ℕ)
    (v : {v : L.PrincipalVertex // v.1 = n}) : {v : L.PrincipalVertex // v.1 = n} :=
  if h : Even n then evenDual L hst h v else v

/-- At an even depth the involution of a depth is duality. -/
theorem depthDual_of_even (hst : L.IsStandard) {n : ℕ} (hn : Even n)
    (v : {v : L.PrincipalVertex // v.1 = n}) : depthDual L hst n v = evenDual L hst hn v :=
  dif_pos hn

/-- It is an involution. -/
theorem depthDual_depthDual (hst : L.IsStandard) (n : ℕ)
    (v : {v : L.PrincipalVertex // v.1 = n}) : depthDual L hst n (depthDual L hst n v) = v := by
  by_cases h : Even n
  · rw [depthDual_of_even hst h, depthDual_of_even hst h, evenDual_evenDual]
  · simp [depthDual, h]

/-- It preserves the weights. -/
theorem traceWeight_depthDual (hst : L.IsStandard) (n : ℕ)
    (v : {v : L.PrincipalVertex // v.1 = n}) :
    L.traceWeight (depthDual L hst n v).1 = L.traceWeight v.1 := by
  by_cases h : Even n
  · rw [depthDual_of_even hst h, traceWeight_evenDual]
  · simp [depthDual, h]

variable (L) in
/-- The matching of the depths of the principal graph and of the dual principal graph given by
duality. -/
noncomputable def depthMatching (hst : L.IsStandard) :
    DepthMatching L.wgraph L.dual.wgraph where
  left := depthDual L hst
  left_left := depthDual_depthDual hst
  right := depthDual L.dual (L.dual_isStandard hst)
  right_right := depthDual_depthDual (L.dual_isStandard hst)
  across _ h := oddDual L hst h

/-- The involutions of the principal graph preserve the weights. -/
theorem wt_depthMatching_left (hst : L.IsStandard) (n : ℕ)
    (v : {v // L.wgraph.depth v = n}) :
    L.wgraph.wt ((depthMatching L hst).left n v).1 = L.wgraph.wt v.1 :=
  traceWeight_depthDual hst n v

/-- The involutions of the dual principal graph preserve the weights. -/
theorem wt_depthMatching_right (hst : L.IsStandard) (n : ℕ)
    (v : {v // L.dual.wgraph.depth v = n}) :
    L.dual.wgraph.wt ((depthMatching L hst).right n v).1 = L.dual.wgraph.wt v.1 :=
  traceWeight_depthDual (L.dual_isStandard hst) n v

/-- The bijections of the odd depths preserve the weights. -/
theorem wt_depthMatching_across (hst : L.IsStandard) {n : ℕ} (hn : Odd n)
    (v : {v // L.wgraph.depth v = n}) :
    L.dual.wgraph.wt ((depthMatching L hst).across n hn v).1 = L.wgraph.wt v.1 :=
  traceWeight_oddDual hst hn v

/-- The twisted edges from an odd depth through the matching. -/
theorem twistedAdj_eq_adj_matching (hst : L.IsStandard) {k l : ℕ} (hk : Odd k) (hl : Even l)
    (v : {v // L.dual.wgraph.depth v = k}) (w : {w // L.wgraph.depth w = l}) :
    twistedAdj L v.1 w.1 = L.wgraph.adj (((depthMatching L hst).across k hk).symm v).1
      ((depthMatching L hst).left l w).1 := by
  change _ = L.principalGraph.adj ((oddDual L hst hk).symm v).1 (depthDual L hst l w).1
  exact (twistedAdj_eq_adj hst hk hl v w).trans (congrArg (fun x =>
    L.principalGraph.adj ((oddDual L hst hk).symm v).1 x.1) (depthDual_of_even hst hl w).symm)

/-- The twisted edges from an even depth through the matching. -/
theorem twistedAdj_eq_dual_adj_matching (hst : L.IsStandard) {k l : ℕ} (hk : Even k) (hl : Odd l)
    (v : {v // L.dual.wgraph.depth v = k}) (w : {w // L.wgraph.depth w = l}) :
    twistedAdj L v.1 w.1 = L.dual.wgraph.adj ((depthMatching L hst).right k v).1
      ((depthMatching L hst).across l hl w).1 := by
  change _ = L.dual.principalGraph.adj (depthDual L.dual (L.dual_isStandard hst) k v).1
    (oddDual L hst hl w).1
  exact (twistedAdj_eq_dual_adj hst hk hl v w).trans (congrArg (fun x =>
    L.dual.principalGraph.adj x.1 (oddDual L hst hl w).1)
      (depthDual_of_even (L.dual_isStandard hst) hk v).symm)

end SmallIndexSubfactors
