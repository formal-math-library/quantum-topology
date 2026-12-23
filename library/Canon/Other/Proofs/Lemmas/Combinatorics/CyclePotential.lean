import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Abel

/-!
# Potentials of weights on the edges of a graph

An antisymmetric weight on the oriented edges of a graph whose sum round every cycle vanishes is
the difference of a potential on the vertices.

## Main results

* `SimpleGraph.exists_potential_of_cycles`.
-/

namespace SimpleGraph

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} (ω : V → V → A)

namespace Walk

/-- The sum of a weight along a walk. -/
def weightSum {u v : V} (p : G.Walk u v) : A := (p.darts.map fun d => ω d.fst d.snd).sum

theorem weightSum_nil (u : V) : (Walk.nil : G.Walk u u).weightSum ω = 0 := rfl

theorem weightSum_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).weightSum ω = ω u v + p.weightSum ω := by simp [weightSum]

theorem weightSum_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).weightSum ω = p.weightSum ω + q.weightSum ω := by simp [weightSum]

theorem weightSum_eq_sum_range {u v : V} (p : G.Walk u v) :
    p.weightSum ω = ∑ i ∈ Finset.range p.length, ω (p.getVert i) (p.getVert (i + 1)) := by
  induction p with
  | nil => simp [weightSum_nil]
  | @cons u v w h p ih =>
    rw [weightSum_cons, ih, length_cons, Finset.sum_range_succ', add_comm]
    simp

variable {ω}

theorem weightSum_bypass [DecidableEq V] (hanti : ∀ u v, G.Adj u v → ω u v + ω v u = 0)
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.weightSum ω = 0) {u v : V}
    (p : G.Walk u v) : p.bypass.weightSum ω = p.weightSum ω := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    rw [weightSum_cons, ← ih]
    simp only [bypass]
    split_ifs with hs
    · conv_rhs => rw [← p.bypass.take_spec hs, weightSum_append, ← add_assoc]
      suffices ω u w + (p.bypass.takeUntil u hs).weightSum ω = 0 by rw [this, zero_add]
      have hpath := (p.bypass_isPath).takeUntil hs
      by_cases he : s(u, w) ∈ (p.bypass.takeUntil u hs).edges
      · generalize p.bypass.takeUntil u hs = q at hpath he
        match q, hpath, he with
        | .cons (v := x) hwx r, hpath, he =>
          obtain ⟨hr, hw⟩ := (cons_isPath_iff _ _).1 hpath
          rw [edges_cons, List.mem_cons] at he
          rcases he with he | he
          · obtain rfl : u = x := by
              rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
              exacts [absurd rfl h.ne, rfl]
            obtain rfl : r = .nil := (isPath_iff_nil.1 hr).eq_nil
            rw [weightSum_cons, weightSum_nil, add_zero]
            exact hanti _ _ h
          · exact absurd (r.snd_mem_support_of_mem_edges he) hw
      · rw [← weightSum_cons ω h]
        exact hcyc u _ ((cons_isCycle_iff _ h).2 ⟨hpath, he⟩)
    · rw [weightSum_cons]

end Walk

variable {ω}

/-- An antisymmetric weight with vanishing sums round cycles has a potential. -/
theorem exists_potential_of_cycles (hanti : ∀ u v, G.Adj u v → ω u v + ω v u = 0)
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.weightSum ω = 0) :
    ∃ φ : V → A, ∀ u v, G.Adj u v → ω u v = φ v - φ u := by
  classical
  have hloop : ∀ (u : V) (p : G.Walk u u), p.weightSum ω = 0 := fun u p => by
    rw [← p.weightSum_bypass hanti hcyc, (Walk.isPath_iff_nil.1 p.bypass_isPath).eq_nil,
      Walk.weightSum_nil]
  have hrev : ∀ {u v : V} (p : G.Walk u v), p.reverse.weightSum ω = -p.weightSum ω := fun p =>
    eq_neg_of_add_eq_zero_right (by rw [← Walk.weightSum_append]; exact hloop _ _)
  have hout : ∀ c : G.ConnectedComponent, G.connectedComponentMk c.out = c := fun c => c.out_eq
  let P : ∀ v, G.Walk (G.connectedComponentMk v).out v := fun v =>
    (ConnectedComponent.exact (hout (G.connectedComponentMk v))).some
  refine ⟨fun v => (P v).weightSum ω, fun u v h => ?_⟩
  have e : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound h.reachable
  let q : G.Walk (G.connectedComponentMk v).out u := (P u).copy (by rw [e]) rfl
  have hq : q.weightSum ω = (P u).weightSum ω := by simp [q, Walk.weightSum]
  have := hloop _ ((q.append (.cons h .nil)).append (P v).reverse)
  rw [Walk.weightSum_append, Walk.weightSum_append, hq, hrev, Walk.weightSum_cons,
    Walk.weightSum_nil, add_zero] at this
  exact eq_sub_of_add_eq' (add_neg_eq_zero.1 this)

end SimpleGraph
