/-
The singular chain of an oriented triangulation is a cycle.
-/
import Canon.Lemmas.Triangulation.SignedChain
import Canon.StateSum.ManifoldInvariant

/-!
# The chain of an oriented triangulation is a cycle

An orientation of a triangulation in dimension `d` gives every `d`-simplex a sign such that the
signed boundaries cancel along every `(d - 1)`-simplex.  So the singular chain `∑ sign Δ • Δ`
has boundary zero.

## Main results

* `TriangulationB.singularChainBoundary_signedChain`: the boundary of a chain of signs.
* `TriangulationB.Orientation.singularChainBoundary_singularChain`: the boundary of the singular
  chain of an oriented triangulation vanishes, in every dimension.
-/

open AlgebraicTopology

universe u

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

/-- The boundary of the chain of signs on the simplices: at every simplex of one dimension
less, the signs of the simplices on it, with the signs of their faces. -/
theorem singularChainBoundary_signedChain {j : ℕ} (ε : T.Simplex (j + 1) → ℤˣ) :
    singularChainBoundary X (j + 1) (T.signedChain ε) =
      ∑ t : T.Simplex j, Finsupp.single t.toSSet (∑ s : T.Simplex (j + 1), ∑ i : Fin (j + 2),
        (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0)) := by
  classical
  have key : ∀ s : T.Simplex (j + 1),
      singularChainBoundary X (j + 1) (Finsupp.single s.toSSet ((ε s : ℤˣ) : ℤ)) =
        ∑ t : T.Simplex j, Finsupp.single t.toSSet (∑ i : Fin (j + 2),
          (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ)
            else 0)) := by
    intro s
    simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul,
      Simplex.toSSet_δ]
    simp_rw [Finsupp.single_finsetSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (s.face i)]
    · rw [if_pos (show s.1.erase (s.vertex i) = (s.face i).1 from rfl)]
    · intro t _ ht
      rw [if_neg (fun h => ht (Subtype.ext h.symm)), Finsupp.single_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [signedChain, map_sum, Finset.sum_congr rfl fun s _ => key s, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => (Finsupp.single_finsetSum _ _ _).symm

/-- **The chain of an oriented triangulation is a cycle**: the boundary of the singular chain
`∑ sign Δ • Δ` of the top-dimensional simplices vanishes. -/
theorem Orientation.singularChainBoundary_singularChain {d : ℕ} (o : T.Orientation d) :
    singularChainBoundary X d o.singularChain = 0 := by
  classical
  cases d with
  | zero => rfl
  | succ j =>
    rw [← o.signedChain_sign, singularChainBoundary_signedChain]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h := o.boundary_eq_zero t.1 t.2.1
    rw [finsum_eq_sum_of_fintype] at h
    rw [h, Finsupp.single_zero]

end TriangulationB
