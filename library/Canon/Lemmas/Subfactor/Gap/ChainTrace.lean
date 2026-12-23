import Canon.Lemmas.Subfactor.Gap.Lattice
import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.Subfactor.Gap.DualGraph

/-!
# The traces of the representatives along a chain of the principal graph

The trace of the chosen representative of a vertex of depth `k` of the principal graph of a
λ-lattice of modulus `d` is its trace weight divided by `d ^ k`
(`LambdaLattice.tr_out_eq_traceWeight`). Along a chain the trace weights are the values at `d` of
the Chebyshev polynomials, so the representative of the vertex of depth `k` of a chain has trace
`GapArithmetic.cheb d k / d ^ k` (`LambdaLattice.tr_out_of_isChainOf`). Both facts are also stated
for the dual lattice, read in the ambient algebra.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

variable (L : LambdaLattice 𝔄)

/-- The trace of the representative of a vertex of depth `k` is its trace weight divided by
`d ^ k`. -/
theorem tr_out_eq_traceWeight (v : L.PrincipalVertex) :
    L.tr v.2.out.1 = ((L.traceWeight v / L.modulus ^ v.1 : ℝ) : ℂ) := by
  obtain ⟨r, -, hr⟩ := L.exists_tr_eq_pos v.2.out.2.1.2.1 v.2.out.2.1.2.2.1
  unfold traceWeight
  rw [hr, Complex.ofReal_re, mul_div_cancel_left₀ _ (pow_pos L.modulus_pos _).ne']

/-- The trace of the representative of a vertex of depth `k` of the principal graph of the dual
lattice, read in the ambient algebra, is its trace weight divided by `d ^ k`. -/
theorem tr_coe_out_eq_traceWeight (v : L.dual.PrincipalVertex) :
    L.tr (v.2.out.1 : 𝔄) = ((L.dual.traceWeight v / L.modulus ^ v.1 : ℝ) : ℂ) :=
  L.dual.tr_out_eq_traceWeight v

/-- Along a chain of the principal graph, the representative of the vertex of depth `k` has
trace `cheb d k / d ^ k`. -/
theorem tr_out_of_isChainOf (hg : L.wgraph.IsGraded L.modulus) {n : ℕ}
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf n c) {k : ℕ} (hk : k < n) :
    L.tr (c k).2.out.1 = ((GapArithmetic.cheb L.modulus k / L.modulus ^ k : ℝ) : ℂ) := by
  have h1 : L.traceWeight (c k) = GapArithmetic.cheb L.modulus k := hg.wt_chain_eq_cheb hc k hk
  have h2 : (c k).1 = k := (hc.1 k hk).1
  rw [L.tr_out_eq_traceWeight, h1, h2]

/-- Along a chain of the principal graph of the dual lattice, the representative of the vertex
of depth `k`, read in the ambient algebra, has trace `cheb d k / d ^ k`. -/
theorem tr_coe_out_of_isChainOf (hg : L.dual.wgraph.IsGraded L.modulus) {n : ℕ}
    {c : ℕ → L.dual.PrincipalVertex} (hc : L.dual.wgraph.IsChainOf n c) {k : ℕ} (hk : k < n) :
    L.tr ((c k).2.out.1 : 𝔄) = ((GapArithmetic.cheb L.modulus k / L.modulus ^ k : ℝ) : ℂ) :=
  L.dual.tr_out_of_isChainOf hg hc hk

end LambdaLattice
