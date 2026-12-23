import Canon.Lemmas.PLMarkov.Assembly

/-!
# Markov's theorem when one number of strands is positive

Markov's theorem, in the form used for invariants that are computed from braid words: two braids
with closures that are equivalent oriented links are Markov equivalent.  Only the number of
strands of the first braid is assumed to be positive: a closure of a braid on at least one strand
has a component, and a braid whose closure has a component has a strand.
-/

open scoped Manifold

namespace Braid

/-- **Markov's theorem, the second number of strands not assumed positive.**  Let `β` be a braid
on `n ≥ 1` strands and `β'` a braid on `n'` strands.  If a closure of `β` and a closure of `β'`
are equivalent oriented links, then `β` and `β'` are Markov equivalent. -/
theorem markovEquiv_of_equivalent_closures_of_one_le {n n' m : ℕ} (hn : 1 ≤ n)
    {β : BraidGroup n} {β' : BraidGroup n'}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosure β L) (hL' : IsClosure β' L') (h : L.Equivalent L') :
    MarkovEquiv ⟨n, β⟩ ⟨n', β'⟩ := by
  have hm : 1 ≤ m := by
    obtain ⟨_, _, -, ⟨f, hf, -⟩, -⟩ := hL
    obtain ⟨c, -, -⟩ := hf ⟨0, hn⟩
    exact c.pos
  have hn' : 1 ≤ n' := by
    obtain ⟨_, _, -, ⟨f, -⟩, -⟩ := hL'
    exact (f ⟨0, hm⟩).pos
  exact markovEquiv_of_equivalent_closures hn hn' hL hL' h

end Braid
