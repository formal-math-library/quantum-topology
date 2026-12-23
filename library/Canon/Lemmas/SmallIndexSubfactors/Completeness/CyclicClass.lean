import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.CyclicAlgebra
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.CyclicPair

/-!
# The class of `ℤ/5`

Standard λ-lattices of modulus `√5` with four vertices of depth `2` have a commutative algebra
`A 0 2` on five atoms, so they are all isomorphic.

## Main results

* `SmallIndexSubfactors.isomorphic_of_card_level_two_eq_four`: the class has one member.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **The class of `ℤ/5`.** Two standard λ-lattices of modulus `√5` with four vertices of depth
`2` are isomorphic. -/
theorem isomorphic_of_card_level_two_eq_four (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = √5) (hd' : L'.modulus = √5) (h4 : (L.wgraph.level 2).card = 4)
    (h4' : (L'.wgraph.level 2).card = 4) : L.Isomorphic L' := by
  obtain ⟨c, hc⟩ := exists_isChainOf_two hst hd
  obtain ⟨c', hc'⟩ := exists_isChainOf_two hst' hd'
  exact isomorphic_of_five_atoms hst hst' (by rw [hd, Real.sq_sqrt (by norm_num)])
    (by rw [hd', Real.sq_sqrt (by norm_num)]) (alg_zero_one_eq_bot_of_modulus hst hd)
    (alg_zero_one_eq_bot_of_modulus hst' hd') (alg_two_commutative hst hd hc h4)
    (alg_two_commutative hst' hd' hc' h4') (finrank_alg_two_eq_five hst hd hc h4)
    (finrank_alg_two_eq_five hst' hd' hc' h4')

end SmallIndexSubfactors
