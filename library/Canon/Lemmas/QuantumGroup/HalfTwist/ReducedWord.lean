import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Lemmas.RootSystem.MatsumotoFinite

/-!
# Lusztig's operators along reduced words

* `QuantumGroup.Uq.prod_lusztigT_eq_of_isReducedWord`: the product of the operators `T''_{i,1}` of a
  module along a reduced word depends only on the element of the Weyl group.
-/

namespace QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- The operators `T''_{i,1}` satisfy the braid relations, so that the product along a reduced word
depends only on the element of the Weyl group that the word spells. -/
theorem prod_lusztigT_eq_of_isReducedWord [Fintype I] [DecidableEq I] [Algebra ℚ k]
    (hC : C.IsFiniteType) (hq : Transcendental ℚ (q : k))
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {u v : List I}
    (hu : C.IsReducedWord u) (hv : C.IsReducedWord v) (h : C.wordProd u = C.wordProd v) :
    (u.map (lusztigT q (RootDatum.rootLattice C) M)).prod =
      (v.map (lusztigT q (RootDatum.rootLattice C) M)).prod :=
  hC.prod_map_eq_of_isReducedWord (lusztigT_alternating hC hq hM).2 hu hv h

end QuantumGroup.Uq
