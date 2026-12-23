import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.PureSeries

/-!
# The Hall–Witt identity for bands with a common position

Modulo the term `3` of the lower central series of a pure braid group the double commutator of
three bands depends only on their pairs of positions, and for the bands from one position to three
others the three cyclic ones multiply to one: this is what becomes the IHX relation.

## Main results

* `IsBand.commutatorElement_commutatorElement_congr`
* `IsBand.commutatorElement_hallWitt`
-/

namespace Canon

open BraidGroup
open scoped commutatorElement

variable {m : ℕ}

/-- Modulo the term `3`, the double commutator of three bands depends only on their pairs of
positions. -/
theorem IsBand.commutatorElement_commutatorElement_congr {a b c d e f : Fin m}
    {g g' h h' l l' : pureBraidGroup m} (hg : IsBand a b g) (hg' : IsBand a b g')
    (hh : IsBand c d h) (hh' : IsBand c d h') (hl : IsBand e f l) (hl' : IsBand e f l') :
    ⁅⁅g', h'⁆, l'⁆ * ⁅⁅g, h⁆, l⁆⁻¹ ∈
      (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 3 :=
  commutatorElement_congr_lowerCentralSeries (i := 1) (j := 0)
    (commutator_mem_lowerCentralSeries (Subgroup.mem_top g) (Subgroup.mem_top h)
      (i := 0) (j := 0) le_rfl)
    (Subgroup.mem_top l) (hg.commutatorElement_congr hg' hh hh') (hl.mul_inv_mem hl')

/-- For bands from one position to three others, the three cyclic double commutators, each formed
with any choice of the bands, multiply to an element of the term `3`. -/
theorem IsBand.commutatorElement_hallWitt {k a b c : Fin m}
    {x x' x'' y y' y'' z z' z'' : pureBraidGroup m}
    (hx : IsBand k a x) (hx' : IsBand k a x') (hx'' : IsBand k a x'')
    (hy : IsBand k b y) (hy' : IsBand k b y') (hy'' : IsBand k b y'')
    (hz : IsBand k c z) (hz' : IsBand k c z') (hz'' : IsBand k c z'') :
    ⁅⁅x, y⁆, z⁆ * ⁅⁅y', z'⁆, x'⁆ * ⁅⁅z'', x''⁆, y''⁆ ∈
      (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 3 := by
  set K := (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 3
  have key := (QuotientGroup.eq_one_iff (N := K) _).2
      (commutator_hallWitt (i := 0) (j := 0) (l := 0)
    (Subgroup.mem_top x) (Subgroup.mem_top y) (Subgroup.mem_top z))
  have hmk : ∀ {p q : pureBraidGroup m}, p * q⁻¹ ∈ K →
      QuotientGroup.mk' K p = QuotientGroup.mk' K q := fun h => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 h
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_mul,
    hmk (hy.commutatorElement_commutatorElement_congr hy' hz hz' hx hx'),
    hmk (hz.commutatorElement_commutatorElement_congr hz'' hx hx'' hy hy''),
    ← map_mul, ← map_mul]
  exact key

end Canon
