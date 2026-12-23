import Canon.RingTheory.Localization.FractionRing.Elementary

namespace NT.Witnesses.RingTheory.Localization.FractionRing.Elementary

/-- The formal fraction `(1, 2)` over `ℤ`: numerator `1`, non-zero denominator `2`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 427, prose). -/
def oneHalf : FormalFraction ℤ :=
  ⟨1, 2, by norm_num⟩

/-- The numerator and denominator of `oneHalf` are `1` and `2`, so the pair is not `(0, 1)`. -/
theorem oneHalf_num_den : oneHalf.num = 1 ∧ oneHalf.den = 2 :=
  ⟨rfl, rfl⟩

end NT.Witnesses.RingTheory.Localization.FractionRing.Elementary
