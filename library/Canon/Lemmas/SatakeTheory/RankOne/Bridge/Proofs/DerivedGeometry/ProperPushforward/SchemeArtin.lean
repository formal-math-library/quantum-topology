import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.AffineOpens

/-!
# Quasi-compact derived schemes with affine diagonal are perfect Artin stacks

The points of a finite affine open cover of a quasi-compact derived scheme with affine diagonal
form a smooth atlas, and its quasi-coherent sheaves are compactly generated with the compact
objects the dualisable ones.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.19.

## Main results

* `DerivedGeometry.Prestack.isArtinStack_of_isQuasiCompactScheme`
* `DerivedGeometry.Prestack.isPerfectArtinStack_of_isQuasiCompactScheme`
-/

universe u

open CategoryTheory Simplicial SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A quasi-compact derived scheme with affine diagonal is an Artin stack.** -/
theorem isArtinStack_of_isQuasiCompactScheme (hZ : IsQuasiCompactScheme Z)
    (hdiag : HasAffineDiagonal Z.proj) : IsArtinStack Z :=
  ⟨hZ.1, hdiag, exists_isSmoothAtlas_of_cover (isEquivalence_toAnimated k) hdiag hZ.2⟩

/-- **A quasi-compact derived scheme with affine diagonal is a perfect Artin stack.** -/
theorem isPerfectArtinStack_of_isQuasiCompactScheme (hZ : IsQuasiCompactScheme Z)
    (hdiag : HasAffineDiagonal Z.proj) : IsPerfectArtinStack Z :=
  have h := PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover Z hdiag hZ.2
  ⟨isArtinStack_of_isQuasiCompactScheme hZ hdiag, h.2.1, h.2.2.1⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
