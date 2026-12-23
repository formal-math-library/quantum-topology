import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitRotation
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitFibres
import Canon.Lemmas.MainEquivalence.CasselmanShalika.VariableSums
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitTransitions

/-!
# Coefficients of crystals on pairs of loops along the loops in `N`

Let the complexes of a crystal on pairs of loops vanish at `t ^ μ` below `⟨2ρ, μ⟩`, and at `1` also
in degree zero.  Then its coefficient along the loops in `N` vanishes in the degrees up to twice the
dimension of their affine space.

## Main results

* `SatakeTheory.MainEquivalence.isZero_homology_orbitLoop`: this statement.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
  LaurentPolynomial
open DerivedCategory (homologyFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u} [Finite ι]
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- The character of the orbit of `1` is zero or prime, with regular zeros. -/
theorem orbitCharacter_eq_zero_or_prime : D.orbitCharacter b b.height (0 : Y) k = 0 ∨
    Prime (D.orbitCharacter b b.height (0 : Y) k) ∧
      IsRegularRing (_ ⧸ Ideal.span {D.orbitCharacter b b.height (0 : Y) k}) := by
  let x : b.support ↪ D.OrbitIndex b b.height (0 : Y) :=
    ⟨D.simpleIndex b, fun i j h => Subtype.ext (congrArg (fun a => a.1.1) h)⟩
  rw [(D.orbitCharacter_height b k).trans (Finset.sum_map _ x _).symm]
  obtain h | h := (Finset.univ.map x).eq_empty_or_nonempty
  · exact .inl (by rw [h, Finset.sum_empty])
  · exact .inr ⟨MvPolynomial.prime_sum_X h, MvPolynomial.isRegularRing_quotient_sum_X h⟩

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_orbitFunctions

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  (K : StableHomotopy (isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham))

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH F hroot hev htor hpos hlpos in
/-- **The coefficients along the loops in `N`** vanish in the degrees up to twice the dimension. -/
theorem isZero_homology_orbitLoop
    (hK : ∀ μ, P.IsDominant μ → ∀ i < μ P.twoRho,
      IsZero ((homologyFunctor _ i).obj ((unitPairComplex (P.loopPoint μ)).obj K)))
    (hK₀ : IsZero ((homologyFunctor _ 0).obj ((unitPairComplex (1 : LoopGroup k H k)).obj K)))
    {i : ℤ} (hi : i ≤ 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ))) :
    IsZero ((homologyFunctor _ i).obj ((directImage (Algebra.ofId k _)).obj
      ((exponentialTwist (D.orbitCharacter b b.height 0 k)).obj
        ((unitPairComplex (D.orbitLoop b b.height 0 k)).obj K)))) := by
  obtain ⟨α, ev, σ, hev', hα, hσ, hσ'⟩ := exists_rotation (H := H) D b
  have : Algebra.Smooth k (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k)[T;T⁻¹] :=
    have := CoordinateSystem.smooth_laurentPolynomial
      (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k)
    .comp k (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k) _
  obtain ⟨e⟩ := nonempty_unitPairComplex_comp_iso hσ hσ'
  exact isZero_homology_directImage_of_vanishesOver
    (.ofMvPolynomial (MvPolynomial.renameEquiv k (Finite.equivFin _).symm)) hev' hα
      (D.orbitCharacter_eq_zero_or_prime b) (e.app K) (fun Q _ d hd =>
        vanishesOver_orbitLoop K hH D F hroot hev htor hpos hlpos hK hK₀ Q hd) hi

end SatakeTheory.MainEquivalence
