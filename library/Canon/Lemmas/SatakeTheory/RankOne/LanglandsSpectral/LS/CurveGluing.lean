import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.LanglandsSpectral.LS.SplitTransport
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartGluing

/-!
# Connected deformations of local systems glued from two charts

A homotopy fibre product has one component over each component of the base of deformations as soon
as the transports of the two factors are full and that of the third is faithful.  So when a point
of each of two charts and of their intersection has one component of deformations over `T ⊕ N[n]`
for all positive `n`, a point of the local systems on their union has one for `n ≥ 2`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat AlgebraicGeometry
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open HigherCat (hoMap hoVertex edgeHom pathClass pathEdge hoPullback)
open SSet (leftFibrations hoObj edgeClass overFibreMap)

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Connectedness of deformations passes back along an equivalence over animated algebras. -/
theorem InjectiveOnShift.of_isEquivalenceOver {n : ℤ} (h : InjectiveOnShift Y n)
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (φ : X ⟶ Y)
    (hφ : IsEquivalenceOver X.hom Y.hom φ.left) : InjectiveOnShift X n :=
  fun T _ _ N _ _ _ _ _ _ x x' y hx hx' ↦ by
    have := hX.innerFibration
    have := hY.innerFibration
    let s := resolvedPoint (squareZeroShift k T N n)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY s
    have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
    have hw : HigherCat.IsWeakEquivalence (overFibreMap φ s) :=
      (SSet.isEquivalence_iff_isWeakEquivalence _).1 (hφ.isEquivalence_baseChange
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
    exact hw.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ x).trans ((h T N _ _ _ (hx.map φ) (hx'.map φ)).trans
        (SSet.mapπ₀_mk _ x').symm))

end SatakeTheory.RankOne.LanglandsSpectral

end
