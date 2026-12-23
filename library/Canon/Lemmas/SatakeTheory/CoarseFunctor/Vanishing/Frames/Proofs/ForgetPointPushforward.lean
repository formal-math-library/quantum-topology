import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AddedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.ReachedIndices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.TuplesPushforward

/-!
# Pushforward that forgets a framed point of a finite subset

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
A `B`-bundle near a finite subset `S` of the curve and the point `x`, framed at `x`, restricts to
the neighbourhood of `S`.  Pushforward of sheaves along this map preserves coproducts: this can be
tested after pullback to the tuples of points, which reach all finite subsets.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.hasCocontinuousPush_forgetPoint`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
  LanglandsStatement FurtherNotions LanglandsSpectral.RankOne LanglandsTheory Opposite
  InfinityCat.Operators SatakeTheory.Tori
open DerivedGeometry.Prestack (IsPerfectArtinStack algebraPoints sheafPullback sheafPullback_comp
  pullbackColourMap Spec qcohHo exists_triangulated_qcohHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} [IsAlgClosed k]
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W : Prestack k}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X W))
  (x : (algebraPoints X).sections) {E : Prestack k} (e : E ⟶ W)
  (he : leftFibrations (Prestack.Hom.points e)) (hea : IsAffineMorphism (Prestack.Hom.points e))

include hη hH hL hea

/-- **Forgetting a framed point of a finite subset**: pushforward preserves coproducts. -/
theorem hasCocontinuousPush_forgetPoint :
    HasCocontinuousPush hm (FramedFamily.forgetPoint x e he (.ofKind ⊤)) := by
  let T (n : ULift.{u} ℕ) := SubsetFamily.tuples X (ULift.{u} (Fin (n.down + 1)))
  let f (n) : T n ⟶ .ofKind ⊤ := SubsetFamily.toKind fun _ _ => trivial
  have hf (n) : IsAdjointableMap (f n) := .toKind (SubsetFamily.isAdjointable_tuples X _) _
  exact .of_cover (fun n => (hf n).spreads W) (fun n => leftFibrations_spreads_map W (f n))
    (fun n => (FramedFamily.isPullback_forgetPoint x e he (f n) (hf n).subset).flip)
    (fun M => isZero_of_pullbackColourMap_reached
      (fun n => spreadOver.isPullback_shrink_toBase W (f n).index (hf n).subset (f n).subset_le)
      (fun R S => (SubsetFamily.exists_tuples_subset X R S.1).imp fun n => .imp fun y h =>
        Subtype.ext h) hm)
    (fun n => (hasCompactGenerators_spread hm hη hH hL).of_iso (tuplesSpreadIso X W _))
    fun n => hasCocontinuousPush_forgetPoint_tuples x _ hη hH hL e he hea

end SatakeTheory.CoarseFunctor
