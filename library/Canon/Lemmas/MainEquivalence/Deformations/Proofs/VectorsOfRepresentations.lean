import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.VectorsOfProducts

/-!
# Vectors from products of representations

On a family of local systems of a reductive group over a field the maps from the value of a sheaf
are seen on the vectors that come from integrals of products of representations at moving points.

## Main result

* `SatakeTheory.MainEquivalence.hasVectorsFrom_representations`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
  HopfAlgebra InfinityCat LanglandsSpectral LanglandsStatement MonoidalCategory Opposite
  SatakeTheory.Tori Simplicial
open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra additiveColours

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Vectors come from products of representations.** -/
theorem hasVectorsFrom_representations (hH : IsReductive k H) {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {V : FDComod.{u, u} k H ⥤ sheafColours BG}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {T : sheafColours (localSystems X BG)}
    (θ : ∀ U, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
      (colourPullback (forgetTuple X BG PUnit)).obj T)
    {S : Prestack k} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w) {K : CommAlgCat.{u} k}
    (hK : IsField K) (hwK : S.proj.app (op ⦋0⦌) w = constantVertex K) {σ : S ⟶ localSystems X BG}
    (hσ : SSet.leftFibrations (Hom.points σ)) (M : sheafColours (localSystems X BG)) :
    HasVectorsFrom (Set.range fun i : ℤ => (toColours (localSystems X BG)).obj
      ((hoObj (structureSheaf (localSystems X BG)))⟦i⟧)) (fun _ g => IsOperatorOn θ g)
        (colourPullback σ) M := by
  have := animatedAlgebras.quasicategory k
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have : Algebra.Smooth k H := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex _ hwK
  obtain ⟨w', -, hw', hwK', -⟩ :=
    S.property.exists_isStronglyInitial_of_invertible hw rfl j hj.nonempty_invStruct
  obtain ⟨x, hx, hxK⟩ := Tori.exists_dgPoint_of_isStronglyInitial hw' hwK'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hY.2.1.2.1
  let := hK.toField
  exact fun {_} => hasVectorsFrom_isOperatorOn θ hY hw hK hwK hσ M fun hP _ adj =>
    reachedObjects_isProductColour hH hη hV hP hσ hx hxK
      (isNoetherianRing_of_ringEquiv K (resolvedZeroHomologyEquiv K).symm) adj

end SatakeTheory.MainEquivalence

end
