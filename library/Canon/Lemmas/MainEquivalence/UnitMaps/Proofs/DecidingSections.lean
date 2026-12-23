import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.AnisotropicClasses
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.PointSheafValues

/-!
# Sections decide whether a local system has values

The *values* at a local system `σ` are the maps from the vacuum object to the image of the sheaf of
`σ` under the left adjoint of the Langlands functor.  They are sums of maps through the images of
integrals of products of crystals and of representations at moving points.  If the values of the
sections vanish, such maps vanish, too, and there are no values at `σ`.

## Main result

* `SatakeTheory.MainEquivalence.hasNoMapsAt_of_isPointSheaf`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]

/-- **The sections decide**: if their values vanish, there are no values at the local system. -/
theorem hasNoMapsAt_of_isPointSheaf (hG : IsReductive k H) {P : Pinning k H Λ}
    (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hA : IsClosedPoint A) {N : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
    (h : ∀ v : D.unit ⟶ N, LanglandsDatum.ofSection v = 0) : D.HasNoMapsAt f A := by
  have : Algebra.Smooth k Hd := hGd.1
  have : IsNoetherianRing A.toBunPoint.algebra :=
    isNoetherianRing_of_ringEquiv k (RingEquiv.ofBijective _ hA)
  obtain ⟨V, _, _, hV⟩ := exists_representationFunctor D.isClassifyingStack
  obtain ⟨Q, adjQ, ⟨j⟩⟩ := id hN
  exact fun M hM i a => eq_zero_of_isPointSheaf hG D.isSatakeMap D.isDetLine D.isClassifyingStack
    (isPerfectArtinStack_localSystems hGd D.isClassifyingStack) D.preservesSmallColimits
    D.hasLanglandsLaws D.adj hN
    (fun v => by simpa [LanglandsDatum.ofSection] using h v)
    (fun i => ObjectProperty.prop_of_iso _ j.symm fun a => mem_closure_isProductColour hGd
      D.isClassifyingStack (isCocomplete_halfTwisted D.L) D.preservesSmallColimits D.adj hV adjQ a)
    hM a

end SatakeTheory.MainEquivalence

end
