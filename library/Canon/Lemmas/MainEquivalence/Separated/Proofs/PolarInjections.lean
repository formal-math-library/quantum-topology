import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.PoleDictionary
import Canon.Lemmas.MainEquivalence.Separated.PolarParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.PullbackDictionary

/-!
# Polar parts over subalgebras

Two polar parts of one bundle on two charts agree as soon as they do over a larger algebra of
parameters.

## Main results

* `SatakeTheory.CoarseFunctor.hasCartesianInjections_forgetPolar`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart
open AlgebraicGeometry (Spec)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : Prestack k}

/-- **Polar parts of one bundle** have cartesian injections. -/
theorem hasCartesianInjections_forgetPolar
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (x : DiscretePoint (P.bundleStack BG).proj) :
    HasCartesianInjections (strictPullback
      (ObjectProperty.homMk (P.forgetPolar BG) : P.polarStack BG ⟶ P.bundleStack BG)
      (pointSlice.toBase (P.bundleStack BG) x.pt) (pointSlice.leftFibrations_points _ _)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (P.polarStack BG).property
  obtain ⟨fB, hB, hfB⟩ := P.exists_bundleDictionary ψ hψ
  obtain ⟨fV, -, hfV, hK⟩ := P.exists_polarDictionary ψ hψ
  obtain ⟨K, hK₀, hK₁, hK⟩ := hK hB
  obtain ⟨a, s, hs, hsa, -⟩ := exists_isStronglyInitial_imagePoint fB hfB x
  let v : P.polarStack BG ⟶ P.bundleStack BG := ObjectProperty.homMk (P.forgetPolar BG)
  have hv := CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration (P.bundleStack BG).property)
    (areNaturallyEquivalentOver_of_overHomotopy
      (T := (connectionFamilies H P IsPolarVertex.{u}.ι).animatedPoints)
      (P.bundleStack BG).property K hK₀ hK₁ hK)
  have h := @hasCartesianInjections_strictPullback_of_dictionary _ _ _ _ _ _ _ _ _
    (𝟙 (P.polarStack BG))
    (isEquivalence_of_isIso_map (𝟙 (P.polarStack BG).points)).isFullyFaithful_mapSpace v
    (connectionFamiliesForget H P IsPolarVertex.{u}.ι) fB fV hfB hfV hv _
    (pointSlice.leftFibrations_points _ _) a s hs hsa
    fun t t' m m' β h hβ hm' => ConnectionFamily.exists_map_under t t' m m' β h hβ hm'
  exact @Eq.mp _ _ (congrArg (fun v => HasCartesianInjections (strictPullback v
    (pointSlice.toBase (P.bundleStack BG) x.pt) (pointSlice.leftFibrations_points _ _)))
      (Category.id_comp v)) @h

end SatakeTheory.CoarseFunctor

end
