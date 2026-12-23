import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.LatticeFunctor
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.WhittakerIntegral

/-!
# Whittaker integrals and changes of the base

The integral of the complexes of a crystal over the bundles that a Whittaker orbit makes, against
the exponential of the character of the orbit, commutes with changes of the base.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_whittakerIntegral_pullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra
open DerivedGeometry (differentialOperators)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k H R₀ : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing R₀]
  [Algebra k R₀]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {C : Type*} [Category* C] (M : LoopValues k H R₀ C) {ι : Type u} [Finite ι] {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R₀ →ₐ[k] S)
  (g : LoopGroup k H S)

/-- **The Whittaker integral commutes with changes of the base.** -/
theorem nonempty_whittakerIntegral_pullback {S' : Type u} [CommRing S'] [Algebra k S']
    [Algebra.Smooth k S'] (f : S →ₐ[k] S') :
    Nonempty (M.whittakerIntegral D b m ν φ g ⋙ derivedPullback f ≅
      M.whittakerIntegral D b m ν (f.comp φ) (pointsMap k H (mapCoeffAlgHom f) g)) := by
  let σ := D.OrbitIndex b m ν
  let j := IsScalarTower.toAlgHom k S (MvPolynomial σ S)
  let j' := IsScalarTower.toAlgHom k S' (MvPolynomial σ S')
  let F : MvPolynomial σ S →ₐ[k] MvPolynomial σ S' := MvPolynomial.mapAlgHom f
  have hF : F.comp j = j'.comp f := AlgHom.ext fun s => MvPolynomial.map_C _ _
  have : Algebra.Smooth S (MvPolynomial σ S) := ⟨inferInstance, inferInstance⟩
  have hj : j.toRingHom.Smooth := RingHom.smooth_algebraMap.2 this
  obtain ⟨i⟩ := nonempty_directImage_comp_derivedPullback hj
    (CommAlgCat.isPushout_mvPolynomial f σ)
  obtain ⟨e⟩ := nonempty_exponentialTwist_comp_derivedPullback F (D.orbitCharacter b m ν S)
  rw [D.map_orbitCharacter_eq b m ν (f := F) (MvPolynomial.map_X _)] at e
  obtain ⟨i'⟩ := M.pullback (j.comp φ) (pointsMap k H (mapCoeffAlgHom j) g * D.orbitPoint b m ν S) F
  have h1 : pointsMap k H (mapCoeffAlgHom F) (pointsMap k H (mapCoeffAlgHom j) g *
      D.orbitPoint b m ν S) = pointsMap k H (mapCoeffAlgHom j')
        (pointsMap k H (mapCoeffAlgHom f) g) * D.orbitPoint b m ν S' := by
    rw [map_mul, D.map_orbitPoint b m ν f, pointsMap_pointsMap, pointsMap_pointsMap,
      ← LaurentSeries.mapCoeffAlgHom_comp, ← LaurentSeries.mapCoeffAlgHom_comp, hF]
  rw [h1, ← AlgHom.comp_assoc, hF, AlgHom.comp_assoc] at i'
  let A := M.obj (j.comp φ) (pointsMap k H (mapCoeffAlgHom j) g * D.orbitPoint b m ν S)
  let E := exponentialTwist (k := k) (D.orbitCharacter b m ν S)
  exact ⟨Functor.isoWhiskerLeft (A ⋙ E) i ≪≫ Functor.isoWhiskerLeft A
    (Functor.isoWhiskerRight e (directImage j')) ≪≫
      Functor.isoWhiskerRight i' (exponentialTwist _ ⋙ directImage j')⟩

end SatakeTheory.MainEquivalence

end
