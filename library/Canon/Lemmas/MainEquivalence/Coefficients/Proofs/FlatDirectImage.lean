import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.LanglandsStatement.Whittaker.InverseImageTransfer
import Canon.Lemmas.MainEquivalence.Coefficients.LineKernel
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule

/-!
# Direct images along flat maps

Along a flat map the direct image of modules over the operators is the derived functor of the maps
out of the transfer module. If this module is free on the structure map, for instance along an
isomorphism, it is the restriction of scalars.

## Main results

* `DerivedGeometry.nonempty_directImage_iso`: the derived functor.
* `DerivedGeometry.nonempty_directImage_iso_restrictAlong`: restriction of scalars.
-/

universe u

noncomputable section

open BalancedTensorProduct CategoryTheory Limits MulOpposite
open DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Joint

namespace DerivedGeometry

/-- The inverse image is left adjoint to the maps out of the transfer module. -/
def inverseImageAdjunction (k S B : Type u) [CommRing k] [CommRing S] [CommRing B] [Algebra k S]
    [Algebra k B] [Algebra S B] [IsScalarTower k S B] [∀ n, Module.Finite S (PrincipalParts k S n)]
    [∀ n, Module.Projective S (PrincipalParts k S n)] : inverseImage k S B ⊣
      homFunctor (differentialOperators k B) (differentialOperators k S)
        (transferOperators k S B) :=
  (leftTensorAdjunction _ _ _).ofNatIsoLeft (inverseImageTransferIso k S B)

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S B : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] [Module.Flat S B] {f : S →ₐ[k] B}
  (hf : ∀ s, algebraMap S B s = f s)
include hf

/-- Along a flat map the direct image is the derived functor of any right adjoint of the inverse
image. -/
theorem nonempty_directImage_iso_of_adjunction {G : ModuleCat.{u} (differentialOperators k B) ⥤
    ModuleCat.{u} (differentialOperators k S)} [G.Additive] (adj : inverseImage k S B ⊣ G) :
    Nonempty (directImage f ≅ DerivedCategory.kInjectiveDerived G) := by
  obtain rfl : f.toRingHom.toAlgebra = ‹Algebra S B› := Algebra.algebra_ext _ _ fun s => (hf s).symm
  let := f.toRingHom.toAlgebra
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := S) (S := B)
  obtain ⟨e⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  exact ⟨(directImageAdjunction f).rightAdjointUniq (adj.mapDerivedCategory.ofNatIsoLeft e.symm)⟩

/-- **The direct image is the restriction of scalars** if the transfer module is free on the
structure map. -/
theorem nonempty_directImage_iso_restrictAlong
    {ρ : differentialOperators k S →ₐ[k] differentialOperators k B}
    (hρ : ∀ P, ρ P • transferUnit k S B = op P • transferUnit k S B)
    (h : Function.Bijective fun P : differentialOperators k B => P • transferUnit k S B) :
    Nonempty (directImage f ≅ (restrictAlong ρ).mapDerivedCategory) := by
  have := isIso_transferEvaluation hρ h
  obtain ⟨i⟩ := nonempty_directImage_iso_of_adjunction hf
    ((inverseImageAdjunction k S B).ofNatIsoRight (asIso (transferEvaluation hρ)))
  obtain ⟨I, η, hI⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (ModuleCat.{u} (differentialOperators k B))
  exact ⟨i ≪≫ (DerivedCategory.kInjectiveDerivedIsoOfExact (restrictAlong ρ)
    fun K => ⟨I.obj K, η.app K, (hI K).2.2.1, (hI K).2.1⟩).symm⟩

end DerivedGeometry

end
