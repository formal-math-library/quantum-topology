import Canon.Lemmas.MainEquivalence.Comparison.Proofs.EquivariantCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.LeftColours
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.RightColours
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ProductCoefficients

/-!
# Langlands functors of a product and of its factors

Let `G = G₁ × G₂` be reductive, and let the Satake functors of `G₁` and `G₂` be restrictions of that
of `G`.  Half-twisted crystals for `G` have coefficients in each factor, by a chart of the vacuum
coefficient of the other one.  These carry colours and vacuum coefficients, so the Langlands
functors take them to direct images between the stacks of local systems.

## Main results

* `SatakeTheory.MainEquivalence.exists_factorFunctors_of_satake`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra SatakeTheory.CoarseFunctor TensorProduct
open _root_.MainEquivalence
open _root_.MainEquivalence.VacuumUnique (rootMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)] [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))]
  {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)} {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}

variable (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁) (h₁ : P₁.IsDual Pd₁)
  (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂) (h₂ : P₂.IsDual Pd₂)
  (hG : IsReductive k (H₁ ⊗[k] H₂))
  (hQ : _root_.MainEquivalence.IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQd : _root_.MainEquivalence.IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)

include hGd₁ h₁ hGd₂ h₂ hQ hQd

/-- **The coefficients in the two factors of a product**: let the Satake functors of `D₁` and `D₂`
be restrictions of that of `D`.  Then the coefficients in the factors carry colours and vacuum
coefficients, so the Langlands functors take them to direct images. -/
theorem exists_factorFunctors_of_satake (D : LanglandsDatum X Q Qd) (D₁ : LanglandsDatum X P₁ Pd₁)
    (D₂ : LanglandsDatum X P₂ Pd₂) (hθ₁ : D₁.θ = D.θ) (hθ₂ : D₂.θ = D.θ) {q₁ : D.BG ⟶ D₁.BG}
    (hq₁ : IsInducedClassifyingMap (FDComod.includeLeftBialgHom k Hd₁ Hd₂) D.η D₁.η q₁)
    {q₂ : D.BG ⟶ D₂.BG}
    (hq₂ : IsInducedClassifyingMap (FDComod.includeRightBialgHom k Hd₁ Hd₂) D.η D₂.η q₂)
    (hS₁ : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X q₁ ≫ D.S ≫ isogenyPullback (leftTransfer hG₁ hG) X))
    (hS₂ : AreNaturallyEquivalentOver (automorphicFamily.proj k H₂ X) D₂.S
      (representationRestriction X q₂ ≫ D.S ≫ isogenyPullback (rightTransfer hG₂ hG) X)) :
    ∃ C : ProductCoefficients D D₁ D₂,
      CarriesColours (representationRestriction X q₁ ≫ D.S) D₁.S C.toLeft ∧
      CarriesColours (representationRestriction X q₂ ≫ D.S) D₂.S C.toRight ∧
      ∃ (E : LanglandsDatum.FactorFunctors (FDComod.includeLeftBialgHom k Hd₁ Hd₂)
          (FDComod.includeRightBialgHom k Hd₁ Hd₂) D D₁ D₂)
        (E' : LanglandsDatum.FactorFunctors (FDComod.includeRightBialgHom k Hd₁ Hd₂)
          (FDComod.includeLeftBialgHom k Hd₁ Hd₂) D D₂ D₁),
        (E.q₁ = q₁ ∧ E.q₂ = q₂ ∧ E.κ₁ = StableHomotopy.map _ _ C.toLeft ∧
          E.κ₂ = StableHomotopy.map _ _ C.toRight) ∧
        (E'.q₁ = q₂ ∧ E'.q₂ = q₁ ∧ E'.κ₁ = StableHomotopy.map _ _ C.toRight ∧
          E'.κ₂ = StableHomotopy.map _ _ C.toLeft) ∧
        E.IsEquivariant (FDComod.includeLeftBialgHom k H₁ H₂)
          (FDComod.includeRightBialgHom k H₁ H₂) ∧
        E'.IsEquivariant (FDComod.includeRightBialgHom k H₁ H₂)
          (FDComod.includeLeftBialgHom k H₁ H₂) := by
  have := quasicategory_dgAlgebra k
  have hGd := (isReductive_tensorProduct hGd₁ hGd₂).1
  obtain ⟨F, hF, hF', ⟨β⟩, ⟨φ⟩⟩ := exists_bundleProduct D₁.isDetLine D₂.isDetLine D.isDetLine
  obtain ⟨C₁, C₂, hC₁, hC₂⟩ := VacuumUnique.exists_productCharts hQ hG₁ hG₂ φ hF'.some
    (hθ₁ ▸ D₁.isVacuumCoefficient) (hθ₂ ▸ D₂.isVacuumCoefficient) D.isVacuumCoefficient
  obtain ⟨κ₁, hκ₁⟩ := exists_factorCoefficient_timesRoot φ
    (hasCompactUnits_deRhamSpec C₂.coordinates) C₂.isTensorWith (rootMap C₂.root)
  obtain ⟨κ₂, hκ₂⟩ := exists_factorCoefficient_rootTimes φ
    (hasCompactUnits_deRhamSpec C₁.coordinates) C₁.isTensorWith (rootMap C₁.root)
  let C : ProductCoefficients D D₁ D₂ :=
    ⟨F, invTransformation β, φ, C₁, C₂, κ₁, κ₂, hF, hκ₁, hκ₂⟩
  have hcol₁ : CarriesColours (representationRestriction X q₁ ≫ D.S) D₁.S C.toLeft :=
    carriesColours_timesRoot hG₁ hG₂ hQ D₁.isDetLine hF' φ D.isLocallyFreeOfRank hG hGd₁ hGd₂ h₁ h₂ hQd
      D.isClassifyingStack D₁.isClassifyingStack D.isSatakeMap D₁.isSatakeMap hq₁ hS₁ C₂ hκ₁
  have hcol₂ : CarriesColours (representationRestriction X q₂ ≫ D.S) D₂.S C.toRight :=
    carriesColours_rootTimes hG₁ hG₂ hQ D₂.isDetLine hF' φ D.isLocallyFreeOfRank hG hGd₁ hGd₂ h₁ h₂ hQd
      D.isClassifyingStack D₂.isClassifyingStack D.isSatakeMap D₂.isSatakeMap hq₂ hS₂ C₁ hκ₂
  exact ⟨C, hcol₁, hcol₂, C.exists_isEquivariant hG hGd hG₁ hGd₁ hG₂ hGd₂ hq₁ hq₂ hcol₁ hcol₂
    (hC₁ _ hκ₁) (hC₂ _ hκ₂)⟩

end SatakeTheory.MainEquivalence

end
