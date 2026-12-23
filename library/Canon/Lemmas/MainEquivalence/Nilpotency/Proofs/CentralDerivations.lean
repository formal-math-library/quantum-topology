import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CentralDeformations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DerivationSums
import Canon.Lemmas.MainEquivalence.Deformations.WeightDerivations

/-!
# Operators of the centre of a Lie algebra

The weights of finitely many central one-parameter groups span the action of the centre of the Lie
algebra of a connected reductive group on representations. Each of these groups and the Gysin maps
at a point of a curve give operators on sheaves on local systems. So the sum of the derivations by
their weights is continued by operators, and the vectors of its coefficients reach the centre.

## Main results

* `SatakeTheory.MainEquivalence.exists_continuesDerivation_centre`: the operators of the centre.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsSpectral DerivedGeometry.Prestack MonoidalCategory SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

/-- **The operators of the centre** of the Lie algebra at a point of the curve. -/
theorem exists_continuesDerivation_centre {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Hd : Type u}
    [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal]
    [V.Additive]
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
    {G : sheafColours (tuplesDeRham X PUnit.{u + 1})} {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G}
    {χ : G ⟶ (constantColour _).obj ℓ} (i : Nonempty (ℓ ≅ (toColours _).obj
      ((hoObj (structureSheaf (point k)) :
        StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧))) (hz : IsPointClass z τ χ) :
    ∃ (Q : FDComod.{u, u} k Hd) (w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q)
      (γ : (ColourProduct.pointValues X V).obj Q ⟶
        (LanglandsSpectral.colourPullback (forgetTuple X BG PUnit)).obj
          (pointCoefficients z ℓ ((ColourProduct.pointValues X V).obj Q))),
      IsPointGysin z τ χ γ ∧ (∀ ξ : HopfAlgebra.PointDerivation k Hd,
        (∀ ξ' : HopfAlgebra.PointDerivation k Hd, ⁅ξ, ξ'⁆ = 0) → w.Reaches ξ) ∧
        ∀ M : sheafColours (localSystems X BG), ∃ b : M ⟶ M ⊗ _, ContinuesDerivation V w γ b := by
  obtain ⟨r, ζ, w, hζ, hw, hc⟩ := exists_weightDerivations hGd
  obtain ⟨Q, θ, γ, hγ, hb, hθ⟩ := hz.exists_continuesDerivation w fun j =>
    exists_continuesDerivation_cocharacter hGd hη hV i hz (hζ j) (hw j)
  choose p hp using hθ
  refine ⟨Q, θ, γ, hγ, fun ξ hξ => ?_, hb⟩
  obtain ⟨c, hc⟩ := hc ξ hξ
  let f (j : Fin r) : Module.Dual k Q := FDComod.Hom.toLinearMap (p j)
  refine ⟨∑ j, c j • f j, fun U v => ?_⟩
  rw [← hc, ← LinearMap.coe_lTensorHom]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hp]; rfl

end SatakeTheory.MainEquivalence

end
