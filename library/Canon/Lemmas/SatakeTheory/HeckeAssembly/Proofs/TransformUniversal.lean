import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TransformExists
import Canon.Lemmas.SatakeTheory.HeckeAssembly.UniversalRestrict

/-!
# The transformation of a Hecke functor is universal

The transformation from the pair of `h^*F` and `r^*M` to the pullback of the value of the Hecke
functor along `h'` is, at every object, a universal arrow out of the pair in the monoidal homotopy
categories of sheaves.

## Main results

* `SatakeTheory.isUniversalOver_component_of_isHeckeTransform`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry SSet InfinityCat
  InfinityCat.Operators

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] {L : StackLine (bunStack X G)}
  {H : ClassicalPrestack k} {ρ : StackLine H}
  {r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory} {T : ClassicalPrestack k}
  {g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι))}
  {K : SSet.{u + 1}} {M : K ⟶ halfTwisted ρ} {F N : K ⟶ halfTwistedProd L T}
  {x : K ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}
  {pr : Fin 2 → (K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}))}
  {u : K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}

/-- **The transformation of a Hecke functor is universal** at every object. -/
theorem isUniversalOver_component_of_isHeckeTransform
    (h : IsHeckeTransform L ρ r g φ M F N x pr u)
    (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))) (v : K _⦋0⦌) :
    ∃ e : SSet.Edge (x.app _ v) ((Prestack.pullback (ClassicalPrestack.deRhamMap
        (heckeGerbeTarget L ρ r g φ))).app _ (N.app _ v).1.1),
      e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) ∧
      (homotopyIndex (Prestack.qcohProj _)).IsHomLift (FinPtd.fold.{u + 1} 2)
        (Truncated.HomotopyCategory.homMk e.toTruncated) ∧
      ∀ ⦃m : FinPtd.{u + 1}⦄ (ψ : FinPtd.of.{u + 1} 1 ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver (homotopyIndex (Prestack.qcohProj _)) (homotopyIndex (Prestack.qcohProj _))
          (Truncated.mapHomotopyCategory ((truncation 2).map (Prestack.pullback
            (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))))) (FinPtd.fold.{u + 1} 2) ψ
          (y := Truncated.HomotopyCategory.mk (N.app _ v).1.1)
          (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨hC, hB, l, adj, P, t, γ, η, ht, hγ₀, hγ₁, hγ, hη, hu⟩ := h
  obtain ⟨hV, hX, hf, ⟨l₀, ⟨adj₀⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hU
  obtain ⟨hC₀, hD₀, -, hl⟩ := leftAdjointRestricts_heckeGerbeTarget L ρ r g φ hU
  exact exists_isUniversalOver_of_projections hf adj₀ rfl rfl (hl l₀ adj₀)
    (Subcomplex.lift_ι _ _) adj hγ₀ hγ₁ hγ hη ht.2 hu v

end SatakeTheory
