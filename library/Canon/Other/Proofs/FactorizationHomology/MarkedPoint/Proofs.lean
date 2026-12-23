import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.Other.Proofs.Category.EndomorphismMomentMap
import Canon.Other.Proofs.Category.HamiltonianReduction
import Canon.Other.Proofs.FactorizationHomology.MarkedPoint
import Canon.Other.Proofs.Lemmas.Category.HamiltonianReduction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.MarkedPointExistence
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Endomorphisms of the distinguished object as Hamiltonian reduction: proof

Off the centre of the disc the surface is connected without boundary, so its spaces of discs are
path connected and the models give a universal cocone there; the reduction is that of this cocone.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction

namespace Canon

universe w v u

attribute [local instance 1100] Abelian.hasCoequalizers

/-- The endomorphisms of the distinguished object, and of an object inserted at a marked point,
are Hamiltonian reductions of the moduli algebra of the punctured surface.

Route: departs from Ben-Zvi, Brochier and Jordan, Theorem 5.4, in using no category of the annulus
and no relative tensor product. The homology of the punctured surface, which they take from their
earlier paper, is `ModuleCocone.exists_isUniversal_adjunction`, with path connected spaces of discs
by `pathConnectedSpace_discEmbeddings`. For their decomposition (5.1) by excision we have
`LoopedAction.exists_isUniversal_reduced`: the closed surface is the reflective subcategory of
objects reduced for the loop round the puncture; for (5.2),
`isFactorizationHomology_markedPointCocone`. In place of their Proposition 5.5 on morphisms in
relative tensor products, `LoopedAction.exists_linearEquiv_end_reflection` and
`exists_linearEquiv_end_loopTensor` compute by the adjunctions of the reflection and insertion and
the projection formula `RightActionEnd.isIso_tau_of_compact`. The maps from the coend algebra of
their Proposition 4.2 are `LoopedAction.momentMap` and, at an inserted object,
`InternalEnd.exists_momentMap`. -/
theorem exists_linearEquiv_end_reduction_proved (k : Type w) [Field k] (A : Type u) [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [BalancedBraided A] [IsRigidCompactlyGenerated k A]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hsurface : manifoldInterior 2 S = Set.univ) (o : SurfaceOrientation S)
    (d : DiscEmbeddings o 1) :
    ∃ (D : PresentableLinearCategory.{w, v, max u v} k) (σ : DiscCocone k A D o)
      (D' : PresentableLinearCategory.{w, v, max u v} k)
      (σ' : DiscCocone k A D'
        (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl))
      (T : d.punctureInterval.BoundaryAction σ') (B : Mon A) (F : CoendAlgebra A)
      (μ : ({ X := F.pt, mon := F.monObj } : Mon A) ⟶ B)
      (ε : ({ X := F.pt, mon := F.monObj } : Mon A) ⟶ Mon.trivial A),
      σ.IsFactorizationHomology ∧ σ'.IsFactorizationHomology ∧ T.IsQuantumMomentMap B F μ ∧
      (∀ (V : A) [HasRightDual V], F.ι V ≫ ε.hom = ExactPairing.evaluation V (Vᘁ : A)) ∧
      (∃ φ : End σ.distinguished ≃ₗ[k] (𝟙_ A ⟶ (reductionBimodule μ ε).X),
        ∀ f g h, IsReductionProduct μ ε (φ f) (φ g) h ↔ h = φ (f * g)) ∧
      ∀ (M : PresentableLinearCategory.{w, v, max u v} k) [MonoidalLeftAction A M]
        [BraidedModuleCategory A M],
        (∀ X : A, ∃ _ : (actionLeft (D := M) X).Additive,
          (actionLeft (D := M) X).Linear k ∧
            PreservesColimitsOfSize.{v, v} (actionLeft (D := M) X)) →
        (∀ N : M, ∃ _ : (actionRight A N).Additive,
          (actionRight A N).Linear k ∧ PreservesColimitsOfSize.{v, v} (actionRight A N)) →
        ∃ (Dm : PresentableLinearCategory.{w, v, max u v} k)
          (σm : MarkedPointCocone k A Dm M d),
          σm.IsFactorizationHomology ∧
          ∀ (N : M) (G : M.carrier ⥤ A), Nonempty (actionRight A N ⊣ G) →
            PreservesColimitsOfSize.{v, v} G →
            ∃ (C : Mon A) (ρ : ({ X := F.pt, mon := F.monObj } : Mon A) ⟶ C),
              IsEndomorphismMomentMap N C F ρ ∧
              ∃ φ : End (σm.toDiscCocone.distinguished.obj N) ≃ₗ[k]
                  (𝟙_ A ⟶ (reductionBimodule μ ρ).X),
                ∀ f g h, IsReductionProduct μ ρ (φ f) (φ g) h ↔ h = φ (f * g) := by
  have := IsRigidCompactlyGenerated.isLocallyFinitelyPresentable (k := k) (C := A)
  have : IsLocallyPresentable.{v} A := ⟨⟨_, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
  have := IsRigidCompactlyGenerated.preservesColimits_tensorLeft (k := k) (C := A)
  have hunit := IsRigidCompactlyGenerated.isFinitelyPresentable_unit (k := k) (C := A)
  have hrigid := IsRigidCompactlyGenerated.hasDuals_of_compact (k := k) (C := A)
  obtain ⟨E, _, _, _, _, σ', G, adj, hσ', hG, hG'⟩ :=
    exists_isUniversal_punctured (k := k) (A := A) hsurface o d
  obtain ⟨D, σ, T, B, F, μ, ε, h₁, h₂, h₃, h₄, ⟨φ, -, hφ⟩, hM⟩ :=
    hσ'.exists_linearEquiv_end_reduction hunit hrigid hsurface adj
  refine ⟨D, σ, _, σ', T, B, F, μ, ε, h₁, h₂, h₃, h₄,
    ⟨φ, fun f g h ↦ ⟨fun w ↦ w.unique (hφ f g), fun e ↦ e ▸ hφ f g⟩⟩, fun M _ _ hl hr ↦ ?_⟩
  obtain ⟨Dm, σm, hm, hN⟩ := hM M hl hr
  refine ⟨Dm, σm, hm, fun N G hadj hG'' ↦ ?_⟩
  obtain ⟨C, ρ, hρ, ψ, -, hψ⟩ := hN N G hadj hG''
  exact ⟨C, ρ, hρ, ψ, fun f g h ↦ ⟨fun w ↦ w.unique (hψ f g), fun e ↦ e ▸ hψ f g⟩⟩

end Canon
