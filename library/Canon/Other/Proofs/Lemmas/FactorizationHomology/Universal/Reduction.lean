import Canon.Other.Proofs.Lemmas.Category.LoopedAction.ProjectionFormula
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesMomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.ClosedSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DistinguishedAdjoint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointEnd
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Loops
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal

/-!
# Endomorphisms as reductions, from the punctured surface

A universal cocone off a point of a closed connected surface, with a boundary action and a
conservative cocontinuous right adjoint of acting on the distinguished object, gives the moduli
algebra with its moment map, the factorization homology of the surface and of the surface with a
module category at the point, and their endomorphisms as invariants of reductions.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Theorem 1.1.

## Main results

* `Canon.MarkedInterval.BoundaryAction.exists_linearEquiv_end_reduction`
* `Canon.DiscCocone.IsUniversal.exists_linearEquiv_end_reduction`: with the action at the puncture.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction

noncomputable section

namespace Canon.MarkedInterval.BoundaryAction

universe w v u

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] MarkedInterval.BoundaryAction.monoidal

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  {o : SurfaceOrientation S} {d : DiscEmbeddings o 1}
  {E : Type (max u v)} [Category.{v} E] [Abelian E] [Linear k E] [IsLocallyPresentable.{v} E]

/-- The closed surface and the surface with a marked point, from the punctured surface. -/
theorem exists_linearEquiv_end_reduction (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
    (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X →
      Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X))
    (hS : manifoldInterior 2 S = Set.univ)
    {σ' : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, max u v} k)
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
    (hσ' : σ'.IsUniversal) (T : d.punctureInterval.BoundaryAction σ') {G : E ⥤ A}
    [PreservesColimitsOfSize.{v, v} G] [G.ReflectsIsomorphisms]
    (adj : T.act.flip.obj σ'.distinguished ⊣ G) :
    ∃ (D : PresentableLinearCategory.{w, v, max u v} k) (σ : DiscCocone k A D o)
      (B : Mon A) (F : CoendAlgebra A) (μ : F.toMon ⟶ B) (ε : F.toMon ⟶ Mon.trivial A),
      σ.IsFactorizationHomology ∧ σ'.IsFactorizationHomology ∧ T.IsQuantumMomentMap B F μ ∧
      (∀ (V : A) [HasRightDual V], F.ι V ≫ ε.hom = ExactPairing.evaluation V (Vᘁ : A)) ∧
      (∃ φ : End σ.distinguished ≃ₗ[k] (𝟙_ A ⟶ (reductionBimodule μ ε).X),
        (∀ h, IsReductionProduct μ ε (φ 1) h h) ∧
          ∀ f g, IsReductionProduct μ ε (φ f) (φ g) (φ (f * g))) ∧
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
          ∀ (N : M) (U : M.carrier ⥤ A), Nonempty (actionRight A N ⊣ U) →
            PreservesColimitsOfSize.{v, v} U →
            ∃ (C : Mon A) (ρ : F.toMon ⟶ C), IsEndomorphismMomentMap N C F ρ ∧
              ∃ φ : End (σm.toDiscCocone.distinguished.obj N) ≃ₗ[k]
                  (𝟙_ A ⟶ (reductionBimodule μ ρ).X),
                (∀ h, IsReductionProduct μ ρ (φ 1) h h) ∧
                  ∀ f g, IsReductionProduct μ ρ (φ f) (φ g) (φ (f * g)) := by
  have hdual : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X) :=
    fun X hX => (hrigid X hX).2
  obtain ⟨F⟩ := nonempty_coendAlgebra hunit
  let L : LoopedAction T.act := T.loopedAction hσ'
  have hL {r : ℕ} (e : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
      (X : Fin r → A) : (L.loop a).hom.app (σ'.value.obj e X) = (T.insertion.loopIso e a X).hom :=
    T.loopedAction_app hσ' e a X
  have (P : E) : PreservesColimitsOfSize.{v, v} (T.act.flip.obj P) :=
    (T.colinear.cocontinuousLinear_right P).preservesColimits
  have (P : E) (c : A) : IsIso (RightActionEnd.tau adj P c) :=
    RightActionEnd.isIso_tau_of_compact adj (fun X hX => (hrigid X hX).1) P c
  obtain ⟨D, σ, hσ, hφ⟩ :=
    L.exists_isFactorizationHomology_end hunit hdual hS σ' hσ' T hL adj F
  refine ⟨D, σ, RightActionEnd.algebra adj, F, L.momentMap adj F, F.counit, hσ,
    hσ'.isFactorizationHomology, ?_, fun V _ => F.ι_counitHom V, hφ, fun M _ _ hMl hMr => ?_⟩
  · refine T.isQuantumMomentMap_of_contraction L hL adj F _ fun V _ => ?_
    change (T.act.map (F.ι V ≫ L.momentHom adj F)).app σ'.distinguished ≫ _ = _
    rw [L.ι_momentHom, RightActionEnd.transpose_ev]
  · exact exists_isFactorizationHomology_markedPoint_end hunit hdual hσ' T adj L hL F M hMl hMr

end Canon.MarkedInterval.BoundaryAction

namespace Canon.DiscCocone.IsUniversal

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  {o : SurfaceOrientation S} {d : DiscEmbeddings o 1}
  {E : Type (max u v)} [Category.{v} E] [Abelian E] [Linear k E] [IsLocallyPresentable.{v} E]

/-- The whole reduction from a universal cocone of the punctured surface whose value at the marked
disc has a conservative cocontinuous right adjoint. -/
theorem exists_linearEquiv_end_reduction (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
    (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X →
      Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X))
    (hS : manifoldInterior 2 S = Set.univ)
    {σ' : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, max u v} k)
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
    (hσ' : σ'.IsUniversal) {G : E ⥤ A} [PreservesColimitsOfSize.{v, v} G]
    [G.ReflectsIsomorphisms] (adj : σ'.oneDisc d.punctureInterval.disc ⊣ G) :
    ∃ (D : PresentableLinearCategory.{w, v, max u v} k) (σ : DiscCocone k A D o)
      (T : d.punctureInterval.BoundaryAction σ') (B : Mon A) (F : CoendAlgebra A)
      (μ : F.toMon ⟶ B) (ε : F.toMon ⟶ Mon.trivial A),
      σ.IsFactorizationHomology ∧ σ'.IsFactorizationHomology ∧ T.IsQuantumMomentMap B F μ ∧
      (∀ (V : A) [HasRightDual V], F.ι V ≫ ε.hom = ExactPairing.evaluation V (Vᘁ : A)) ∧
      (∃ φ : End σ.distinguished ≃ₗ[k] (𝟙_ A ⟶ (reductionBimodule μ ε).X),
        (∀ h, IsReductionProduct μ ε (φ 1) h h) ∧
          ∀ f g, IsReductionProduct μ ε (φ f) (φ g) (φ (f * g))) ∧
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
          ∀ (N : M) (U : M.carrier ⥤ A), Nonempty (actionRight A N ⊣ U) →
            PreservesColimitsOfSize.{v, v} U →
            ∃ (C : Mon A) (ρ : F.toMon ⟶ C), IsEndomorphismMomentMap N C F ρ ∧
              ∃ φ : End (σm.toDiscCocone.distinguished.obj N) ≃ₗ[k]
                  (𝟙_ A ⟶ (reductionBimodule μ ρ).X),
                (∀ h, IsReductionProduct μ ρ (φ 1) h h) ∧
                  ∀ f g, IsReductionProduct μ ρ (φ f) (φ g) (φ (f * g)) := by
  let T : d.punctureInterval.BoundaryAction σ' := MarkedInterval.shiftBoundaryAction hσ'
  obtain ⟨adj'⟩ := T.exists_adjunction_distinguished adj
  obtain ⟨D, σ, B, F, μ, ε, h⟩ := T.exists_linearEquiv_end_reduction hunit hrigid hS hσ' adj'
  exact ⟨D, σ, T, B, F, μ, ε, h⟩

end Canon.DiscCocone.IsUniversal

end
