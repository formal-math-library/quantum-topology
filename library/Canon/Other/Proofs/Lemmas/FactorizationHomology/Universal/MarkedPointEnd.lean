import Canon.Other.Proofs.Lemmas.Category.Coend.Existence
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.MomentMap
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointEndomorphisms
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointUniversality

/-!
# Endomorphisms at a marked point

From a universal cocone off a point with a boundary action whose loops are the loops round the
puncture, the factorization homology with a module category at the point exists, and the
endomorphisms of an inserted object whose internal morphisms preserve colimits are the invariants
of the reduction along the two moment maps.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main results

* `Canon.exists_isFactorizationHomology_markedPoint_end`
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {S : Type} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] MarkedInterval.BoundaryAction.monoidal

/-- The surface with a module category at the point, and endomorphisms of inserted objects in its
factorization homology. -/
theorem exists_isFactorizationHomology_markedPoint_end (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
    (hdual : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))
    {D : PresentableLinearCategory.{w, v, max u v} k}
    {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
    (hσ : σ.IsUniversal) (B : d.punctureInterval.BoundaryAction σ) {G : D.carrier ⥤ A}
    [PreservesColimitsOfSize.{v, v} G] [G.ReflectsIsomorphisms]
    (adj : B.act.flip.obj σ.distinguished ⊣ G) [∀ P a, IsIso (RightActionEnd.tau adj P a)]
    (L : LoopedAction B.act)
    (hloop : ∀ {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (a : A) (X : Fin r → A),
      (L.loop a).hom.app (σ.value.obj e X) = (B.insertion.loopIso e a X).hom)
    (F : CoendAlgebra A) (M : PresentableLinearCategory.{w, v, max u v} k) [MonoidalLeftAction A M]
    [BraidedModuleCategory A M]
    (hMl : ∀ X : A, ∃ _ : (actionLeft (D := M) X).Additive,
      (actionLeft (D := M) X).Linear k ∧ PreservesColimitsOfSize.{v, v} (actionLeft (D := M) X))
    (hMr : ∀ N : M, ∃ _ : (actionRight A N).Additive,
      (actionRight A N).Linear k ∧ PreservesColimitsOfSize.{v, v} (actionRight A N)) :
    ∃ (Dm : PresentableLinearCategory.{w, v, max u v} k)
      (σm : MarkedPointCocone k A Dm M d),
      σm.IsFactorizationHomology ∧
      ∀ (N : M) (U : M.carrier ⥤ A), Nonempty (actionRight A N ⊣ U) →
        PreservesColimitsOfSize.{v, v} U →
        ∃ (C : Mon A) (ρ : F.toMon ⟶ C), IsEndomorphismMomentMap N C F ρ ∧
          ∃ φ : End (σm.toDiscCocone.distinguished.obj N) ≃ₗ[k]
              (𝟙_ A ⟶ (reductionBimodule (L.momentMap adj F) ρ).X),
            (∀ h, IsReductionProduct (L.momentMap adj F) ρ (φ 1) h h) ∧
              ∀ f g, IsReductionProduct (L.momentMap adj F) ρ (φ f) (φ g) (φ (f * g)) := by
  obtain ⟨hA⟩ := exists_rightDualFamily hunit
  have := fun X : A => isLeftAdjoint_tensorLeft X
  have (X : A) : PreservesColimitsOfSize.{v, v} (tensorRight X) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  have : IsLocallyPresentable.{v} M.carrier := M.isLocallyPresentable
  have : HasColimitsOfSize.{v, v} M.carrier := by
    obtain ⟨κ, _, _⟩ := M.isLocallyPresentable.exists_cardinal
    exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have (X : A) : (actionLeft (D := M) X).Additive := (hMl X).choose
  have (X : A) : (actionLeft (D := M) X).Linear k := (hMl X).choose_spec.1
  have (X : A) : PreservesColimitsOfSize.{v, v} (actionLeft (D := M) X) := (hMl X).choose_spec.2
  have (m : M) : (actionRight A m).Additive := (hMr m).choose
  have (m : M) : (actionRight A m).Linear k := (hMr m).choose_spec.1
  have (m : M) : PreservesColimitsOfSize.{v, v} (actionRight A m) := (hMr m).choose_spec.2
  have := (B.colinear.cocontinuousLinear_right σ.distinguished).additive
  have := (B.colinear.cocontinuousLinear_right σ.distinguished).linear
  have : G.Additive := adj.right_adjoint_additive
  have : G.Linear k := linear_rightAdjoint adj
  have hμ : ∀ (V : A) [HasRightDual V], F.ι V ≫ (L.momentMap adj F).hom =
      RightActionEnd.transpose adj (L.contraction σ.distinguished V) :=
    fun V _ => L.ι_momentHom adj F V
  refine ⟨_, markedPointCocone (M := M.carrier) B adj L F.toCoendCowedge (L.momentMap adj F).hom
    hA hμ hdual hloop, isFactorizationHomology_markedPointCocone B adj L F.toCoendCowedge
      (L.momentMap adj F).hom hA hμ hdual hloop hσ, fun N U ⟨adjN⟩ hU => ?_⟩
  have : U.Additive := adjN.right_adjoint_additive
  have : U.Linear k := linear_rightAdjoint adjN
  have (c : A) (n : M) : IsIso (InternalEnd.tau adjN c n) :=
    InternalEnd.isIso_tau_of_isFinitelyPresentable adjN hdual c n
  obtain ⟨ρ, hρ, hev⟩ := InternalEnd.exists_momentMap adjN F
  exact ⟨InternalEnd.alg adjN, ρ, hρ, exists_linearEquiv_end_loopTensor adj L hA adjN F
    (L.momentMap adj F) ρ hμ hev⟩

end Canon

end
