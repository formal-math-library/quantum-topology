import Canon.Other.Proofs.Lemmas.Category.Coend.Existence
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesClosedSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Reduced

/-!
# Factorization homology of a closed surface from that of the punctured one

From a universal cocone off a point of a closed connected surface, with a boundary action whose
loops are the loops round the puncture, the reduced objects carry the factorization homology of the
surface, and the endomorphisms of its distinguished object are the invariants of the reduction of
the moduli algebra along the moment map and the counit.

## Main results

* `Canon.LoopedAction.exists_isFactorizationHomology_end`: the closed surface, from the universal
  cocone, action and loops of the punctured one.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.LoopedAction

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  {o : SurfaceOrientation S} {d : DiscEmbeddings o 1}
  {E : Type (max u v)} [Category.{v} E] [Abelian E] [Linear k E] [IsLocallyPresentable.{v} E]

/-- The reflected cocone extends to a factorization homology of the closed surface, in which the
endomorphisms of the distinguished object are the invariants of the reduction. -/
theorem exists_isFactorizationHomology_end (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
    (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))
    (hS : manifoldInterior 2 S = Set.univ)
    (σ' : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, max u v} k)
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl))
    (hσ' : σ'.IsUniversal) (T : d.punctureInterval.BoundaryAction σ') :
    letI := T.monoidal
    ∀ (L : LoopedAction T.act),
      (∀ {r : ℕ} (e : DiscEmbeddings
          (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
          (X : Fin r → A),
        (L.loop a).hom.app (σ'.value.obj e X) = (T.insertion.loopIso e a X).hom) →
      ∀ {G : E ⥤ A} [PreservesColimitsOfSize.{v, v} G]
        (adj : T.act.flip.obj σ'.distinguished ⊣ G) (F : CoendAlgebra A),
        ∃ (D : PresentableLinearCategory.{w, v, max u v} k) (σ : DiscCocone k A D o),
          σ.IsFactorizationHomology ∧
          ∃ φ : End σ.distinguished ≃ₗ[k]
              (𝟙_ A ⟶ (reductionBimodule (L.momentMap adj F) F.counit).X),
            (∀ h, IsReductionProduct (L.momentMap adj F) F.counit (φ 1) h h) ∧
              ∀ f g, IsReductionProduct (L.momentMap adj F) F.counit (φ f) (φ g) (φ (f * g)) := by
  let := T.monoidal
  intro L hL G _ adj F
  obtain ⟨S₀⟩ := exists_rightDualFamily hunit
  have := fun X : A => isLeftAdjoint_tensorLeft X
  have : HasColimitsOfSize.{v, v} E := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} E
    exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have : HasColimitsOfSize.{v, v} A :=
    IsCardinalLocallyPresentable.toHasColimitsOfSize Cardinal.aleph0
  have : ∀ a : A, PreservesColimitsOfSize.{v, v} (T.act.obj a) :=
    fun a => (T.colinear.cocontinuousLinear_left a).preservesColimits
  obtain ⟨σ, hσ, ⟨i⟩⟩ := L.exists_isUniversal_reduced hS hrigid hσ' T.colinear
    T.insertion hL S₀
  have := (T.colinear.cocontinuousLinear_right σ'.distinguished).additive
  have := (T.colinear.cocontinuousLinear_right σ'.distinguished).linear
  have : G.Additive := adj.right_adjoint_additive
  have : G.Linear k := linear_rightAdjoint adj
  exact ⟨_, σ, hσ.isFactorizationHomology, L.exists_linearEquiv_end_of_iso S₀ adj F i⟩

end Canon.LoopedAction

end
