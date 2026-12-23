/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LiftRelation
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairReading

/-!
# Inverse images of classes on the windows of graphs

Relations between inverse images of classes on the loops are read on the pairs of graphs.

## Main results

* `SatakeTheory.exists_lift_of_cups`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Abelian
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {Ψ : GraphPairing P ρ} {μ : (ρ.cohomology P γ).Monoidal}
  {lift : FamilyLift (space := windowSpace ρ) P ρ γ (systemPoints k) (windowObj ρ P)}

include hG

set_option maxHeartbeats 4000000 in
/-- **The inverse image of a class on the loops carries an endomorphism of cohomology to a
relation** that is read on the products with the unit. -/
theorem exists_lift_of_cups (hK : IsKunneth P ρ γ (isAssociativeMult_systemMult ρ) Ψ.even Ψ.natural
      Ψ.assoc (systemBottom P ρ γ hγ) μ lift) (A : ρ.SatakeCategory P) :
    ∃ n, ∀ N b, n ≤ N → n ≤ b → ∀ (η : ρ.cohomology P γ ⟶ ρ.cohomology P γ)
      (R : PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b)) →
        PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b)) → Prop)
      (R₂ : PointClasses (loopFactorSpace k ρ N b) (loopModule P ρ A (𝟙_ _) N b) →
        PointClasses (loopFactorSpace k ρ N b) (loopModule P ρ A (𝟙_ _) N b) → Prop),
      (∀ l, ∃ l', R l l') →
      (∀ l l' l₁ (v : PointClasses (windowSpace ρ 0 b) (windowObj ρ P (𝟙_ _) 0 b)), R l l' →
        R₂ (boxClasses l v) (boxClasses l₁ v) → boxClasses l' v = boxClasses l₁ v) →
      (∀ z, R₂ (actPoint (pairMult k ρ N b) (loopPsi P ρ Ψ A (𝟙_ _) N b)
          (latticeReading P ρ γ hγ (A ⊗ 𝟙_ _) (N + b) z))
        (actPoint (pairMult k ρ N b) (loopPsi P ρ Ψ A (𝟙_ _) N b)
          (latticeReading P ρ γ hγ (A ⊗ 𝟙_ _) (N + b) ((η.app (A ⊗ 𝟙_ _)).hom z)))) →
      ∀ u, R (lift A b (N + b) u) (lift A b (N + b) ((η.app A).hom u)) := by
  have hi : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have hK' := KunnethBijective.pointInputs (systemPoints k) rfl HEq.rfl
    kunnethBijective_smoothExternalSystem exists_bound_of_quasicoherentModules
  obtain ⟨n, h⟩ := IsKunneth.exists_lift_of_cups hK quasicoherentModules
    (by exact hK'.1) (by exact exists_quasicoherentModules_windowObj)
    (by exact exists_bijective_windowBottom ρ γ hγ _ hG _) A
  refine ⟨n, fun N b hN hb η R R₂ hR hbox hact u => ?_⟩
  exact h b (N + b) hb (by omega) η R R₂ hR (by exact hbox) (by exact hact) u

end SatakeTheory

end
