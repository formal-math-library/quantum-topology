/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyLift
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairReading

/-!
# Levels at which inverse images of classes extend to the family of an object
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows HopfAlgebra
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian zariskiTopologyPoints
  smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {Ψ : GraphPairing P ρ} {μ : (ρ.cohomology P γ).Monoidal}
  {lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
    PointClasses (windowSpace ρ b c) (windowObj ρ P A b c)}
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1600000 in
/-- **Levels of a lift**: from some level on the inverse image of the classes of an object has the
properties by which it extends to the family of the object. -/
theorem Internal.exists_liftLevels (hG : IsReductive k H) (hK : IsLoopKunneth P ρ γ hγ Ψ μ lift)
    (huniv : IsUniversalPairing ρ P ψ)
    (hpsi : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (Ψ.psi A B a b c) (ψ A B a b c)) (A : ρ.SatakeCategory P) :
    ∃ n, ∀ N a, n ≤ N → n ≤ a → HasPairLevels ψ A (𝟙_ _) a (N + a) ∧
      HEq (ψ A (𝟙_ _) 0 a (N + a)) (Ψ.psi A (𝟙_ _) 0 a (N + a)) ∧
      (∀ x, (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
          (isAssociativeMult_systemMult ρ) Ψ.psi Ψ.even Ψ.natural Ψ.assoc).pair k A (𝟙_ _)
            0 a (N + a)
          (systemBottom P ρ γ hγ (A ⊗ 𝟙_ _) (N + a) (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
        (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
          (isAssociativeMult_systemMult ρ) Ψ.psi Ψ.even Ψ.natural Ψ.assoc).box k A (𝟙_ _)
            0 a (N + a) (lift A a (N + a) x)
          (systemBottom P ρ γ hγ (𝟙_ _) a (μ.toLaxMonoidal.ε.hom (1 : k)))) ∧
      Function.Injective fun x => (ofFamilies (systemPoints k) (systemMult ρ)
        (windowHom ρ P) (isAssociativeMult_systemMult ρ) Ψ.psi Ψ.even Ψ.natural Ψ.assoc).box k A
          (𝟙_ _) 0 a (N + a) x
          (systemBottom P ρ γ hγ (𝟙_ _) a (μ.toLaxMonoidal.ε.hom (1 : k))) := by
  refine (exists_readingLevels ρ huniv hpsi A (𝟙_ _)).elim fun n₁ h₁ => ?_
  refine (hK.lift_spec A).elim fun n₂ h₂ => ?_
  refine (Internal.exists_injective_windowBox_unit ρ γ hγ Ψ.even Ψ.natural Ψ.assoc hG
    hK.unit_bijective A).elim fun n₃ h₃ => ⟨n₁ + n₂ + n₃, fun N a hN ha => ?_⟩
  have h := (h₁ a N (by omega) (by omega)).2
  exact ⟨h.1, h.2, h₂ a (N + a) (by omega) (by omega), h₃ a (N + a) (by omega) (by omega)⟩

end SatakeTheory

end
