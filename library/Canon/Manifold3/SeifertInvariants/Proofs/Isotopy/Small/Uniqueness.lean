/-
Uniqueness up to isotopy from the step of the descent.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Model
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Wiring

/-!
# Uniqueness from the step of the descent

The step of the descent gives the common core of the small case on each sweep-out of blocks, so it
gives uniqueness up to isotopy.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_descentStep`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **Uniqueness up to isotopy**, from the step of the descent on every sweep-out. -/
theorem isotopicTo_of_descentStep {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    (hdescent : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N) (α β a b : Fin 3 → ℤ)
      (B : SeifertBlocks oN α β a b) (hβ : ∀ i, 0 < β i) (I : SeifertSymbol) (ε : ℝ),
      (∀ i, 2 ≤ β i) → (∀ i, i ≠ 0 → 3 ≤ β i) →
      (∀ j, HasUnitResidue β b j → HasUnitResidue β b 0) → ¬HasExceptionalSymbol oN →
      I.IsNormalised → (B.fibration hβ).HasInvariants oN I → I.IsSmallBase →
      ¬I.IsIsotopyExcluded → B.IsSweep ε → ε ≤ 1 / 1000 →
      IsSaddleProfile (SeifertBlocks.Sweep.profile ε) →
      ∀ (L A A' E E' γ : Set N) (X : LevelBlocks oN L A A') (D F : Set N),
        IsPairCurve L A A' E E' γ → X.IsReady E E' → X.IsFramed D F →
        (∀ (Y : LevelBlocks oN L A A') (D₁ F₁ : Set N), Y.IsReady E E' → Y.CoresIn X →
          Y.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard) →
        (D ∩ E ∩ L).Nonempty →
        (∀ (Y : LevelBlocks oN L A A') (D₁ F₁ : Set N), Y.IsReady E E' → Y.CoresIn X →
          Y.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E) →
        ∃ (X' : LevelBlocks oN L A A') (D' F' : Set N), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard)
    (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hsphere : IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hlens : ∀ (p : ℕ) (q : ℤ), 2 ≤ p → IsCoprime (p : ℤ) q → IsEmpty (M ≃ₜ LensSpace p q))
    (hproduct : IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
    (hprojSum : ∀ (A : Type) [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
      [IsManifold (𝓡 3) ∞ A] (A' : Type) [TopologicalSpace A']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A'] [IsManifold (𝓡 3) ∞ A'] (P : Type)
      [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      [T2Space A] [T2Space A'] [T2Space P]
      (oA : Manifold.Orientation (𝓡 3) A) (oA' : Manifold.Orientation (𝓡 3) A')
      (oP : Manifold.Orientation (𝓡 3) P),
      IsRealProjectiveSpace (𝓡 3) A → IsRealProjectiveSpace (𝓡 3) A' →
        IsConnectedSum oA oA' oP → IsEmpty (M ≃ₜ P))
    (hprism : ¬∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n)
    (htorus : IsEmpty (M ≃ₜ Circle × Circle × Circle))
    (hhalfTurn : ¬IsHalfTurnManifold M)
    (hhw : ¬IsHantzscheWendt M)
    (S S' : SeifertFibration M) : S.IsotopicTo S' := by
  refine isotopicTo_of_sweeps ?_ hor hsphere hlens hproduct hprojSum hprism htorus hhalfTurn hhw
    S S'
  intro N _ _ _ _ _ _ oN α β a b B hβ I ε hβ2 hβ3 hres hX hI hB hsmall hex hs hε hg Φ _
  have hstep :=
    hdescent N oN α β a b B hβ I ε hβ2 hβ3 hres hX hI hB hsmall hex hs hε hg
  exact exists_isotopic_core_of_descentStep hI hB hsmall hβ2 hβ3 hres hs hε hg Φ.toHomeomorph hstep

end Manifold3.SeifertIsotopy

end
