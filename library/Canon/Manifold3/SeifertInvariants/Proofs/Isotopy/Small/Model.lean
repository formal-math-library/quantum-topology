/-
The small case from sweep-outs of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.FromSmall
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly

/-!
# Uniqueness from the sweep-outs of blocks

A small fibration is read on Seifert blocks whose bottom has a unit residue if a core has one, a
homeomorphism becomes a diffeomorphism, and a small parameter makes the height a sweep-out with
a saddle profile.  So uniqueness up to isotopy follows from the common core on such sweep-outs,
which is the conclusion of `Manifold3.SeifertIsotopy.exists_isotopic_core_of_sweep`.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_sweeps`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- **Uniqueness up to isotopy**, from the common core on sweep-outs of Seifert blocks. -/
theorem isotopicTo_of_sweeps {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    (hsweep : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N) (α β a b : Fin 3 → ℤ)
      (B : SeifertBlocks oN α β a b) (hβ : ∀ i, 0 < β i) (I : SeifertSymbol) (ε : ℝ),
      (∀ i, 2 ≤ β i) → (∀ i, i ≠ 0 → 3 ≤ β i) →
      (∀ j, HasUnitResidue β b j → HasUnitResidue β b 0) → ¬HasExceptionalSymbol oN →
      I.IsNormalised → (B.fibration hβ).HasInvariants oN I → I.IsSmallBase →
      ¬I.IsIsotopyExcluded → B.IsSweep ε → ε ≤ 1 / 1000 →
      IsSaddleProfile (SeifertBlocks.Sweep.profile ε) →
      ∀ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, oN.Preserves oN Φ →
        ∃ V W : (B.fibration hβ).FibredTube, V.α = W.α ∧ ∃ k : N ≃ₜ N,
          Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' (Φ '' V.core) = W.core)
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
  obtain ⟨o⟩ := hor
  refine SeifertFibration.isotopicTo_of_small_inputs o
    (SeifertFibration.not_isIsotopyExcluded ⟨o⟩ hsphere hlens hproduct hprojSum hprism htorus
      hhalfTurn hhw)
    (fun N _ _ _ _ _ _ oN hX T I hI hT hsmall he f hf =>
      SeifertFibration.exists_isotopic_image_core_of_blocks ?_ hX hI hT hsmall he f hf) S S'
  intro N _ _ _ _ _ _ oN α β a b B hβ I hβ2 hβ3 hres hX hI hB hsmall he Φ hΦ
  obtain ⟨ε₁, h₁, hs⟩ := B.exists_isSweep
  obtain ⟨ε₂, h₂, -, hp⟩ := SeifertBlocks.Sweep.exists_isSaddleProfile
  have hε : 0 < min (min ε₁ ε₂) (1 / 1000) := lt_min (lt_min h₁ h₂) (by norm_num)
  exact hsweep N oN α β a b B hβ I _ hβ2 hβ3 hres hX hI hB hsmall he
    (hs _ hε ((min_le_left _ _).trans (min_le_left _ _))) (min_le_right _ _)
    (hp _ hε ((min_le_left _ _).trans (min_le_right _ _))) Φ hΦ

end Manifold3.SeifertIsotopy

end
