/-
The manifolds of the excluded symbols are the exceptions of uniqueness up to isotopy.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RecognitionProjective
import Canon.Lemmas.Manifold3.SeifertIsotopy.ProjectiveSum
import Canon.Manifold3.RealProjectiveSpace
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RecognitionFlat
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RecognitionSphere
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RecognitionTorus

/-!
# No fibration of a manifold off the list has an excluded symbol

The symbols over the sphere with at most two cone points are those of the 3-sphere, the lens
spaces and `S² × S¹`, the symbols `(2, 2, n)` those of the prism manifolds, the projective plane
with at most one cone point gives these or the sum of two projective spaces, and the four symbols
with Euler number zero give the 3-torus, the half-turn and the Hantzsche–Wendt manifold.

## Main results

* `Manifold3.SeifertFibration.not_isIsotopyExcluded`
-/

open scoped Manifold ContDiff

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Recognition of the exceptions.** On a manifold that is none of the exceptions no fibration
has an excluded symbol. -/
theorem not_isIsotopyExcluded (hor : Manifold.IsOrientableB (𝓡 3) M)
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
    (hhalfTurn : ¬IsHalfTurnManifold M) (hhw : ¬IsHantzscheWendt M)
    {o : Manifold.Orientation (𝓡 3) M} (S : SeifertFibration M) (I : SeifertSymbol)
    (hI : I.IsNormalised) (hS : S.HasInvariants o I) : ¬I.IsIsotopyExcluded := by
  have hno : ¬(Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) := by
    rintro (⟨⟨e⟩⟩ | ⟨p, q, hp, hq, ⟨e⟩⟩ | ⟨⟨e⟩⟩)
    exacts [hsphere.false e, (hlens p q hp hq).false e, hproduct.false e]
  rintro (⟨ho, hg, hc⟩ | ⟨ho, hg, hc, h2⟩ | ⟨ho, hg, hc⟩ | ⟨he, hkind⟩)
  · exact hno (hS.sphere_or_lensSpace_or_product ho hg hc)
  · exact hprism ⟨S, hS.exists_prism_system ho hg hc h2⟩
  · rcases hS.prism_or_sphereCircle_quotient ho hg hc with h | h | ⟨π, hπ, hsurj, hker⟩
    · exact hprism h
    · exact hno h
    · obtain ⟨P, _, _, _, oA, oA', oP, hT2, hsum, ⟨e⟩⟩ :=
        exists_isConnectedSum_of_sphereCircle_quotient hor hπ hsurj hker
      have hRP : IsRealProjectiveSpace (𝓡 3) (FinRealProjectiveSpace 3) :=
        ⟨FinRealProjectiveSpace.proj 3, FinRealProjectiveSpace.isLocalDiffeomorph_proj,
          FinRealProjectiveSpace.surjective_proj 3, fun _ _ =>
            FinRealProjectiveSpace.proj_eq_proj_iff⟩
      exact (hprojSum _ _ P oA oA' oP hRP hRP hsum).false e
  · rcases hkind with ⟨ho, hg, hc, h2⟩ | ⟨ho, hg, hc, h2⟩ | ⟨ho, hg, hc⟩ | ⟨ho, hg, hc⟩
    · exact hhalfTurn (hS.isHalfTurnManifold_of_sphere hI ho hg hc h2 he)
    · exact hhw (hS.isHantzscheWendt hI ho hg hc h2 he)
    · exact hhalfTurn (hS.isHalfTurnManifold_of_klein ho hg hc he)
    · obtain ⟨e⟩ := hS.nonempty_homeomorph_threeTorus ho hg hc he
      exact htorus.false e

end Manifold3.SeifertFibration
