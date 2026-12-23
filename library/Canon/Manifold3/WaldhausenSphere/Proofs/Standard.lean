/-
Standard Heegaard splittings of the three-sphere: proof.
-/
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.WaldhausenSphere.Statements

/-!
# Standard Heegaard splittings of the three-sphere: proof

* `Manifold3.exists_isStandardHeegaardSplitting_proved`: the hemispheres are a splitting of genus
  zero, and every stabilisation raises the genus by one.
-/

open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3

/-- The closed hemispheres of the three-sphere split it with genus zero, every splitting can be
stabilised, and stabilising raises the genus by one.

Route: the hemispheres are `Manifold3.isSmoothHeegaardSplitting_hemispheres`; a chart for a
stabilisation comes from a bicollar (`Bridge.exists_isStabilisation`). That a stabilisation has the
next genus is `Bridge.isSmoothHeegaardSplitting_of_isStabilisation`. Departure: usually one side is
seen to gain a handle and the other to lose a trivial one; here the tube with its corners rounded is
carried by an isotopy to a birth of two critical points in the middle surface of a Morse function
(`Bridge.Stable.exists_node_of_isStabilisation`), and the sides of a middle surface are
handlebodies (`Bridge.isSmoothHeegaardSplitting_node`). The iteration is an induction on the genus;
a tube on the second piece is one on the first after exchanging the pieces, and a diffeomorphism
carries the splitting of genus zero along. -/
theorem exists_isStandardHeegaardSplitting_proved :
    (IsSmoothHeegaardSplitting 0
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
        {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∧
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} ∩ {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} =
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}) ∧
    ((∀ (h : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsSmoothHeegaardSplitting h H₁ H₂ →
        (∃ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂) ∧
          ∀ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂ →
            IsSmoothHeegaardSplitting (h + 1) K₁ K₂ ∧
              Surface.IsOfType ↥(K₁ ∩ K₂) (h + 1) 0 0) ∧
      ∀ g : ℕ, (∃ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂) ∧
        ∀ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂ →
          IsSmoothHeegaardSplitting g H₁ H₂ ∧ Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 ∧
            IsStandardHeegaardSplitting g H₁ H₂) ∧
    ∀ g : ℕ, (∃ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂) ∧
      ∀ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂ →
        IsSmoothHeegaardSplitting g H₁ H₂ ∧ Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    Manifold.fact_finrank_euclideanSpace_succ 3
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have base : IsSmoothHeegaardSplitting 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
      {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} := by
    simpa [EuclideanSpace.inner_single_right] using
      isSmoothHeegaardSplitting_hemispheres ⟨EuclideanSpace.single 3 1, by simp⟩
  have step : ∀ (h : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsSmoothHeegaardSplitting h H₁ H₂ →
        (∃ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂) ∧
          ∀ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂ →
            IsSmoothHeegaardSplitting (h + 1) K₁ K₂ ∧
              Surface.IsOfType ↥(K₁ ∩ K₂) (h + 1) 0 0 := fun h H₁ H₂ hH =>
    ⟨Bridge.exists_isStabilisation hH, fun K₁ K₂ hK =>
      have hK' := Bridge.isSmoothHeegaardSplitting_of_isStabilisation
        (Manifold.sphereOrientation 3) hH hK
      ⟨hK', hK'.isHeegaardSplitting.isOfType_inter⟩⟩
  have main : ∀ g : ℕ, (∃ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂) ∧
      ∀ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂ → IsSmoothHeegaardSplitting g H₁ H₂ := by
    intro g
    induction g with
    | zero =>
      refine ⟨⟨_, _, Diffeomorph.refl (𝓡 3) _ ∞, rfl, rfl⟩, fun H₁ H₂ hH => ?_⟩
      obtain ⟨e, rfl, rfl⟩ := hH
      exact base.image e
    | succ g ih =>
      obtain ⟨H₁, H₂, hst⟩ := ih.1
      obtain ⟨K₁, K₂, hK⟩ := (step g H₁ H₂ (ih.2 _ _ hst)).1
      refine ⟨⟨K₁, K₂, H₁, H₂, hst, Or.inl hK⟩, fun K₁ K₂ hKst => ?_⟩
      obtain ⟨H₁, H₂, hH, hK | hK⟩ := hKst
      · exact ((step g H₁ H₂ (ih.2 _ _ hH)).2 _ _ hK).1
      · exact ((step g H₂ H₁ (ih.2 _ _ hH).symm).2 _ _ hK).1.symm
  have narrow : ∀ g : ℕ, (∃ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂) ∧
      ∀ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂ →
        IsStandardHeegaardSplitting g H₁ H₂ := by
    intro g
    induction g with
    | zero =>
      refine ⟨⟨_, _, rfl, rfl⟩, fun H₁ H₂ hH => ?_⟩
      obtain ⟨rfl, rfl⟩ := hH
      exact ⟨Diffeomorph.refl (𝓡 3) _ ∞, image_id _, image_id _⟩
    | succ g ih =>
      obtain ⟨H₁, H₂, hst⟩ := ih.1
      obtain ⟨K₁, K₂, hK⟩ := (step g H₁ H₂ ((main g).2 _ _ (ih.2 _ _ hst))).1
      refine ⟨⟨K₁, K₂, H₁, H₂, hst, hK⟩, fun K₁ K₂ hKst => ?_⟩
      obtain ⟨H₁, H₂, hH, hs⟩ := hKst
      exact ⟨H₁, H₂, ih.2 _ _ hH, Or.inl hs⟩
  have final : ∀ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsStandardHeegaardSplitting g H₁ H₂ →
        IsSmoothHeegaardSplitting g H₁ H₂ ∧ Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 :=
    fun g H₁ H₂ hH =>
      ⟨(main g).2 _ _ hH, ((main g).2 _ _ hH).isHeegaardSplitting.isOfType_inter⟩
  refine ⟨⟨base, Set.ext fun x => ?_⟩, ⟨step, fun g => ⟨(narrow g).1, fun H₁ H₂ hH => ?_⟩⟩,
    fun g => ⟨(main g).1, final g⟩⟩
  · simp [le_antisymm_iff, and_comm]
  · have hst := (narrow g).2 _ _ hH
    exact ⟨(final g _ _ hst).1, (final g _ _ hst).2, hst⟩

end Manifold3

end
