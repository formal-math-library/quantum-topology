/-
Every pointed Heegaard diagram has a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugOfSkeleton
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsSkeleton

/-!
# The plug of a Heegaard diagram exists

The manifold of a Heegaard diagram with one basepoint is a three-sphere in which the plug of the
diagram is put in the place of a flow box. The lines that end at the saddles are trajectories of a
field that belongs to the diagram.

## Main result

* `SeibergWitten.HeegaardPlug.exists_plug`
-/

open Complex HeegaardFloer Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}

/-- **The plug of a Heegaard diagram.** -/
theorem exists_plug [T2Space M] [CompactSpace M] [ConnectedSpace M] [RiemannSurface S]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {a b : Fin (g + 1 - 1) → Circle → S} {z : S}
    {ι : S → M} (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι) {c : OpenPartialHomeomorph S ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} (hμ : IsAreaPrimitive a b c μ)
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {β : OpenPartialHomeomorph (ℂ × ℝ) X} (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : cylinder 1 0 3 ⊆ β.source) :
    ∃ (P : Plug o ι a b c μ β) (L : Skeleton o ι a b) (w : (x : M) → TangentSpace (𝓡 3) x),
      P.IsOver L ∧ L.IsField w ∧
        IsGeneratorSpinClass.IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w := by
  have hK : IsClosed (c.symm '' closedBall 0 2) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hct)).isClosed
  obtain ⟨L, hLa, hLb, w, hw, hw'⟩ := exists_skeleton hD hK hca hcb
  obtain ⟨P, hP⟩ := L.exists_plug hD hc hct hLa hLb hμ hX hβ hβs
  exact ⟨P, L, w, hP, hw, hw'⟩

end SeibergWitten.HeegaardPlug
