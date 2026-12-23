/-
An isotopy of balanced diagrams is a smooth isotopy of circles on one surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Sutured.Isotopy.Proofs.EssentialCircles
import Canon.Lemmas.Sutured.Isotopy.SurfaceIdentification
import Canon.Sutured.DiagramMove

/-!
# Isotopies of balanced diagrams on one surface

An isotopy of balanced diagrams is a continuous family of simple closed curves in the manifold.
Read on the surface of the new diagram it joins two families of smooth circles none of which is
null-homotopic, so a smooth isotopy through disjoint circles relates them.

## Main results

* `Sutured.BalancedDiagram.IsIsotopy.exists_smoothCircleIsotopy`: the identification of the
  surfaces with the two smooth isotopies.
-/

open scoped Manifold ContDiff
open Set Function Topology

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- A continuous isotopy in the manifold between families of circles of the surface, no circle of
the first null-homotopic there, gives a smooth isotopy on the surface. -/
theorem isSmoothCircleIsotopy_of_isCircleIsotopy (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ x, D'.inclusion (e x) = D.inclusion x) {n : ℕ} {c : Fin n → Circle → D.Surface}
    {c' : Fin n → Circle → D'.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hc' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hd' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hnull : ∀ i x, ¬ Surface.LoopHomotopic (FloerAnalysis.MOV.unitLoop (c i)) fun _ => x)
    (h : Manifold3.IsCircleIsotopy (range D.inclusion) ∅ (fun i => D.inclusion ∘ c i)
      fun i => D'.inclusion ∘ c' i) :
    FloerAnalysis.IsSmoothCircleIsotopy (∅ : Set D'.Surface) (fun i => e ∘ c i) c' := by
  refine FloerAnalysis.MOV.isSmoothCircleIsotopy_of_homotopy (fun i => (hc i).diffeomorph_comp e)
    (fun i j hij => ?_) hc' hd' (fun i x hx => hnull i (e.symm x) (by
      unfold FloerAnalysis.MOV.unitLoop at hx ⊢
      simpa [Function.comp_def] using hx.comp e.symm.continuous))
    fun i => ?_
  · change Disjoint (range (e ∘ c i)) (range (e ∘ c j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective e.injective (hd hij)
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hmem : ∀ p, ∃ x, D'.inclusion x = F i p := fun p => by
    obtain ⟨x, hx⟩ := (((ht p.1).1 i).2 ⟨p.2, rfl⟩).1
    exact ⟨e x, (he x).trans hx⟩
  choose G hG using hmem
  have hrange : ∀ t, D'.inclusion '' (range fun u => G (t, u)) = range fun u => F i (t, u) :=
    fun t => by
      rw [← range_comp]
      exact congrArg range (funext fun u => hG (t, u))
  refine ⟨G, D'.isEmbedding.continuous_iff.2 ((funext hG : D'.inclusion ∘ G = F i) ▸ hF i),
    fun u v huv => ((ht 0).1 i).1.injective ?_, fun u v huv => ((ht 1).1 i).1.injective ?_,
    ?_, ?_⟩
  · exact (hG (0, u)).symm.trans ((congrArg D'.inclusion huv).trans (hG (0, v)))
  · exact (hG (1, u)).symm.trans ((congrArg D'.inclusion huv).trans (hG (1, v)))
  · refine D'.isEmbedding.injective.image_injective ((hrange 0).trans ((h0 i).trans ?_))
    rw [← range_comp]
    exact congrArg range (funext fun u => (he (c i u)).symm)
  · exact D'.isEmbedding.injective.image_injective
      ((hrange 1).trans ((h1 i).trans (range_comp _ _)))

/-- **An isotopy of balanced diagrams, read on one surface.**  The surfaces are identified over
the manifold by a diffeomorphism which preserves orientation, and each family of circles is
carried by it to a family related to the new one by a smooth isotopy through disjoint circles. -/
theorem IsIsotopy.exists_smoothCircleIsotopy (h : IsIsotopy D D') :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      FloerAnalysis.IsOrientationPreservingOn e univ ∧
        (∀ x, D'.inclusion (e x) = D.inclusion x) ∧
        FloerAnalysis.IsSmoothCircleIsotopy (∅ : Set D'.Surface) (fun i => e ∘ D.lower i)
          D'.lower ∧
        FloerAnalysis.IsSmoothCircleIsotopy (∅ : Set D'.Surface) (fun i => e ∘ D.upper i)
          D'.upper := by
  obtain ⟨hn, hr, hl, hu⟩ := h
  obtain ⟨e, hor, he⟩ := exists_diffeomorph_of_range_eq D D' hr
  have hcast : ∀ {m : ℕ} (hm : m = D.size) (c : Fin m → Circle → D'.Surface)
      (a : Fin D.size → Circle → D'.Surface),
      FloerAnalysis.IsSmoothCircleIsotopy (∅ : Set D'.Surface) a (fun i => c (Fin.cast hm.symm i)) →
        FloerAnalysis.IsSmoothCircleIsotopy (∅ : Set D'.Surface) a c := by
    rintro m rfl c a hc
    exact hc
  refine ⟨e, hor, he, hcast hn _ _ ?_, hcast hn _ _ ?_⟩
  · exact isSmoothCircleIsotopy_of_isCircleIsotopy e he D.lower_isSmoothEmbedding
      D.lower_pairwise_disjoint (fun i => D'.lower_isSmoothEmbedding _)
      (fun i j hij => D'.lower_pairwise_disjoint fun hc => hij (Fin.cast_injective _ hc))
      D.not_loopHomotopic_lower hl
  · exact isSmoothCircleIsotopy_of_isCircleIsotopy e he D.upper_isSmoothEmbedding
      D.upper_pairwise_disjoint (fun i => D'.upper_isSmoothEmbedding _)
      (fun i j hij => D'.upper_pairwise_disjoint fun hc => hij (Fin.cast_injective _ hc))
      D.not_loopHomotopic_upper hu

end Sutured.BalancedDiagram
