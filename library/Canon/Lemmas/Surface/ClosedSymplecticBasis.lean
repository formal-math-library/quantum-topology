/-
Closed oriented surfaces have symplectic bases.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Capping
import Canon.Lemmas.StableMappingClass.BoundingPair.CapHomology
import Canon.Lemmas.StableMappingClass.Capping.DiscFilling
import Canon.Lemmas.StableMappingClass.Gluing.CappingDiffeo
import Canon.Lemmas.Surface.BorderedSymplecticBasis

/-!
# Symplectic bases of closed surfaces

A closed oriented surface arises from a surface with one boundary circle by gluing a disc.  The
inclusion is an isomorphism on first homology, and it carries symplectic bases to symplectic bases.

## Main results

* `Surface.IsOfType.exists_isSymplecticBasis_of_closed`: a symplectic basis exists.
-/

open AlgebraicTopology CategoryTheory Function Metric Set StableMappingClass Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- **A symplectic basis exists** on a closed oriented surface of genus `g`. -/
theorem IsOfType.exists_isSymplecticBasis_of_closed {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (hS : IsOfType S g 0 0) (o : Manifold.Orientation (𝓡 2) S) :
    ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), IsSymplecticBasis o b := by
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  -- the standard surface is a surface `B` with one boundary circle filled by a disc
  obtain ⟨B, _, _, _, oB, X, _, _, _, oX, Φ, Ψ, hB, -, -, he₀⟩ := exists_discFilling_standard g
  have := hB.t2Space
  have := hB.compactSpace
  have := hB.pathConnectedSpace
  have h₀ := (Hyperelliptic.standardClosedOriented g).isOfType
  have := h₀.t2Space
  have := h₀.compactSpace
  have := h₀.connectedSpace
  -- so is the given one
  obtain ⟨e, he⟩ := exists_isGluingOn_disc oB o hB hS
  obtain ⟨h, k, -, -, -, hk⟩ := exists_diffeomorph_comp_eq_of_isGluingOn he₀ he
  let D : EuclideanSpace ℝ (Fin 2) → S := fun v => h (Ψ (Φ.disc v))
  have hDc : Continuous D := h.continuous.comp (Ψ.continuous.comp Φ.contMDiff_disc.continuous)
  have hDi : Injective D := h.injective.comp (Ψ.injective.comp Φ.injective_disc)
  have hD : IsOpenEmbedding D := .of_continuous_injective_isOpenMap hDc hDi
    (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id injective_id
      (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩) hDc hDi)
  have hr : range e = (D '' ball 0 1)ᶜ := by
    have hD' : D '' ball 0 1 = h '' (Ψ '' (Φ.disc '' ball 0 1)) := by
      rw [image_image, image_image]
    rw [hD', ← image_compl_eq h.bijective, ← image_compl_eq (EquivLike.bijective Ψ), ← Φ.range_map,
      ← (k : B ≃ₜ B).surjective.range_comp e, ← range_comp, ← range_comp]
    exact congrArg range (funext fun p => (hk p).symm)
  obtain ⟨x, hx, -⟩ := he.2.2.2.2.1
  obtain ⟨b, hb⟩ := hB.exists_isSymplecticBasis oB hx
  let ι : C(B, S) := ⟨e, he.isClosedEmbedding.continuous⟩
  exact ⟨_, FurtherNotions.PantsBundle.isSymplecticBasis_map_of_bijective he hb
    ⟨injective_map_of_compl_disc hB hS D hD ι he.isClosedEmbedding.isEmbedding hr,
      surjective_map_of_compl_disc D hD ι he.isClosedEmbedding.isEmbedding hr⟩⟩

end Surface
