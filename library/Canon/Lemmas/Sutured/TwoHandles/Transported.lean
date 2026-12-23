/-
Balanced diagrams on a surface, carried along diffeomorphisms of sutured manifolds.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PushforwardBetween
import Canon.Lemmas.Sutured.TwoHandles.Basic

/-!
# Diagrams on a surface, carried along diffeomorphisms

If a balanced diagram is on the surface `S` with the circles `α i` and `β j`, then so is its image
under a diffeomorphism of sutured manifolds.

## Main results

* `Sutured.BalancedDiagram.IsOn.transported`
-/

open Function Set Topology
open scoped ContDiff Manifold

namespace Sutured.BalancedDiagram.IsOn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}

/-- The diagram carried along a diffeomorphism of sutured manifolds is on the same surface with the
same circles. -/
theorem transported {D : BalancedDiagram γ} {e : S → M} (h : D.IsOn oS α β e)
    (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (ho : o.Preserves o' φ) (hP : φ '' γ.rPlus = γ'.rPlus) (hM : φ '' γ.rMinus = γ'.rMinus)
    (hA : φ '' γ.annuli = γ'.annuli) (hT' : γ'.tori = ∅)
    {π : Fin γ.numAnnuli → Fin γ'.numAnnuli} (hπ : Surjective π)
    {ρ : Fin γ.numAnnuli → Circle → Circle} (hρ : ∀ i, Surjective (ρ i))
    (hstd : ∀ i z t, |t| ≤ 5 / 4 → φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t)) :
    (D.transported φ ho hP hM hA hT' hπ hρ hstd).IsOn oS α β (φ ∘ e) where
  isEmbedding := φ.toHomeomorph.isEmbedding.comp h.isEmbedding
  range_eq := by
    rw [range_comp, h.range_eq]
    exact (φ.toHomeomorph.image_closure _).trans (congrArg closure (range_comp _ _).symm)
  mem_boundary_iff x := (Sutured.mem_boundary_iff φ).trans (h.mem_boundary_iff x)
  contMDiffAt x hx := φ.contMDiff.contMDiffAt.comp x (h.contMDiffAt x hx)
  positive x hx := by
    obtain ⟨b, hb, hp⟩ := h.positive x hx
    refine ⟨b, hb, (congrArg (IsPositiveFrame o' (φ (e x))) (funext fun i => ?_)).mp
      (hp.map_mfderiv (ho _))⟩
    rw [mfderiv_comp x (φ.mdifferentiable (by simp) _)
      ((h.contMDiffAt x hx).mdifferentiableAt (by simp))]
    fin_cases i
    exacts [(Manifold.pushField_apply (EquivLike.injective φ) D.field _).symm, rfl, rfl]
  lower := by
    have := congrArg (image (image φ)) h.lower
    rw [← range_comp, ← range_comp] at this
    simp only [comp_def, ← image_comp] at this
    exact this
  upper := by
    have := congrArg (image (image φ)) h.upper
    rw [← range_comp, ← range_comp] at this
    simp only [comp_def, ← image_comp] at this
    exact this

end Sutured.BalancedDiagram.IsOn
