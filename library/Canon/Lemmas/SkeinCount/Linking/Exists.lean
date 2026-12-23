/-
The boundary of a transverse curve has an intersection number with a film.
-/
import Canon.Lemmas.Manifold.LoopTransverse
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.SkeinCount.Linking.Crossing
import Canon.Lemmas.SkeinCount.Linking.Unique

/-!
# The number `∂u · σ` exists

The boundary of a transverse curve can be made transverse to a film by a small motion, which stays
off the curve `γ`.

## Main result

* `SkeinsOnBranes.BraneFamily.Film.exists_isBoundaryNumber`: the existence of the number.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily.Film

variable {B : BraneFamily σ IM M} {φ : B.Film} {s : P} {u : NodalMap E X}

/-- **The boundary of a transverse curve has an intersection number with a film.** -/
theorem exists_isBoundaryNumber [T2Space X] [T2Space M] [IM.Boundaryless]
    (hu : B.IsTransverse s u) : ∃ N, φ.IsBoundaryNumber s u N := by
  obtain ⟨n, c, hc⟩ := exists_isBoundaryLoops u.orientation u.orientation_eq
  obtain ⟨hmaps, hbd, -⟩ := hu
  choose ℓ hℓ using fun k θ => hmaps ((hc.1 k).2 θ).2.1
  have hℓs (k) : ContMDiff 𝓘(ℝ, ℝ) IM ∞ (ℓ k) := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u.toFun ∘ c k) := u.contMDiff_toFun.comp (hc.1 k).1
    have he : B.map s ∘ ℓ k = u.toFun ∘ c k := funext (hℓ k)
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian s).1.contMDiff
      (B.isLagrangian s).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian s).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  have hper (k θ) : ℓ k (θ + 1) = ℓ k θ := B.injective_map s (by
    rw [hℓ, hℓ, ((hc.1 k).2 θ).1])
  choose H hH hH0 hHU hHt using fun k => Manifold.exists_homotopy_transverse_loop (g := φ.toFun s)
    φ.orientation B.orientation (by rw [B.finrank_eq_three]) (hℓs k) (hper k)
    (φ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id))
    (isProperMap_slice φ.isProperMap_toFun s) (B.isOpen_off_crossing s) (fun θ => by
      obtain ⟨-, h⟩ := hbd _ ((hc.1 k).2 θ).2.1
      refine ⟨fun h0 => ?_, (h _ (hℓ k θ)).2⟩
      refine (h _ (hℓ k θ)).1.ne_zero 1 ?_
      exact (congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) (ℓ k θ)) h0).trans (map_zero _))
    (fun b hb h => by
      obtain ⟨e, he⟩ := φ.exists_boundary_equiv s
      have h1 := (e ⟨b, hb⟩).2
      refine h.2 (e ⟨b, hb⟩).1.1 ?_
      rw [← show _ = φ.toFun s b from (he ⟨b, hb⟩).1]
      exact h1)
  exact ⟨_, n, c, H, hc.1, hc.2, fun k => ⟨hH k, hHt k, fun θ => ⟨by rw [hH0, hℓ], fun t =>
    ⟨(hHU k t θ).1, fun _ => (hHU k t θ).2.2⟩⟩⟩, rfl⟩

end BraneFamily.Film

end SkeinsOnBranes
