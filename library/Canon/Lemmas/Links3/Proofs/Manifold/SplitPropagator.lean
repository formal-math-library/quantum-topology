import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Correction
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Split

/-!
# Split propagators

A split propagator is an official propagator that is given as a sum `S + β`: the form `S` is, near
the diagonal and the lines at infinity, the solid angle of a direction map, and `β` is smooth.

## Main results

* `Published3.Links.splitPropagator_iff`
-/

open scoped Manifold ContDiff

namespace Published3.Links

open _root_.Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M}
  {r : ℝ} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {G : M × M → EuclideanSpace ℝ (Fin 3)} {N : Set (M × M)}

/-- **Split propagators.**  A splitting `S`, `β` with the direction map `G` near the set `N` of the
diagonal and the lines at infinity is a split propagator exactly when `S + β` is an official
propagator with this direction decomposition and `S`, `β` and `G` change sign with the exchange of
the two points. -/
theorem splitPropagator_iff : SplitPropagator o e r τ S β G N ↔
    IsPropagator o e r τ (S + β) ∧ IsDirectionDecomposition e r τ (S + β) G β N ∧
      (∀ p : M × M, G p.swap = -G p) ∧
      pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap S = -S ∧
      pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap β = -β := by
  refine ⟨fun h => ⟨h.isPropagator, h.decomposition, h.apply_swap, h.swap_singular, h.swap_smooth⟩,
    fun ⟨hη, hd, hG, hS, hβ⟩ => ?_⟩
  have hβs := hd.smooth.isSmoothFormOn (finitePairs e)
  have hSs : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (finitePairs e) S := by
    simpa using hη.isSmoothFormOn.sub hβs
  refine ⟨hη.1, hd, hG, hSs, hS, hβ, fun p hp => ?_⟩
  have h := hη.2.2.1 p hp.1 hp.2.1 hp.2.2
  rw [hSs.extDeriv_add hβs hp] at h
  exact eq_neg_of_add_eq_zero_right h

end Published3.Links
