/-
Collars in a given neighbourhood of their bottom.
-/
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Collars in a neighbourhood of the bottom

A collar over a compact bottom can be made so short that it lies in a given neighbourhood of the
bottom.

## Main results

* `Manifold.exists_shortCollar`: the short collar.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  [CompactSpace P] {c : EuclideanHalfSpace 1 × P → W} {U : Set W}

/-- **A short collar** with the same bottom in a given open subset which contains the bottom. -/
theorem exists_shortCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c)
    (hU : IsOpen U) (h0 : ∀ z, c (halfLineMk 0, z) ∈ U) :
    ∃ c' : EuclideanHalfSpace 1 × P → W, IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c' ∧
      Injective c' ∧ (∀ z, c' (halfLineMk 0, z) = c (halfLineMk 0, z)) ∧ (∀ p, c' p ∈ U) ∧
      ∀ p, ∃ t, c' p = c (t, p.2) := by
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton
    (x := (halfLineMk 0 : EuclideanHalfSpace 1))) (isCompact_univ (X := P))
    (hU.preimage hc.contMDiff.continuous) fun p hp => by
      have h : p = (halfLineMk 0, p.2) := Prod.ext hp.1 rfl
      rw [mem_preimage, h]
      exact h0 p.2
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hu0 rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  refine ⟨c ∘ Prod.map (halfLineMap κ) id, fun p => IsLocalDiffeomorphAt.comp _ _
    (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
      (Diffeomorph.refl J P ∞).isLocalDiffeomorph) p) (hc _),
    hi.comp (injective_prodMap_halfLineMap hκmono hκ0), fun z => ?_, fun p => huv ⟨hεu _ ?_,
      hv (mem_univ _)⟩, fun p => ⟨_, rfl⟩⟩
  · refine congrArg c (prodMap_halfLineMap_of_eq ?_)
    change κ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
    rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0]
  · change halfLineCoord (halfLineMap κ p.1) < ε
    rw [halfLineCoord_map (hκ0 ▸ hκmono.monotone (halfLineCoord_nonneg _))]
    exact hκlt _

end Manifold
