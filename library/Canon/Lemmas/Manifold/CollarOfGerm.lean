/-
A collar with a given germ.
-/
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# A collar with a given germ

A map of the half-open cylinder over a compact manifold `M` that embeds the bottom and is a local
diffeomorphism along it agrees near the bottom with an embedding of the whole cylinder.

## Main results

* `Manifold.exists_collar_eq_germ`: the collar with a given germ.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [CompactSpace M] {W : Type*} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- **A collar with a given germ.** -/
theorem exists_collar_eq_germ {c₀ : EuclideanHalfSpace 1 × M → W} (hc : Continuous c₀)
    (hi : Function.Injective fun x => c₀ (halfLineMk 0, x))
    (hl : ∀ x, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ (halfLineMk 0, x)) :
    ∃ c : EuclideanHalfSpace 1 × M → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Function.Injective c ∧
      ∃ δ > (0 : ℝ), ∀ q, halfLineCoord q.1 < δ → c q = c₀ q := by
  set S : Set (EuclideanHalfSpace 1 × M) := {halfLineMk 0} ×ˢ univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjS : InjOn c₀ S := fun p hp q hq h => by
    rw [hSeq p hp, hSeq q hq] at h ⊢
    rw [hi h]
  obtain ⟨T, hT, hinjT⟩ := hinjS.exists_mem_nhdsSet (isCompact_singleton.prod isCompact_univ)
    (fun p _ => hc.continuousAt) (fun p hp => by rw [hSeq p hp]; exact (hl p.2).exists_injOn)
  set O : Set (EuclideanHalfSpace 1 × M) :=
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ p}
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun p ⟨Φ, hx, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hOo.inter isOpen_interior) fun p hp =>
      ⟨by rw [hSeq p hp]; exact hl p.2, subset_interior_iff_mem_nhdsSet.2 hT hp⟩
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  set sq : EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M := Prod.map (halfLineMap κ) id
  have hsqmem : ∀ p, sq p ∈ O ∩ interior T := fun p => huv ⟨hεu _ (by
    change halfLineCoord (halfLineMap κ p.1) < ε
    rw [halfLineCoord_map (hκ0 ▸ hκmono.monotone (halfLineCoord_nonneg _))]
    exact hκlt _), hSv (mem_univ _)⟩
  refine ⟨c₀ ∘ sq, fun p => ?_, fun p q h => ?_, ε / 4, by positivity, fun q hq => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd
      hκ0).prodMap (Diffeomorph.refl (𝓡 m) M ∞).isLocalDiffeomorph) p) (hsqmem p).1
  · exact injective_prodMap_halfLineMap hκmono hκ0
      (hinjT (interior_subset (hsqmem p).2) (interior_subset (hsqmem q).2) h)
  · exact congrArg c₀ (prodMap_halfLineMap_of_eq (hκid _ hq.le))

end Manifold
