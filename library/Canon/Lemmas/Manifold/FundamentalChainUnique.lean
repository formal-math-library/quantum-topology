/-
Uniqueness of the locally finite fundamental chains of a manifold with boundary.
-/
import Canon.Lemmas.Manifold.LocallyFiniteFundamental
import Canon.Lemmas.Manifold.OpenBoundaryCollar
import Canon.Lemmas.Manifold.ProperCollarTwist

/-!
# Uniqueness of fundamental chains

Two locally finite fundamental chains of an oriented manifold with boundary, compact or not, differ
by the boundary of a locally finite chain and a chain in the boundary of the manifold.

Their difference is trivial at every interior point, so that it lies in a collar of the boundary up
to the boundary of a chain.  A proper homotopy carries the collar into the boundary.

## Main results

* `Manifold.IsFundamentalChain.exists_sub_boundary_mem`: the uniqueness.
-/

open AlgebraicTopology Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace AlgebraicTopology

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- A chain which a proper homotopy of the identity carries into `B` up to a boundary lies in `B` up
to a boundary, if its boundary stays in `B`. -/
theorem exists_sub_locallyFiniteBoundary_mem_of_homotopy {H : C(unitInterval × X, X)}
    (hH : IsProperMap H) (h0 : ∀ x, H (0, x) = x) {U B : Set X} (hB : ∀ t, ∀ x ∈ B, H (t, x) ∈ B)
    (h1 : ∀ x ∈ U, H (1, x) ∈ B) {c : locallyFiniteChains X (k + 1)}
    (hc : locallyFiniteBoundary k c ∈ locallyFiniteChainsIn B k) {D : locallyFiniteChains X (k + 2)}
    (hD : c - locallyFiniteBoundary (k + 1) D ∈ locallyFiniteChainsIn U (k + 1)) :
    ∃ D' : locallyFiniteChains X (k + 2),
      c - locallyFiniteBoundary (k + 1) D' ∈ locallyFiniteChainsIn B (k + 1) := by
  have h := locallyFiniteBoundary_prism k hH c
  rw [locallyFinitePush_eq_self (isProperMap_homotopySlice hH 0) h0] at h
  have hp := congrArg (locallyFinitePush (k + 1) (isProperMap_homotopySlice hH 1))
    (sub_add_cancel c (locallyFiniteBoundary (k + 1) D))
  rw [map_add, ← locallyFiniteBoundary_push] at hp
  refine ⟨locallyFinitePush (k + 2) (isProperMap_homotopySlice hH 1) D -
    locallyFinitePrism (k + 1) hH c, ?_⟩
  have hc' : c = locallyFinitePush (k + 1) (isProperMap_homotopySlice hH 1) c -
      (locallyFiniteBoundary (k + 1) (locallyFinitePrism (k + 1) hH c) +
        locallyFinitePrism k hH (locallyFiniteBoundary k c)) := by
    rw [h]
    abel
  have key : c - locallyFiniteBoundary (k + 1) (locallyFinitePush (k + 2)
      (isProperMap_homotopySlice hH 1) D - locallyFinitePrism (k + 1) hH c) =
      locallyFinitePush (k + 1) (isProperMap_homotopySlice hH 1)
        (c - locallyFiniteBoundary (k + 1) D) -
          locallyFinitePrism k hH (locallyFiniteBoundary k c) := by
    rw [map_sub]
    nth_rewrite 1 [hc']
    rw [← hp]
    abel
  rw [key]
  exact sub_mem (locallyFinitePush_mem _ (fun x hx => h1 x hx) hD) (locallyFinitePrism_mem hH hB hc)

end AlgebraicTopology

namespace Manifold

variable {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
  [IsManifold (𝓡∂ (d + 1)) ∞ W]

/-- **The locally finite fundamental chains of a manifold with boundary are unique**, compact or
not, up to the boundary of a locally finite chain and a chain in the boundary of the manifold. -/
theorem IsFundamentalChain.exists_sub_boundary_mem [T2Space W] [SigmaCompactSpace W]
    {o : Orientation (𝓡∂ (d + 1)) W} {m : W → ℤ} {c c' : locallyFiniteChains W (d + 1)}
    (hc : IsFundamentalChain o m c) (hc' : IsFundamentalChain o m c') :
    ∃ D : locallyFiniteChains W (d + 2), c' - c - locallyFiniteBoundary (d + 1) D ∈
      locallyFiniteChainsIn ((𝓡∂ (d + 1)).boundary W) (d + 1) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (d + 1))
  obtain ⟨κ, -, hκ, hκ0, hκc⟩ := exists_closedCollar_boundary (W := W) (m := d)
  have hU : IsOpen (κ '' {q | halfLineCoord q.1 < 1}) :=
    hκ.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hi : ∀ x ∉ κ '' {q | halfLineCoord q.1 < 1}, (𝓡∂ (d + 1)).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ (d + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h =>
      hx ⟨(halfLineMk 0, ⟨x, h⟩), by
        change halfLineCoord (halfLineMk 0) < 1
        rw [halfLineCoord_mk_of_nonneg le_rfl]
        exact one_pos, hκ0 ⟨x, h⟩⟩
  have hb : locallyFiniteBoundary d (c' - c) ∈
      locallyFiniteChainsIn ((𝓡∂ (d + 1)).boundary W) d := by
    rw [map_sub]
    exact sub_mem hc'.1 hc.1
  obtain ⟨D, hD⟩ := exists_sub_locallyFiniteBoundary_mem hU (fun K hK hKU =>
    isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ (d + 1)) hn hK fun x hx =>
      hi x (disjoint_left.1 hKU hx)) (c := c' - c) (fun s hs t => by_contra fun h =>
        ((𝓡∂ (d + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hi _ h) (hb s hs t))
    fun x hx => hc.homologousAt_sub hn hc' (hi x hx)
  have hG := isProperMap_collarTwist (T := unitInterval) hκ hκc
    (φ := fun τ => collapseProfile τ) (R := 2) (continuous_collapseProfile.comp
      (continuous_subtype_val.prodMap continuous_id)) fun τ t ht => collapseProfile_of_two_le τ ht
  refine exists_sub_locallyFiniteBoundary_mem_of_homotopy (H := ⟨_, hG.continuous⟩) hG (fun x => ?_)
    (fun t x hx => ?_) ?_ hb hD
  · change collarTwist κ (collapseProfile ((0 : unitInterval) : ℝ)) x = x
    rw [Icc.coe_zero, collarTwist_congr hκ.injective (ψ := id) fun t _ => collapseProfile_zero t,
      collarTwist_id hκ.injective, id]
  · change collarTwist κ (collapseProfile t) x ∈ _
    have h := collarTwist_apply hκ.injective (collapseProfile t) (halfLineMk 0, ⟨x, hx⟩)
    rw [hκ0, halfLineMap_eq_self (by
      rw [halfLineCoord_mk_of_nonneg le_rfl, collapseProfile_apply_zero]), hκ0] at h
    exact h ▸ hx
  · rintro _ ⟨q, hq, rfl⟩
    change collarTwist κ (collapseProfile ((1 : unitInterval) : ℝ)) (κ q) ∈ _
    rw [Icc.coe_one, collarTwist_apply hκ.injective, halfLineMap,
      collapseProfile_one_of_le (le_of_lt hq), hκ0]
    exact q.2.2

end Manifold
