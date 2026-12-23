/-
Orientation-preserving isomorphisms of oriented simplicial complexes.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws

/-!
# Orientation-preserving isomorphisms of simplicial complexes

An isomorphism of oriented simplicial complexes preserves the orientations when it carries every
positive listing of an `n`-simplex to a positive listing.  For such a map this is the notion
`Geometry.SimplicialComplex.Orientation.IsPreservedBy`, which is defined for all PL homeomorphisms.

## Main results

* `Geometry.SimplicialComplex.Orientation.isPreservedBy_iff_toFun_eq`.
-/

noncomputable section

open Set Geometry

namespace Geometry.SimplicialComplex.Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F] {n : ℕ} {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ F}

/-- The signed volume of the listing of an `n`-simplex is its sign. -/
private theorem hasSignedVolume_toFun (ω : K.Orientation n) {u : Fin (n + 1) → E}
    (hu : K.IsOrderedFace u) : ω.HasSignedVolume u (ω.toFun u) :=
  ⟨u, 1, hu, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp,
    fun i => by simp [Matrix.one_apply], fun i => by simp [Matrix.one_apply], by simp⟩

/-- **Isomorphisms of oriented complexes.**  Let the PL homeomorphism `e` be simplicial in dimension
`n`: it is affine on the `n`-simplices of `K` and carries their listings to those of `L`.  Then it
preserves the orientations exactly when the listing `u` of an `n`-simplex and the listing `e ∘ u`
of its image have the same sign. -/
theorem isPreservedBy_iff_toFun_eq (ω : K.Orientation n) (ω' : L.Orientation n) (e : PLEquiv K L)
    (he : ∀ u : Fin (n + 1) → K.space,
      K.IsOrderedFace (fun i => (u i : E)) ↔ L.IsOrderedFace fun i => (e.toEquiv (u i) : F))
    (ha : ∀ u : Fin (n + 1) → K.space, K.IsOrderedFace (fun i => (u i : E)) →
      ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ x : K.space,
        (x : E) = ∑ i, w i • (u i : E) → (e.toEquiv x : F) = ∑ i, w i • (e.toEquiv (u i) : F)) :
    ω.IsPreservedBy ω' e ↔ ∀ u : Fin (n + 1) → K.space, K.IsOrderedFace (fun i => (u i : E)) →
      ω'.toFun (fun i => e.toEquiv (u i)) = ω.toFun fun i => u i := by
  constructor
  · intro h u hu
    have h1 := h.2 u _ _ (ha u hu) (hasSignedVolume_toFun ω hu)
      (hasSignedVolume_toFun ω' ((he u).1 hu))
    obtain h2 | h2 := ω.toFun_eq_one_or _ hu <;>
    obtain h3 | h3 := ω'.toFun_eq_one_or _ ((he u).1 hu) <;>
    rw [h2, h3] at h1 ⊢ <;> norm_num at h1
  · intro h
    refine ⟨fun x => ⟨?_, ?_⟩, fun p c c' hp hc hc' => ?_⟩
    · rintro ⟨u, hu, hx⟩
      obtain ⟨w, hw, hwx⟩ := exists_weights hx
      let v (i : Fin (n + 1)) : K.space :=
        ⟨u i, convexHull_subset_space' hu (subset_convexHull ℝ _ (mem_range_self i))⟩
      refine ⟨_, (he v).1 hu, ?_⟩
      rw [ha v hu w hw x hwx.symm]
      exact combination_mem (convex_convexHull ℝ _)
        (fun i => subset_convexHull ℝ _ (mem_range_self i)) hw
    · rintro ⟨u, hu, hx⟩
      obtain ⟨w, hw, hwx⟩ := exists_weights hx
      let v (i : Fin (n + 1)) : K.space := e.toEquiv.symm
        ⟨u i, convexHull_subset_space' hu (subset_convexHull ℝ _ (mem_range_self i))⟩
      have hv (i) : (e.toEquiv (v i) : F) = u i := by simp [v]
      have hv' : K.IsOrderedFace fun i => (v i : E) := (he v).2 (by simpa only [hv] using hu)
      have hy : ∑ i, w i • (v i : E) ∈ convexHull ℝ (range fun i => (v i : E)) :=
        combination_mem (convex_convexHull ℝ _)
          (fun i => subset_convexHull ℝ _ (mem_range_self i)) hw
      have hxy : x = ⟨_, convexHull_subset_space' hv' hy⟩ := by
        refine e.toEquiv.injective (Subtype.ext ?_)
        rw [ha v hv' w hw ⟨_, convexHull_subset_space' hv' hy⟩ rfl, ← hwx]
        simp only [hv]
      exact ⟨_, hv', hxy ▸ hy⟩
    · obtain ⟨u, M, hu, h0, h1, hpM, rfl⟩ := hc
      let v (i : Fin (n + 1)) : K.space :=
        ⟨u i, convexHull_subset_space' hu (subset_convexHull ℝ _ (mem_range_self i))⟩
      have h2 : ω'.HasSignedVolume (fun i => (e.toEquiv (p i) : F)) ((ω.toFun u : ℝ) * M.det) :=
        ⟨fun i => e.toEquiv (v i), M, (he v).1 hu, h0, h1,
          fun i => ha v hu (M i) ⟨h0 i, h1 i⟩ (p i) (hpM i), by rw [h v hu]⟩
      rw [hc'.unique h2]
      exact mul_self_nonneg _

end Geometry.SimplicialComplex.Orientation
