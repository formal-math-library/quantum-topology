import Canon.Lemmas.Manifold3.CutAlongUnique
import Canon.Manifold3.CutAlong
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BandFamily

/-!
# Three-manifolds cut along bands

The proofs on torus decompositions cut a manifold along a collar by `cutSet`, and along a family
of bands about tori by `BandFamily.cut`.  Both are the official cutting `Manifold3.IsCutAlong`: the
first along the surface with the given collar, the second along the union of the tori.

## Main results

* `Published3.Links.isCutAlong_iff_exists_cutSet`, `isCutAlong_cutSet`: cutting along a collar.
* `Published3.Links.isCutAlong_cut`, `nonempty_homeomorph_cut`: cutting along a family of bands.
-/

open Set Topology NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

namespace Published3.Links

/-- **Cutting along a collar.**  The subset `X` is the space cut along `S` exactly when it is left
by some collar of `S`, an open embedding of `S × ℝ` whose closed middle band is closed. -/
theorem isCutAlong_iff_exists_cutSet {M : Type*} [TopologicalSpace M] {S X : Set M} :
    Manifold3.IsCutAlong S X ↔ ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, 0) = x) ∧
      IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧ X = cutSet c :=
  Iff.rfl

/-- **Cutting along a collar.**  In a Hausdorff space every collar of a compact set `S` leaves the
space cut along `S`. -/
theorem isCutAlong_cutSet {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
    (hS : IsCompact S) {c : S × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) :
    Manifold3.IsCutAlong S (cutSet c) := by
  have := isCompact_iff_compactSpace.1 hS
  refine ⟨c, hc, h0, ?_, rfl⟩
  have h : {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext p; simp
  rw [h]
  exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Cutting along a family of bands.**  What is left off the open bands about the tori of a family
is the manifold cut along the union of the tori. -/
theorem isCutAlong_cut (S : BandFamily M) : Manifold3.IsCutAlong (⋃₀ S.tori) S.cut := by
  obtain ⟨c, hc, h0, -, h, -, -⟩ := S.exists_collar
  exact h ▸ isCutAlong_cutSet S.isCompact_union hc h0

/-- **Cutting along a family of bands.**  In a compact manifold, every result of cutting along the
union of the tori is homeomorphic to what is left off the open bands. -/
theorem nonempty_homeomorph_cut [CompactSpace M] (S : BandFamily M) {X : Set M}
    (h : Manifold3.IsCutAlong (⋃₀ S.tori) X) : Nonempty (X ≃ₜ S.cut) := by
  obtain ⟨c, hc, -⟩ := S.exists_collar
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have := hc.locallyConnectedSpace
  have : LocallyConnectedSpace ↥(⋃₀ S.tori) :=
    (isOpenMap_fst.isQuotientMap continuous_fst
      fun x => ⟨(x, (0 : ℝ)), rfl⟩).isCoinducing.locallyConnectedSpace
  exact h.nonempty_homeomorph (isCutAlong_cut S)

end Published3.Links
