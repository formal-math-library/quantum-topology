/-
A torus decomposition qualifies every cut manifold along its tori.
-/
import Canon.Manifold3.TorusDecomposition
import Canon.Lemmas.Manifold3.CutAlongUnique
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The pieces of a torus decomposition do not depend on the cut

A torus decomposition asks one manifold cut along its tori to have Seifert fibred or atoroidal
components.  In a compact Hausdorff manifold all cut manifolds along the tori are homeomorphic
(`Manifold3.IsCutAlong.nonempty_homeomorph`), so every one of them has such components.

## Main results

* `Manifold3.IsAtoroidal.of_homeomorph`: being atoroidal is invariant under homeomorphisms.
* `Manifold3.IsTorusDecomposition.pieces`: every cut manifold qualifies.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- Being atoroidal is invariant under homeomorphisms. -/
theorem IsAtoroidal.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsAtoroidal X) (e : X ≃ₜ Y) : IsAtoroidal Y := by
  intro f hf
  obtain ⟨g, hfg, hg⟩ := h ((e.symm : C(Y, X)).comp f) fun p => by
    have := (FundamentalGroup.map_injective_of_leftInverse (e.symm : C(Y, X)) (e : C(X, Y))
      (fun y => e.apply_symm_apply y) (f p)).comp (hf p)
    intro a b hab
    induction a using Quotient.inductionOn with
    | _ q =>
      induction b using Quotient.inductionOn with
      | _ q' => exact this hab
  refine ⟨(e : C(X, Y)).comp g, ?_, fun p => ?_⟩
  · have := (ContinuousMap.Homotopic.refl (e : C(X, Y))).comp hfg
    have he : (e : C(X, Y)).comp ((e.symm : C(Y, X)).comp f) = f := by ext p; simp
    rwa [he] at this
  · rw [← TopManifold.image_boundary (n := 3) e]
    exact ⟨g p, hg p, rfl⟩

/-- A homeomorphism of subsets carries the component at a point to the component at its image. -/
theorem nonempty_homeomorph_connectedComponentIn {M : Type*} [TopologicalSpace M] {X X' : Set M}
    (e : X ≃ₜ X') (x : X) :
    Nonempty (↥(connectedComponentIn X x) ≃ₜ ↥(connectedComponentIn X' (e x))) := by
  have himg : e '' connectedComponent x = connectedComponent (e x) := by
    refine (e.continuous.image_connectedComponent_subset x).antisymm fun y hy => ?_
    have := e.symm.continuous.image_connectedComponent_subset (e x) ⟨y, hy, rfl⟩
    rw [e.symm_apply_apply] at this
    exact ⟨_, this, e.apply_symm_apply y⟩
  rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image (e x).2, Subtype.coe_eta,
    Subtype.coe_eta, ← himg]
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans (e.image _)).trans
    (IsEmbedding.subtypeVal.homeomorphImage _)⟩

/-- The union of the tori of a torus decomposition is locally connected. -/
theorem IsTorusDecomposition.locallyConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition I 𝒯) : LocallyConnectedSpace ↥(⋃₀ 𝒯) := by
  obtain ⟨hfin, hdisj, htori, -⟩ := h
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x V hV => ?_
  obtain ⟨T, hT, hxT⟩ := mem_sUnion.1 x.2
  obtain ⟨⟨f, hf, rfl⟩, -⟩ := htori T hT
  let g : Circle × Circle → ↥(⋃₀ 𝒯) := fun p => ⟨f p, mem_sUnion.2 ⟨_, hT, p, rfl⟩⟩
  have hopen : IsOpen (range g) := by
    have hrest : IsClosed (⋃₀ (𝒯 \ {range f})) := by
      rw [sUnion_eq_biUnion]
      refine (hfin.subset sdiff_subset).isClosed_biUnion fun T' hT' => ?_
      obtain ⟨⟨f', hf', rfl⟩, -⟩ := htori T' hT'.1
      exact (isCompact_range hf'.isEmbedding.continuous).isClosed
    have : range g = Subtype.val ⁻¹' (⋃₀ (𝒯 \ {range f}))ᶜ := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩ hmem
        obtain ⟨T', ⟨hT', hne⟩, hp⟩ := mem_sUnion.1 hmem
        exact Set.disjoint_left.1 (hdisj hT' hT hne) hp ⟨p, rfl⟩
      · intro hy
        obtain ⟨T', hT', hy'⟩ := mem_sUnion.1 y.2
        by_cases hTT : T' = range f
        · obtain ⟨p, hp⟩ := hTT ▸ hy'
          exact ⟨p, Subtype.ext hp⟩
        · exact (hy (mem_sUnion.2 ⟨T', ⟨hT', hTT⟩, hy'⟩)).elim
    exact this ▸ hrest.isOpen_compl.preimage continuous_subtype_val
  have hcont : Continuous g := hf.isEmbedding.continuous.subtype_mk _
  have hg : IsOpenEmbedding g :=
    ⟨.of_comp hcont continuous_subtype_val hf.isEmbedding, hopen⟩
  obtain ⟨p, hp⟩ := hxT
  obtain rfl : g p = x := Subtype.ext hp
  have : LocallyConnectedSpace (Circle × Circle) := CodimensionTwo.locallyConnectedSpace_torus
  obtain ⟨W, hWV, hW, hpW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this p (g ⁻¹' V)
      (hg.continuous.continuousAt.preimage_mem_nhds hV)
  exact ⟨g '' W, image_subset_iff.2 hWV, hg.isOpenMap _ hW, ⟨p, hpW, rfl⟩,
    hWc.image _ hg.continuous.continuousOn⟩

/-- **The choice of the cut is harmless**: in a compact Hausdorff manifold every component of
every cut manifold along the tori of a torus decomposition is Seifert fibred or atoroidal. -/
theorem IsTorusDecomposition.pieces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace H M] {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition I 𝒯) {X : Set M} (hX : IsCutAlong (⋃₀ 𝒯) X) {x : M} (hx : x ∈ X) :
    Nonempty (SeifertFibration ↥(connectedComponentIn X x)) ∨
      IsAtoroidal ↥(connectedComponentIn X x) := by
  have := h.locallyConnectedSpace
  obtain ⟨-, -, -, X', hX', hpieces⟩ := h
  obtain ⟨e⟩ := hX.nonempty_homeomorph hX'
  obtain ⟨e'⟩ := nonempty_homeomorph_connectedComponentIn e ⟨x, hx⟩
  exact (hpieces _ (e ⟨x, hx⟩).2).imp (fun ⟨S⟩ => ⟨S.map e'.symm⟩) fun ha =>
    ha.of_homeomorph e'.symm

end Manifold3
