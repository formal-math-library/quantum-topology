/-
A part of a punctured bordered surface that is both open and closed.
-/
import Canon.Lemmas.Surface.PuncturedBorderedOfEmbedding
import Canon.Lemmas.Surface.PuncturedFiniteType
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Clopen parts of punctured bordered surfaces

A punctured bordered surface `S` is a compact surface `K` minus a finite set `P`.  A part `X` of
`S` that is both open and closed is a union of components of `S`, and its closure in `K` adds
only points of `P`.  A point of a surface has small neighbourhoods that stay connected when the
point is removed, so this closure is open in `K` as well: it is a union of components of `K`.
Hence `X`, with the restricted orientation, is again a punctured bordered surface as soon as it
has a boundary point: the compact surface is the closure of `X` in `K` and the punctures are the
points of `P` in it.

## Main results

* `Surface.isClopen_closure_of_closure_subset_union`: an open subset of a surface whose closure
  adds only points of a finite set has a closure that is both open and closed.
* `Surface.IsPuncturedBordered.restrictOpens_of_isClosed`: a part of a punctured bordered surface
  that is open and closed and has a boundary point is a punctured bordered surface.
-/

open Set Function TopologicalSpace Topology

open scoped Manifold ContDiff Topology

universe u

namespace Surface

/-- An open subset `X` of a surface whose closure adds only points of a finite set `P` has a
closure that is both open and closed: a point of `P` in the closure of `X` has a neighbourhood
that stays connected without the point, and this punctured neighbourhood, which meets `X` and
no other point of the closure of `X`, lies in `X`. -/
theorem isClopen_closure_of_closure_subset_union {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] [T1Space K] {P : Set K} (hP : P.Finite) {X : Set K}
    (hX : IsOpen X) (hcl : closure X ⊆ X ∪ P) : IsClopen (closure X) := by
  refine ⟨isClosed_closure, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  by_cases hxX : x ∈ X
  · exact Filter.mem_of_superset (hX.mem_nhds hxX) subset_closure
  have hW : (P \ {x})ᶜ ∈ 𝓝 x :=
    (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨D, hDo, hxD, hDW, hD⟩ := exists_isOpen_diff_singleton_isPreconnected x hW
  refine Filter.mem_of_superset (hDo.mem_nhds hxD) fun z hz => ?_
  by_cases hzx : z = x
  · exact hzx ▸ hx
  refine subset_closure ?_
  by_contra hzX
  have hzD : z ∈ D \ {x} := ⟨hz, hzx⟩
  have hcov : D \ {x} ⊆ X ∪ (closure X)ᶜ := fun w hw => by
    by_cases hwc : w ∈ closure X
    · rcases hcl hwc with h | h
      · exact Or.inl h
      · exact absurd ⟨h, hw.2⟩ (hDW hw.1)
    · exact Or.inr hwc
  obtain ⟨y, hyD, hyX⟩ := mem_closure_iff.1 hx D hDo hxD
  have hyx : y ≠ x := fun h => hxX (h ▸ hyX)
  have hzc : z ∈ (closure X)ᶜ := (hcov hzD).resolve_left hzX
  obtain ⟨w, -, hwX, hwc⟩ := hD X (closure X)ᶜ hX isClosed_closure.isOpen_compl hcov
    ⟨y, ⟨hyD, hyx⟩, hyX⟩ ⟨z, hzD, hzc⟩
  exact hwc (subset_closure hwX)

/-- **A clopen part of a punctured bordered surface.**  A part `X` of a punctured bordered
surface that is both open and closed and contains a boundary point is a punctured bordered
surface, for the restricted orientation: if the surface is the compact surface `K` minus the
finite set `P`, then `X` is the closure of `X` in `K`, a union of components of `K`, minus the
points of `P` in it. -/
theorem IsPuncturedBordered.restrictOpens_of_isClosed {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : IsPuncturedBordered o) (X : Opens S)
    (hX : IsClosed (X : Set S)) (hne : ((X : Set S) ∩ (𝓡∂ 2).boundary S).Nonempty) :
    IsPuncturedBordered (o.restrictOpens X) := by
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, -, hb, hU, ho⟩ := h
  let j₀ : S → K := fun x => (e x : K)
  have hj₀ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j₀ := fun x =>
    (e.isLocalDiffeomorph x).comp (𝓡∂ 2) K (Manifold.isLocalDiffeomorph_subtype_val U (e x))
  have hj₀inj : Injective j₀ := Subtype.val_injective.comp e.injective
  have hj₀ind : IsInducing j₀ := IsInducing.subtypeVal.comp e.toHomeomorph.isInducing
  have hj₀P : ∀ x, j₀ x ∉ P := fun x hx => by
    have h1 : j₀ x ∈ (U : Set K) := (e x).2
    rw [hU] at h1
    exact h1 hx
  have hsurj : ∀ y ∉ P, ∃ x, j₀ x = y := fun y hy => by
    have h1 : y ∈ (U : Set K) := by rw [hU]; exact hy
    exact ⟨e.symm ⟨y, h1⟩, by simp [j₀]⟩
  -- the closure of the image of `X` is open and closed
  have hZo : IsOpen (j₀ '' X) := hj₀.isOpenMap _ X.isOpen
  have hcl : closure (j₀ '' X) ⊆ j₀ '' X ∪ P := fun y hy => by
    by_cases hyP : y ∈ P
    · exact Or.inr hyP
    obtain ⟨x, rfl⟩ := hsurj y hyP
    have hx : x ∈ closure (X : Set S) := by
      rw [hj₀ind.closure_eq_preimage_closure_image]
      exact hy
    rw [hX.closure_eq] at hx
    exact Or.inl ⟨x, hx, rfl⟩
  have hclopen : IsClopen (closure (j₀ '' X)) :=
    isClopen_closure_of_closure_subset_union hP hZo hcl
  let KX : Opens K := ⟨closure (j₀ '' X), hclopen.isOpen⟩
  have : CompactSpace KX := isCompact_iff_compactSpace.1 hclopen.isClosed.isCompact
  have hmem : ∀ x : X, j₀ x ∈ KX := fun x => subset_closure ⟨x, x.2, rfl⟩
  let j : X → KX := fun x => ⟨j₀ x, hmem x⟩
  have hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j := by
    intro x
    have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ((Subtype.val : KX → K) ∘ j) x :=
      (Manifold.isLocalDiffeomorph_subtype_val X x).comp (𝓡∂ 2) K (hj₀ x)
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val KX (j x)) h1 ?_
    exact IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt
  have hjinj : Injective j := fun x x' hxx =>
    Subtype.ext (hj₀inj (congrArg (fun y : KX => (y : K)) hxx))
  have hjo : (o.restrictOpens X).Preserves (oK.restrictOpens KX) j :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := j₀) (fun _ => rfl)
      (fun v => (hj v).mdifferentiableAt (by simp))
      (fun x _ => (hj₀ x).mdifferentiableAt (by simp)) fun x _ => ho x
  have hrange : range j = (Subtype.val ⁻¹' P : Set KX)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hj₀P x
    · intro hy
      rcases hcl y.2 with ⟨x, hx, hxy⟩ | hyP
      · exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      · exact absurd hyP hy
  -- the boundary components of the closure
  have hbd : ∀ y ∈ (𝓡∂ 2).boundary KX,
      (connectedComponentIn ((𝓡∂ 2).boundary KX) y ∩ Subtype.val ⁻¹' P).Nonempty := by
    intro y hy
    have hyK : (y : K) ∈ (𝓡∂ 2).boundary K := by
      rw [ModelWithCorners.boundary_open] at hy
      exact hy
    obtain ⟨p, hpC, hpP⟩ := hb y hyK
    set C : Set K := connectedComponentIn ((𝓡∂ 2).boundary K) (y : K)
    have hC : IsPreconnected C := isPreconnected_connectedComponentIn
    have hyC : (y : K) ∈ C := mem_connectedComponentIn hyK
    have hsub : C ⊆ range (Subtype.val : KX → K) := fun z hz =>
      ⟨⟨z, hC.subset_isClopen hclopen ⟨y, hyC, y.2⟩ hz⟩, rfl⟩
    have hpre : IsPreconnected ((Subtype.val : KX → K) ⁻¹' C) :=
      IsInducing.subtypeVal.isPreconnected_image.1
        ((image_preimage_eq_of_subset hsub).symm ▸ hC)
    have hle : (Subtype.val : KX → K) ⁻¹' C ⊆ connectedComponentIn ((𝓡∂ 2).boundary KX) y :=
      hpre.subset_connectedComponentIn hyC fun z hz => by
        rw [ModelWithCorners.boundary_open]
        exact connectedComponentIn_subset ((𝓡∂ 2).boundary K) (y : K) hz
    obtain ⟨q, rfl⟩ := hsub hpC
    exact ⟨q, hle hpC, hpP⟩
  -- a puncture on the boundary component of a boundary point of `X`
  obtain ⟨x, hxX, hxb⟩ := hne
  have hjb : j ⟨x, hxX⟩ ∈ (𝓡∂ 2).boundary KX := by
    rw [ModelWithCorners.boundary_open]
    have h1 : x ∈ j₀ ⁻¹' (𝓡∂ 2).boundary K := by
      rw [hj₀.preimage_boundary (by simp)]
      exact hxb
    exact h1
  exact isPuncturedBordered_of_isLocalDiffeomorph (oK.restrictOpens KX) hj hjinj hjo
    (hP.preimage Subtype.val_injective.injOn) ((hbd _ hjb).mono inter_subset_right) hrange hbd

end Surface
