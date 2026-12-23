/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.Cut.Commute
import Canon.Lemmas.Skein.Cut.Gluing
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Surface.Cut.WallCut

/-!
# The cut maps of a self-gluing and of a gluing of triangulated surfaces

A linear map from the stated skein module of a surface `S` to that of a surface cut out of it
which sends the class of every stated tangle transverse to the wall to the sum of the classes of
its lifts (`Skein.IsSplittingHom.lifts`) is read here in the vocabulary of the State Sum
Property of the quantum trace: for a self-gluing of triangulated surfaces the lifts of a stated
tangle are the stated tangles into which it is cut (`Skein.StatedTangle.IsSelfGluing`), and for
a gluing of two triangulated surfaces the lifts to the disjoint union of the two surfaces are
the unions of the pairs of stated tangles into which it is cut (`Skein.StatedTangle.IsGluing`).
The stated skein module of the disjoint union being the tensor product of those of the two
surfaces, the cut map of a gluing has values in the tensor product.

## Main statements

* `Skein.StatedTangle.isGluing_iff_mem_lifts_sumElim`: a union of two stated tangles lifts a
  stated tangle along the two maps of a gluing, taken together, exactly when the two stated
  tangles are the pieces of a cut.
* `Skein.StatedTangle.finsum_lifts_sumElim`: a sum over the lifts to the disjoint union as a sum
  over the pairs of pieces.
* `Surface.IdealTriangulation.SelfGluing.lifts_eq`: the lifts along the map of a self-gluing are
  the stated tangles cut open.
* `Surface.IdealTriangulation.SelfGluing.apply_mk_eq_finsum_isSelfGluing`: the cut map of a
  self-gluing on a stated tangle vertically transverse to the glued edge.
* `Surface.IdealTriangulation.Gluing.isWallCut_sumElim`: the two maps of a smooth orientation
  preserving gluing, taken together, cut the glued surface along the glued edge.
* `Surface.IdealTriangulation.Gluing.symm_finsum_lifts_sumElim`: the sum of the classes of the
  lifts to the disjoint union, read in the tensor product.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

universe u v w

namespace Skein

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {j₁ : S₁ → S} {j₂ : S₂ → S}

omit [FiniteDimensional ℝ E] in
/-- **Lifts to a disjoint union are pairs of pieces.**  Let the maps `j₁ : S₁ → S` and
`j₂ : S₂ → S` glue two surfaces along a boundary component of each.  A stated tangle of the
disjoint union of `S₁` and `S₂` which is the union of the stated tangles `K₁` of `S₁` and `K₂`
of `S₂`, each end with its state, is a lift of the stated tangle `K` of `S` along the two maps
taken together exactly when `K` is cut into `K₁` and `K₂`. -/
theorem StatedTangle.isGluing_iff_mem_lifts_sumElim (hj : IsBoundaryGluing I j₁ j₂)
    {K : StatedSurfaceTangle I S} {K₁ : StatedSurfaceTangle I S₁}
    {K₂ : StatedSurfaceTangle I S₂} {K' : StatedSurfaceTangle I (S₁ ⊕ S₂)}
    (hB : K'.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' K₁.1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' K₂.1.1)
    (hE : ∀ l, K'.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' K₁.1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' K₂.1.2 l) :
    K.IsGluing j₁ j₂ K₁ K₂ ↔ K' ∈ IsSplittingHom.lifts (Sum.elim j₁ j₂) K := by
  have hB₁ : K₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' K'.1.1 := by
    rw [hB, preimage_prodMap_inl_union]
  have hB₂ : K₂.1.1 = Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' K'.1.1 := by
    rw [hB, preimage_prodMap_inr_union]
  have hE₁ : ∀ l, K₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' K'.1.2 l := fun l => by
    rw [hE l, preimage_prodMap_inl_union]
  have hE₂ : ∀ l, K₂.1.2 l = Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' K'.1.2 l := fun l => by
    rw [hE l, preimage_prodMap_inr_union]
  have hl : ∀ (l : ℤˣ) (p : S₁ × ℝ), p ∈ K₁.1.2 l ↔ ((Sum.inl p.1, p.2) : (S₁ ⊕ S₂) × ℝ) ∈
      K'.1.2 l := fun l p => by rw [hE₁ l]; rfl
  have hr : ∀ (l : ℤˣ) (p : S₂ × ℝ), p ∈ K₂.1.2 l ↔ ((Sum.inr p.1, p.2) : (S₁ ⊕ S₂) × ℝ) ∈
      K'.1.2 l := fun l p => by rw [hE₂ l]; rfl
  constructor
  · rintro ⟨-, h1, h2, h3, h4, h5⟩
    refine ⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q hpq h => ?_⟩
    · ext ⟨z | z, t⟩
      · have : ((z, t) : S₁ × ℝ) ∈ K₁.1.1 ↔ ((Sum.inl z, t) : (S₁ ⊕ S₂) × ℝ) ∈ K'.1.1 := by
          rw [hB₁]; rfl
        rw [← this, h1]
        rfl
      · have : ((z, t) : S₂ × ℝ) ∈ K₂.1.1 ↔ ((Sum.inr z, t) : (S₁ ⊕ S₂) × ℝ) ∈ K'.1.1 := by
          rw [hB₂]; rfl
        rw [← this, h2]
        rfl
    · obtain ⟨z | z, t⟩ := p
      · exact (hl l (z, t)).symm.trans (h3 l (z, t) hp)
      · exact (hr l (z, t)).symm.trans (h4 l (z, t) hp)
    · obtain ⟨z | z, t⟩ := p <;> obtain ⟨z' | z', t'⟩ := q
      · obtain rfl : z = z' := hj.1.injective hpq
        obtain rfl : t = t' := h
        exact Iff.rfl
      · exact (hl l (z, t)).symm.trans ((h5 l (z, t) (z', t') hpq h).trans (hr l (z', t')))
      · exact (hr l (z, t)).symm.trans
          ((h5 l (z', t') (z, t) hpq.symm h.symm).symm.trans (hl l (z', t')))
      · obtain rfl : z = z' := hj.2.1.injective hpq
        obtain rfl : t = t' := h
        exact Iff.rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hj, ?_, ?_, fun l p hp => ?_, fun l p hp => ?_, fun l p₁ p₂ h12 h => ?_⟩
    · rw [hB₁, h1 ()]
      rfl
    · rw [hB₂, h1 ()]
      rfl
    · exact (hl l p).trans (h2 () l (Sum.inl p.1, p.2) hp)
    · exact (hr l p).trans (h2 () l (Sum.inr p.1, p.2) hp)
    · exact (hl l p₁).trans ((h3 () () l (Sum.inl p₁.1, p₁.2) (Sum.inr p₂.1, p₂.2) h12 h).trans
        (hr l p₂).symm)

/-- **A sum over the lifts to a disjoint union is a sum over the pairs of pieces.**  Let the maps
`j₁ : S₁ → S` and `j₂ : S₂ → S` glue two non-empty oriented surfaces along a boundary component
of each, and let `g` be a function on the stated tangles of the disjoint union whose value on
the union of two stated tangles, each end with its state, is `f` of the two.  The sum of `g`
over the lifts of a stated tangle `K` of `S` along the two maps taken together is the sum of `f`
over the pairs of stated tangles into which `K` is cut. -/
theorem StatedTangle.finsum_lifts_sumElim [Nonempty S₁] [Nonempty S₂]
    (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
    (hj : IsBoundaryGluing I j₁ j₂) {M : Type*} [AddCommMonoid M]
    (f : StatedSurfaceTangle I S₁ → StatedSurfaceTangle I S₂ → M)
    (g : StatedSurfaceTangle I (S₁ ⊕ S₂) → M)
    (hfg : ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
      (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
      (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) → g T = f T₁ T₂)
    (K : StatedSurfaceTangle I S) :
    ∑ᶠ K' ∈ IsSplittingHom.lifts (Sum.elim j₁ j₂) K, g K' =
      ∑ᶠ (q : StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂)
        (_ : K.IsGluing j₁ j₂ q.1 q.2), f q.1 q.2 := by
  choose u hu₁ hu₂ using fun q : StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂ =>
    StatedTangle.exists_sum_union_boundary o₁ o₂ q.1 q.2
  refine (finsum_mem_eq_of_bijOn u ⟨fun q hq => ?_, fun q _ q' _ hqq' => ?_, fun K' hK' => ?_⟩
    fun q _ => (hfg q.1 q.2 (u q) (hu₁ q) (hu₂ q)).symm).symm
  · exact (StatedTangle.isGluing_iff_mem_lifts_sumElim hj (hu₁ q) (hu₂ q)).1 hq
  · have h1 : ∀ q : StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂,
        q.1.1 = (Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' (u q).1.1,
          fun l => Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' (u q).1.2 l) := fun q =>
      Prod.ext (by rw [hu₁ q, preimage_prodMap_inl_union])
        (funext fun l => by
          change q.1.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' (u q).1.2 l
          rw [hu₂ q l, preimage_prodMap_inl_union])
    have h2 : ∀ q : StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂,
        q.2.1 = (Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' (u q).1.1,
          fun l => Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' (u q).1.2 l) := fun q =>
      Prod.ext (by rw [hu₁ q, preimage_prodMap_inr_union])
        (funext fun l => by
          change q.2.1.2 l = Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' (u q).1.2 l
          rw [hu₂ q l, preimage_prodMap_inr_union])
    exact Prod.ext (Subtype.ext ((h1 q).trans (hqq' ▸ (h1 q').symm)))
      (Subtype.ext ((h2 q).trans (hqq' ▸ (h2 q').symm)))
  · obtain ⟨K₁, K₂, hB, hE⟩ := StatedTangle.exists_sum_parts_boundary o₁ o₂ K'
    refine ⟨(K₁, K₂), (StatedTangle.isGluing_iff_mem_lifts_sumElim hj hB hE).2 hK', ?_⟩
    exact Subtype.ext (Prod.ext ((hu₁ (K₁, K₂)).trans hB.symm)
      (funext fun l => (hu₂ (K₁, K₂) l).trans (hE l).symm))

end Pairs

end Skein

namespace Surface

namespace IdealTriangulation

open Skein

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type w}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- The lifts of a stated tangle along the map of a self-gluing of triangulated surfaces are the
stated tangles into which it is cut along the glued edge. -/
theorem SelfGluing.lifts_eq (G : SelfGluing lam₁ lam) (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    IsSplittingHom.lifts G.map K = {L | K.IsSelfGluing G.map L} := by
  ext L
  exact ⟨fun h => StatedTangle.isSelfGluing_iff_isFaceLift.2 ⟨G.boundarySelfGluing, h⟩,
    fun h => (StatedTangle.isSelfGluing_iff_isFaceLift.1 h).2⟩

/-- A sum over the lifts of a stated tangle along the map of a self-gluing of triangulated
surfaces is the sum over the stated tangles into which it is cut along the glued edge. -/
theorem SelfGluing.finsum_lifts_eq (G : SelfGluing lam₁ lam) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    {M : Type*} [AddCommMonoid M] (f : StatedSurfaceTangle (𝓡∂ 2) S₁ → M) :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, f T₁ =
      ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L), f L := by
  rw [G.lifts_eq]
  rfl

/-- **The cut map of a self-gluing, on a transverse tangle.**  A linear map `θ` from the stated
skein module of the glued surface to that of the surface before the gluing which sends the class
of every stated tangle transverse to the glued edge to the sum of the classes of its lifts sends
the class of a stated tangle `K` vertically transverse to the glued edge to the sum of the
classes of the stated tangles into which `K` is cut. -/
theorem SelfGluing.apply_mk_eq_finsum_isSelfGluing (G : SelfGluing lam₁ lam)
    {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r}
    (hθ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      T.IsWallTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ (StatedSkein.mk o R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map T, StatedSkein.mk o₁ R r T₁)
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁))) :
    θ (StatedSkein.mk o R r K) =
      ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
        StatedSkein.mk o₁ R r L := by
  rw [hθ K ((StatedTangle.isWallTransverse_iff (lam.isConnected_edgeSet _).isPreconnected K).2 hK),
    G.finsum_lifts_eq]

end SelfGluing

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w} {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {lam₂ : IdealTriangulation S₂ F₂ E₂} {lam : IdealTriangulation S F E}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- **A gluing is a cut along a wall curve.**  The two maps of a gluing of two triangulated
surfaces onto a smoothly triangulated surface, if they are smooth and preserve the orientations,
cut the glued surface, taken together as one map of the disjoint union of the two surfaces,
along the glued edge. -/
theorem Gluing.isWallCut_sumElim (G : Gluing lam₁ lam₂ lam) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hG₁ : o₁.Preserves o G.map₁) (hG₂ : o₂.Preserves o G.map₂) :
    IsWallCut (o₁.sum o₂) o (Sum.elim G.map₁ G.map₂) (lam.edgeSet (G.edgeMap₁ G.edge₁)) :=
  ⟨G.isCutMap_sumElim hsm₁ hsm₂ hG₁.injective_mfderiv hG₂.injective_mfderiv,
    h.isWallCurve_edgeSet G.not_isBoundaryEdge_glued,
    (Manifold.Orientation.preserves_sum_iff o₁ o₂ o _).2 ⟨hG₁, hG₂⟩⟩

/-- A stated tangle that a gluing of two oriented triangulated surfaces cuts into two pieces has
a lift to the disjoint union of the two surfaces, along the two maps taken together. -/
theorem Gluing.lifts_sumElim_nonempty (G : Gluing lam₁ lam₂ lam)
    (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o₂ : Manifold.Orientation (𝓡∂ 2) S₂)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    {K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂} (hK : K.IsGluing G.map₁ G.map₂ K₁ K₂) :
    (IsSplittingHom.lifts (Sum.elim G.map₁ G.map₂) K).Nonempty := by
  obtain ⟨x₁, -⟩ := lam₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, -⟩ := lam₂.edgeSet_nonempty G.edge₂
  have : Nonempty S₁ := ⟨x₁⟩
  have : Nonempty S₂ := ⟨x₂⟩
  obtain ⟨K', hB, hE⟩ := StatedTangle.exists_sum_union_boundary o₁ o₂ K₁ K₂
  exact ⟨K', (StatedTangle.isGluing_iff_mem_lifts_sumElim G.boundaryGluing hB hE).1 hK⟩

/-- **The sum of the lifts to the disjoint union, in the tensor product.**  Let `(S, lam)` be
glued from the oriented triangulated surfaces `(S₁, lam₁)` and `(S₂, lam₂)`, and let `e`
identify the tensor product of the stated skein modules of `S₁` and `S₂` with the stated skein
module of their disjoint union, the tensor product of the classes of two stated tangles going to
the class of their union.  Then `e⁻¹` sends the sum of the classes of the lifts of a stated
tangle `K` of `S` to the disjoint union to the sum of the tensor products of the classes of the
pairs of stated tangles into which `K` is cut. -/
theorem Gluing.symm_finsum_lifts_sumElim (G : Gluing lam₁ lam₂ lam)
    {e : (StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r) ≃ₗ[R] StatedSkein (o₁.sum o₂) R r}
    (he : ∀ (T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) (T₂ : StatedSurfaceTangle (𝓡∂ 2) S₂)
      (T : StatedSurfaceTangle (𝓡∂ 2) (S₁ ⊕ S₂)),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
      (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
      e (StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) =
        StatedSkein.mk (o₁.sum o₂) R r T)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    e.symm (∑ᶠ T₁ ∈ IsSplittingHom.lifts (Sum.elim G.map₁ G.map₂) K,
        StatedSkein.mk (o₁.sum o₂) R r T₁) =
      ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
        (_ : K.IsGluing G.map₁ G.map₂ q.1 q.2),
        StatedSkein.mk o₁ R r q.1 ⊗ₜ[R] StatedSkein.mk o₂ R r q.2 := by
  obtain ⟨x₁, -⟩ := lam₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, -⟩ := lam₂.edgeSet_nonempty G.edge₂
  have : Nonempty S₁ := ⟨x₁⟩
  have : Nonempty S₂ := ⟨x₂⟩
  refine (e.symm.toLinearMap.toAddMonoidHom.map_finsum_mem _
    (IsSplittingHom.finite_lifts _ K)).trans ?_
  exact StatedTangle.finsum_lifts_sumElim o₁ o₂ G.boundaryGluing
    (fun T₁ T₂ => StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) _
    (fun T₁ T₂ T hB hE => (LinearEquiv.symm_apply_eq e).2 (he T₁ T₂ T hB hE).symm) K

end Gluing

end IdealTriangulation

end Surface
