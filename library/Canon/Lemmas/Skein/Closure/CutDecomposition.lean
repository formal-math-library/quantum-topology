/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Lemmas.Skein.Cut.Commute
import Canon.Lemmas.Skein.Cut.PiecesWall
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# A triangular decomposition factors through the cut along some of the edges

Let `lam` be an ideal triangulation of the surface `S`, and let `j : S₁ → S` cut `S` along the
wall formed by some of the interior edges of `lam` (`Skein.IsCutMap`), the surface `S₁` carrying
an ideal triangulation `lam₁` with the same faces: the characteristic maps of the faces of `lam`
are those of `lam₁` followed by `j`.  Cutting `S` along all the edges of `lam` is then cutting it
along the wall and cutting the result along the edges of `lam₁`.  This file proves the
corresponding statement for the stated skein modules: a triangular decomposition of `S`
(`Skein.IsTriangularDecomposition`) is the composite of a triangular decomposition of `S₁` with
every linear map that sends the class of each stated tangle transverse to the wall to the sum of
the classes of its lifts along `j`.

## Main statements

* `Skein.IsTriangularDecomposition.lifts_eq_biUnion_lifts`,
  `Skein.IsTriangularDecomposition.finsum_lifts_eq_finsum_lifts`: the lifts of a stated tangle
  to the faces are the lifts to the faces of its lifts along the cut map, and the sums over
  them.
* `Skein.IsCutMap.exists_edgeSet_eq_preimage`: an interior edge of the cut surface is the
  preimage of an interior edge outside the wall.
* `Skein.StatedTangle.IsJointlyVerticallyTransverse.isWallTransverse_biUnion_edgeSet`: a stated
  tangle transverse to all the interior edges is transverse to the wall formed by some of them.
* `Skein.IsCutMap.isJointlyVerticallyTransverse_interiorEdges`: the pieces of a stated tangle
  transverse to all the interior edges are transverse to all the interior edges of the cut
  surface.
* `Skein.IsTriangularDecomposition.apply_eq_apply_of_isCutMap`: the triangular decomposition is
  the triangular decomposition of the cut surface after the cut along the wall.
-/

open scoped Manifold ContDiff TensorProduct
open Set

universe u v w w₁

namespace Skein

open Surface Surface.IdealTriangulation

variable {S S₁ D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {F : Type v} {E : Type w} {E₁ : Type w₁} {j : S₁ → S} {W : Set S}
  {χ : F → D → S} {χ₁ : F → D → S₁}

/-! ### Lifts to the faces of the lifts along the cut map -/

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- Two points with the same image under a cut map are equal or are both boundary points. -/
theorem IsCutMap.eq_or_mem_boundary (hj : IsCutMap j W) {x y : S₁} (hxy : j x = j y) :
    x = y ∨ (x ∈ (𝓡∂ 2).boundary S₁ ∧ y ∈ (𝓡∂ 2).boundary S₁) := by
  rcases hj.eq_of_eq x y hxy with h | h
  · exact Or.inl h
  · exact Or.inr ⟨((hj.mem_wall_iff x).1 h).1, ((hj.mem_wall_iff y).1 (hxy ▸ h)).1⟩

/-- **Lifts of lifts.**  Let `j : S₁ → S` identify only boundary points, and let the maps
`χ f : D → S` be the composites of `j` with maps `χ₁ f : D → S₁` that cover `S₁` and send only
boundary points to boundary points.  If the stated tangle `K` of `S` has a lift along `j`, then
its lifts along the `χ f` are the lifts along the `χ₁ f` of its lifts along `j`. -/
theorem IsTriangularDecomposition.lifts_eq_biUnion_lifts
    (hcov : ∀ x : S₁, ∃ f d, χ₁ f d = x)
    (hbd : ∀ f d, χ₁ f d ∈ (𝓡∂ 2).boundary S₁ → d ∈ (𝓡∂ 2).boundary D)
    (hjχ : ∀ f d, j (χ₁ f d) = χ f d)
    (hj : ∀ x y, j x = j y → x = y ∨ (x ∈ (𝓡∂ 2).boundary S₁ ∧ y ∈ (𝓡∂ 2).boundary S₁))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hne : (IsSplittingHom.lifts j K).Nonempty) :
    IsTriangularDecomposition.lifts χ K =
      ⋃ K₁ ∈ IsSplittingHom.lifts j K, IsTriangularDecomposition.lifts χ₁ K₁ := by
  obtain ⟨K₀, hK₀⟩ := hne
  ext T₀
  rw [mem_iUnion₂]
  constructor
  · intro hT₀
    obtain ⟨L₁, hL₁, hL₁'⟩ := StatedTangle.IsFaceLift.exists_piece (φ := id) hcov hbd
      (fun f d => (hjχ f d).symm) hj hK₀ hT₀
    exact ⟨L₁, hL₁, hL₁'⟩
  · rintro ⟨K₁, hK₁, hT₀⟩
    exact StatedTangle.IsFaceLift.of_piece (φ := id) Function.surjective_id
      (fun f d => (hjχ f d).symm) hj hK₁ hT₀

/-- **The sum over the lifts to the faces** of a stated tangle is the sum, over its lifts along
the cut map, of the sums over their lifts to the faces. -/
theorem IsTriangularDecomposition.finsum_lifts_eq_finsum_lifts [Finite F] {M : Type*}
    [AddCommMonoid M] (hcov : ∀ x : S₁, ∃ f d, χ₁ f d = x)
    (hbd : ∀ f d, χ₁ f d ∈ (𝓡∂ 2).boundary S₁ → d ∈ (𝓡∂ 2).boundary D)
    (hjχ : ∀ f d, j (χ₁ f d) = χ f d)
    (hj : ∀ x y, j x = j y → x = y ∨ (x ∈ (𝓡∂ 2).boundary S₁ ∧ y ∈ (𝓡∂ 2).boundary S₁))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hne : (IsSplittingHom.lifts j K).Nonempty)
    (m : (F → StatedSurfaceTangle (𝓡∂ 2) D) → M) :
    ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K, m T₀ =
      ∑ᶠ K₁ ∈ IsSplittingHom.lifts j K,
        ∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ K₁, m T₁ := by
  rw [IsTriangularDecomposition.lifts_eq_biUnion_lifts hcov hbd hjχ hj hne]
  refine finsum_mem_biUnion ?_ (IsSplittingHom.finite_lifts j K) fun K₁ _ =>
    StatedTangle.finite_setOf_isFaceLift χ₁ K₁
  intro K₁ _ K₁' _ hne'
  exact Set.disjoint_left.2 fun T₀ h h' =>
    hne' (StatedTangle.IsFaceLift.eq_of_cover h h' hcov)

/-! ### The edges of the cut surface -/

variable {lam : IdealTriangulation S F E} {lam₁ : IdealTriangulation S₁ F E₁}
  {τ : IdealTriangulation D Unit (Fin 3)}

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S₁] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] in
/-- **The interior edges of the cut surface.**  Let `j : S₁ → S` cut the triangulated surface
`S` along the wall formed by the edges in `A`, the characteristic maps of the faces of `S` being
those of the faces of a triangulation of `S₁` followed by `j`.  Every interior edge of `S₁` is
the preimage of an interior edge of `S` which is not in `A`. -/
theorem IsCutMap.exists_edgeSet_eq_preimage (hj : IsCutMap j W)
    (hχ : lam.IsFaceMapFamily τ χ) (hχ₁ : lam₁.IsFaceMapFamily τ χ₁)
    (hjχ : ∀ f d, j (χ₁ f d) = χ f d) {A : Set E} (hW : W = ⋃ e ∈ A, lam.edgeSet e)
    {e₁ : E₁} (he₁ : ¬ lam₁.IsBoundaryEdge e₁) :
    ∃ e, ¬ lam.IsBoundaryEdge e ∧ e ∉ A ∧ lam₁.edgeSet e₁ = j ⁻¹' lam.edgeSet e := by
  obtain ⟨f, k, rfl⟩ := lam₁.side_surjective e₁
  have himg : j '' lam₁.edgeSet (lam₁.side f k) = lam.edgeSet (lam.side f k) := by
    rw [← hχ₁.image_edgeSet f k, ← hχ.image_edgeSet f k, image_image]
    exact image_congr fun d _ => hjχ f d
  obtain ⟨y, hy⟩ := (lam₁.isConnected_edgeSet (lam₁.side f k)).nonempty
  have hyb : y ∉ (𝓡∂ 2).boundary S₁ := fun hb =>
    Set.disjoint_left.1 (disjoint_edgeSet_boundary he₁) hy hb
  have hjy : j y ∈ lam.edgeSet (lam.side f k) := himg ▸ mem_image_of_mem j hy
  have hint : ¬ lam.IsBoundaryEdge (lam.side f k) := fun hb =>
    hyb (hj.mem_boundary y (edgeSet_subset_boundary hb hjy))
  have hnotW : ∀ x ∈ lam.edgeSet (lam.side f k), x ∉ W := by
    intro x hx hxW
    rw [hW] at hxW
    obtain ⟨e, heA, hxe⟩ := mem_iUnion₂.1 hxW
    have hee : lam.side f k = e := by
      by_contra hne
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) hx hxe
    have hjyW : j y ∈ W := by
      rw [hW]
      exact mem_iUnion₂.2 ⟨e, heA, hee ▸ hjy⟩
    exact hyb ((hj.mem_wall_iff y).1 hjyW).1
  refine ⟨lam.side f k, hint, fun hA => ?_, ?_⟩
  · refine hnotW (j y) hjy ?_
    rw [hW]
    exact mem_iUnion₂.2 ⟨_, hA, hjy⟩
  · ext x
    constructor
    · intro hx
      exact himg ▸ mem_image_of_mem j hx
    · intro hx
      have hx' : j x ∈ j '' lam₁.edgeSet (lam₁.side f k) := himg ▸ hx
      obtain ⟨x', hx', hxx⟩ := hx'
      rwa [← hj.eq_of_notMem_wall hxx (hnotW _ (himg ▸ mem_image_of_mem j hx'))]

/-- **Transversality to the wall formed by some of the edges.**  A stated tangle which is
vertically transverse to all the interior edges of an ideal triangulation at once is transverse
to the wall formed by any set of interior edges. -/
theorem StatedTangle.IsJointlyVerticallyTransverse.isWallTransverse_biUnion_edgeSet
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1)
    {A : Set E} (hA : ∀ e ∈ A, ¬ lam.IsBoundaryEdge e) :
    K.IsWallTransverse (⋃ e ∈ A, lam.edgeSet e) := by
  have := lam.finite_edges
  rw [biUnion_eq_iUnion]
  exact (StatedTangle.isWallTransverse_iUnion_iff (fun e : A => lam.isClosed_edgeSet e)
    (fun e e' hee' => lam.edgeSet_disjoint fun h => hee' (Subtype.ext h))
    (fun e : A => (lam.isConnected_edgeSet e).isPreconnected) K).2
    (hK.comp fun e : A => ⟨e.1, hA e.1 e.2⟩)

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] in
/-- **The pieces are transverse to the interior edges.**  Let `j : S₁ → S` cut the triangulated
surface `S` along the wall formed by the interior edges in `A`, the characteristic maps of the
faces of `S` being those of the faces of a triangulation of `S₁` followed by `j`.  If the stated
tangle `K` of `S` is vertically transverse to all the interior edges of `S` at once, then every
stated tangle of `S₁` whose bands are the preimage of the bands of `K` is vertically transverse
to all the interior edges of `S₁` at once. -/
theorem IsCutMap.isJointlyVerticallyTransverse_interiorEdges (hj : IsCutMap j W)
    (hχ : lam.IsFaceMapFamily τ χ) (hχ₁ : lam₁.IsFaceMapFamily τ χ₁)
    (hjχ : ∀ f d, j (χ₁ f d) = χ f d) {A : Set E} (hA : ∀ e ∈ A, ¬ lam.IsBoundaryEdge e)
    (hW : W = ⋃ e ∈ A, lam.edgeSet e) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1)
    {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hB : K₁.1.1 = Prod.map j id ⁻¹' K.1.1) :
    K₁.IsJointlyVerticallyTransverse
      fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1 := by
  have := lam₁.t2Space
  have := lam.finite_edges
  have hW' : ⋃ e : A, lam.edgeSet e = W := by rw [hW, biUnion_eq_iUnion]
  refine (hj.isJointlyVerticallyTransverse_of_eq_preimage_iUnion
    (c := fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1)
    (A := fun e : A => ⟨e.1, hA e.1 e.2⟩) hW' (fun e => lam.isClosed_edgeSet e)
    (fun e e' hee' => lam.edgeSet_disjoint fun h => hee' (Subtype.ext h))
    (fun e => (lam.isConnected_edgeSet e).isPreconnected) hK hB).of_range_subset ?_
  rintro _ ⟨⟨e₁, he₁⟩, rfl⟩
  obtain ⟨e, he, heA, hpre⟩ := hj.exists_edgeSet_eq_preimage hχ hχ₁ hjχ hW he₁
  refine ⟨⟨⟨e, he⟩, ?_, disjoint_edgeSet_boundary he⟩, hpre.symm⟩
  rw [hW, disjoint_iUnion₂_right]
  exact fun e' he' => lam.edgeSet_disjoint fun h : e = e' => heA (h.symm ▸ he')

/-! ### The triangular decomposition after the cut -/

variable {o : Manifold.Orientation (𝓡∂ 2) S} {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₀ : Manifold.Orientation (𝓡∂ 2) D} {R : Type*} [CommRing R] {r : Rˣ}

/-- **A triangular decomposition factors through the cut along some of the edges.**  Let `lam`
and `lam₁` be ideal triangulations of the oriented surfaces `S` and `S₁` with the same faces,
read on the triangle `D` through the characteristic maps `χ f` and `χ₁ f`, and let `j : S₁ → S`
cut `S` along the wall formed by a set `A` of interior edges of `lam`, with
`j ∘ χ₁ f = χ f` for every face `f`.  Let `ρ` and `ρ₁` be triangular decompositions for `lam`
and `lam₁`, and let the linear map `θ` send the class of every stated tangle of `S` that is
transverse to the wall to the sum of the classes of its lifts along `j`.  Then `ρ = ρ₁ ∘ θ`. -/
theorem IsTriangularDecomposition.apply_eq_apply_of_isCutMap
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    (hρ : IsTriangularDecomposition lam τ ρ) (hρ₁ : IsTriangularDecomposition lam₁ τ ρ₁)
    (hχ : lam.IsFaceMapFamily τ χ) (hχ₁ : lam₁.IsFaceMapFamily τ χ₁) (hj : IsCutMap j W)
    (hjχ : ∀ f d, j (χ₁ f d) = χ f d) {A : Set E} (hA : ∀ e ∈ A, ¬ lam.IsBoundaryEdge e)
    (hW : W = ⋃ e ∈ A, lam.edgeSet e) {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r}
    (hθ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
      θ (StatedSkein.mk o R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁)
    (z : StatedSkein o R r) : ρ z = ρ₁ (θ z) := by
  have := lam.finite_faces
  have := lam₁.t2Space
  obtain ⟨hsm, -, χ', hχ', -, hsum⟩ := hρ
  obtain rfl := hχ'.eq hχ
  obtain ⟨-, -, χ₁', hχ₁', -, hsum₁⟩ := hρ₁
  obtain rfl := hχ₁'.eq hχ₁
  suffices h : ρ.toLinearMap = ρ₁.toLinearMap ∘ₗ θ from LinearMap.congr_fun h z
  refine StatedSkein.linearMap_ext o R r fun K => ?_
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges hsm K
  rw [StatedSkein.mk_eq_of_isotopic hKK']
  have hKW : K'.IsWallTransverse W := hW ▸ hK'.isWallTransverse_biUnion_edgeSet hA
  change ρ (StatedSkein.mk o R r K') = ρ₁ (θ (StatedSkein.mk o R r K'))
  rw [hsum K' ((StatedTangle.isJointlyVerticallyTransverse_congr hχ'.range_cut).2 hK'),
    hθ K' hKW, IsTriangularDecomposition.finsum_lifts_eq_finsum_lifts hχ₁'.exists_eq
      (fun _ _ => hχ₁'.mem_boundary_of_mem_boundary) hjχ (fun _ _ => hj.eq_or_mem_boundary)
      (hj.lifts_nonempty hKW)]
  refine ((AddMonoidHom.map_finsum_mem _ ρ₁.toLinearMap.toAddMonoidHom
    (IsSplittingHom.finite_lifts j K')).trans ?_).symm
  exact finsum_mem_congr rfl fun K₁ hK₁ =>
    hsum₁ K₁ ((StatedTangle.isJointlyVerticallyTransverse_congr hχ₁'.range_cut).2
      (hj.isJointlyVerticallyTransverse_interiorEdges hχ' hχ₁' hjχ hA hW hK' (hK₁.1 ())))

end Skein
