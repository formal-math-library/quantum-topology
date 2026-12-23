/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.PlusNormalPart
import Canon.Lemmas.Skein.Cut.PiecesWall
import Canon.Lemmas.Surface.Cut.InteriorEdges

/-!
# The parts of a plus normal tangle cut along inner edges

Let a triangulated surface `S` be cut along some of its inner edges by a cut map
`j : S_c → S` (`Skein.IsCutMap`), and let `i : S₀ → S_c` be the inclusion of a summand of the
cut surface, itself triangulated, such that `j ∘ i` carries the faces of `S₀` to faces of `S`.
If a stated tangle `K` of `S` is plus normal (`Skein.IsPlusNormal`), then every stated tangle
of `S₀` whose bands are the preimage of the bands of `K`, with any states on its ends, is plus
normal: this is `Skein.IsPlusNormal.of_eq_preimage`, the vertical transversality to the inner
edges of `S₀` being inherited from `K` through the cut.

## Main statement

* `Skein.IsPlusNormal.of_isCutMap_comp`: the part in a summand of the cut surface of a plus
  normal tangle is plus normal.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v v₀ t t₀

namespace Skein

variable {S S₁ S₀ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [T2Space S₁] [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀] {F : Type v} {E : Type t}
  {F₀ : Type v₀} {E₀ : Type t₀} {lam : IdealTriangulation S F E}
  {lam₀ : IdealTriangulation S₀ F₀ E₀} {χ : F → ModelTriangle.{u} → S}
  {χ₀ : F₀ → ModelTriangle.{u} → S₀}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of the model triangle which the characteristic map of a face sends to an edge lies
on a side of the triangle which goes to that edge. -/
theorem exists_mem_edgeSet_of_apply_mem_edgeSet
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {f : F} {d : ModelTriangle.{u}}
    {e : E} (hd : χ f d ∈ lam.edgeSet e) :
    ∃ k, d ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧ lam.side f k = e := by
  obtain ⟨x, rfl⟩ :=
    (IdealTriangulation.isHomeomorph_faceMap_unit ModelTriangle.triangulation.{u}).surjective d
  rw [hχ f x] at hd
  have hpos : ¬ ∀ i, 0 < (x : Fin 3 → ℝ) i := fun hpos =>
    lam.faceMap_notMem_edgeSet_of_pos hpos e hd
  obtain ⟨i, hi⟩ := not_forall.1 hpos
  have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm (not_lt.1 hi) (idealTriangle_nonneg x.2 i)
  have hi3 : i + 1 + 2 = i := by
    fin_cases i <;> rfl
  have hx : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by rw [hi3]; exact hi0
  refine ⟨i + 1, ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet hx, ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) (lam.faceMap_mem_edgeSet hx) hd

/-- **The part in a summand of the cut surface of a plus normal tangle is plus normal.**  Let
`j : S₁ → S` cut the triangulated surface `S` along the wall `W`, the union of the inner edges
with labels in `w`, and let `i : S₀ → S₁` be the inclusion of a summand of the cut surface
whose boundary points are exactly the points that go to boundary points.  Let `S₀` be
triangulated so that `j ∘ i` carries the face `f` to the face `φ f` of `S`, characteristic maps
being kept, with the map `ψ` of the labels of the edges, every inner edge `e` of `S₀` going to
an inner edge of `S` outside the wall which is the image of no other edge.  If the stated
tangle `K` of `S` is plus normal of type `ν`, every stated tangle `K₀` of `S₀` whose bands are
the preimage of the bands of `K` is plus normal, of a type `ν₀` with the same total numbers of
points on the edges as `ν`; on a boundary edge the difference of the two numbers of `ν₀` is the
state sum of `K₀`. -/
theorem IsPlusNormal.of_isCutMap_comp
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hχ₀ : lam₀.IsFaceMapFamily ModelTriangle.triangulation.{u} χ₀)
    {j : S₁ → S} {W : Set S} (hj : IsCutMap j W)
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {i : S₀ → S₁}
    {r : S₁ → S₀} (hi : IsSummand o₀ o₁ i r)
    (hb : i ⁻¹' (𝓡∂ 2).boundary S₁ = (𝓡∂ 2).boundary S₀)
    {w : Set E} (hw : ∀ e ∈ w, ¬ lam.IsBoundaryEdge e) (hW : ⋃ e ∈ w, lam.edgeSet e = W)
    {φ : F₀ → F} {ψ : E₀ → E} (hJ : ∀ f d, j (i (χ₀ f d)) = χ (φ f) d)
    (hψ : ∀ f k, ψ (lam₀.side f k) = lam.side (φ f) k)
    (hint : ∀ e, ¬ lam₀.IsBoundaryEdge e →
      ¬ lam.IsBoundaryEdge (ψ e) ∧ ψ e ∉ w ∧ ∀ e', ψ e' = ψ e → e' = e)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {ν : E → ℕ × ℕ} (hK : IsPlusNormal lam χ K ν)
    {K₀ : StatedSurfaceTangle (𝓡∂ 2) S₀} (hB : K₀.1.1 = Prod.map (j ∘ i) id ⁻¹' K.1.1) :
    ∃ ν₀ : E₀ → ℕ × ℕ, IsPlusNormal lam₀ χ₀ K₀ ν₀ ∧
      (∀ e, (ν₀ e).1 + (ν₀ e).2 = (ν (ψ e)).1 + (ν (ψ e)).2) ∧
      ∀ e, lam₀.IsBoundaryEdge e →
        K₀.stateSum (lam₀.edgeSet e) = ((ν₀ e).1 : ℤ) - (ν₀ e).2 := by
  have := lam.finite_edges
  refine IsPlusNormal.of_eq_preimage hχ₀ (J := j ∘ i) hJ hψ hK hB ?_
  -- the wall as a union of members of the family of the inner edges
  have hW' : ⋃ k : w, lam.edgeSet ((⟨k.1, hw k.1 k.2⟩ : {e : E // ¬ lam.IsBoundaryEdge e}) : E) =
      W := by
    rw [← hW, biUnion_eq_iUnion]
  have htr := hj.isJointlyVerticallyTransverse_comp_of_eq_preimage hi hb
    (c := fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1)
    (A := fun k : w => ⟨k.1, hw k.1 k.2⟩) hW' (fun k => lam.isClosed_edgeSet k.1)
    (fun k k' hkk => lam.edgeSet_disjoint fun hval => hkk (Subtype.ext hval))
    (fun k => (lam.isConnected_edgeSet k.1).isPreconnected) hK.1 hB
  refine htr.of_range_subset ?_
  rintro _ ⟨⟨e, he⟩, rfl⟩
  obtain ⟨hψe, hew, hinj⟩ := hint e he
  have hdisW : Disjoint (lam.edgeSet (ψ e)) W := by
    rw [← hW, disjoint_iUnion₂_right]
    exact fun e' he' => lam.edgeSet_disjoint fun h => hew (h ▸ he')
  refine ⟨⟨⟨ψ e, hψe⟩, hdisW, IdealTriangulation.disjoint_edgeSet_boundary hψe⟩, ?_⟩
  change (j ∘ i) ⁻¹' lam.edgeSet (ψ e) = lam₀.edgeSet e
  ext x
  constructor
  · intro hx
    obtain ⟨f, d, rfl⟩ := hχ₀.exists_eq x
    have hx' : χ (φ f) d ∈ lam.edgeSet (ψ e) := by
      rw [← hJ f d]
      exact hx
    obtain ⟨k, hdk, hk⟩ := exists_mem_edgeSet_of_apply_mem_edgeSet hχ hx'
    have hek : lam₀.side f k = e := hinj _ ((hψ f k).trans hk)
    rw [← hek, ← hχ₀.image_edgeSet f k]
    exact mem_image_of_mem _ hdk
  · intro hx
    obtain ⟨f, k, hfk⟩ := lam₀.side_surjective e
    rw [← hfk, ← hχ₀.image_edgeSet f k] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    change j (i (χ₀ f d)) ∈ lam.edgeSet (ψ e)
    rw [hJ f d, ← hfk, hψ f k, ← hχ.image_edgeSet (φ f) k]
    exact mem_image_of_mem _ hd

end Skein
