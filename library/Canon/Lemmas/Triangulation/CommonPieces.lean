/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Triangulations with common pieces

Two triangulations of one space that contain a triangulated piece differ over it by a linear
map of the coordinates, and this map does not depend on the piece: it sends a vertex of the first
triangulation to the vertex of the second at the same point and the others to zero.

## Main definitions

* `TriangulationB.IsPiece`: a triangulated space inside a triangulation.

## Main results

* `TriangulationB.commonVertexMap_apply_of_mem_range`: over a common piece it is the change of
  the coordinates.
-/

open Set Function AbstractSimplicialComplex
open scoped Topology

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The linear map that carries the coordinate of every vertex of `T` to the vertices of `T'` at
the same point. -/
def commonVertexMap (T T' : TriangulationB X) :
    (Fin T.numVertices → ℝ) →ₗ[ℝ] Fin T'.numVertices → ℝ :=
  LinearMap.pi fun v' =>
    ∑ v, if T.vertex v = T'.vertex v' then LinearMap.proj v else 0

/-- Over a piece that both triangulations contain, the linear map of the common vertices is the
change of the coordinates from the first to the second. -/
theorem commonVertexMap_apply_of_mem_range {T T' : TriangulationB X} {Y : Type*}
    [TopologicalSpace Y] {S : TriangulationB Y} {j : Y → X}
    {g : Fin S.numVertices → Fin T.numVertices} {g' : Fin S.numVertices → Fin T'.numVertices}
    (hg : Injective g) (hg' : Injective g') (hmem : ∀ s ∈ S.faces, s.image g ∈ T.faces)
    (hmem' : ∀ s ∈ S.faces, s.image g' ∈ T'.faces)
    (h : ∀ (y : S.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph y' = j (S.toHomeomorph y))
    (h' : ∀ (y : S.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (g' v) = (y : Fin S.numVertices → ℝ) v) →
        T'.toHomeomorph y' = j (S.toHomeomorph y))
    (y : T.complex.stdRealization) (hy : T.toHomeomorph y ∈ range j) :
    commonVertexMap T T' (y : Fin T.numVertices → ℝ) =
      (T'.toHomeomorph.symm (T.toHomeomorph y) : Fin T'.numVertices → ℝ) := by
  classical
  obtain ⟨p, hp⟩ := hy
  obtain ⟨w, rfl⟩ := S.toHomeomorph.surjective p
  have hlift : ∀ {Z : Type _} [TopologicalSpace Z] {U : TriangulationB Z}
      {e : Fin S.numVertices → Fin U.numVertices}, Injective e →
      (∀ s ∈ S.faces, s.image e ∈ U.faces) → ∀ z : S.complex.stdRealization,
      ∃ z' : U.complex.stdRealization,
        ∀ v, (z' : Fin U.numVertices → ℝ) (e v) = (z : Fin S.numVertices → ℝ) v := by
    intro Z _ U e he hm z
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    exact ⟨⟨extend e z.1 0, mem_iUnion₂.2 ⟨_, hm s hs, extend_mem_closedFace he hzs⟩⟩,
      fun v => he.extend_apply _ _ v⟩
  obtain ⟨a, ha⟩ := hlift hg hmem w
  obtain ⟨b, hb⟩ := hlift hg' hmem' w
  have hya : y = a := T.toHomeomorph.injective (hp.symm.trans (h w a ha).symm)
  subst hya
  rw [show T'.toHomeomorph.symm (T.toHomeomorph y) = b from
    (Homeomorph.symm_apply_eq _).2 (hp.symm.trans (h' w b hb).symm)]
  have hy' := eq_extend_of_comp_eq hg w y ha
  have hvert : ∀ v, T.vertex (g v) = j (S.vertex v) ∧ T'.vertex (g' v) = j (S.vertex v) := by
    intro v
    exact ⟨h _ _ fun u => by simp [vertex_apply, hg.eq_iff],
      h' _ _ fun u => by simp [vertex_apply, hg'.eq_iff]⟩
  funext v'
  rw [eq_extend_of_comp_eq hg' w b hb, commonVertexMap, LinearMap.pi_apply,
    LinearMap.sum_apply]
  calc ∑ v, (if T.vertex v = T'.vertex v' then
          (LinearMap.proj v : (Fin T.numVertices → ℝ) →ₗ[ℝ] ℝ) else 0) y.1
      = ∑ u, if T.vertex (g u) = T'.vertex v' then w.1 u else 0 := by
        refine (Fintype.sum_of_injective g hg _ _ (fun v hv => ?_) fun u => ?_).symm
        · split_ifs
          · rw [LinearMap.proj_apply, hy', Function.extend_apply' _ _ _ (by simpa using hv)]
            rfl
          · rfl
        · rw [apply_ite (fun l : (Fin T.numVertices → ℝ) →ₗ[ℝ] ℝ => l y.1), LinearMap.proj_apply,
            ha, LinearMap.zero_apply]
    _ = ∑ u, if g' u = v' then w.1 u else 0 := Finset.sum_congr rfl fun u _ => if_congr
        (by rw [(hvert u).1, ← (hvert u).2, T'.vertex_injective.eq_iff]) rfl rfl
    _ = extend g' w.1 0 v' := by
        by_cases hv' : ∃ u, g' u = v'
        · obtain ⟨u, rfl⟩ := hv'
          rw [hg'.extend_apply]
          simp [hg'.eq_iff]
        · rw [Function.extend_apply' _ _ _ hv']
          exact Finset.sum_eq_zero fun u _ => if_neg fun hu => hv' ⟨u, hu⟩

/-- A triangulated space `Y` is a piece of `T` over `j`: the vertices of `Y` go injectively to
those of `T`, simplices to simplices, and points with the same coordinates to the images. -/
structure IsPiece (T : TriangulationB X) {Y : Type*} [TopologicalSpace Y] (S : TriangulationB Y)
    (j : Y → X) (g : Fin S.numVertices → Fin T.numVertices) : Prop where
  injective : Injective g
  mem : ∀ s ∈ S.faces, s.image g ∈ T.faces
  apply : ∀ (y : S.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin S.numVertices → ℝ) v) →
      T.toHomeomorph y' = j (S.toHomeomorph y)

variable {T T' : TriangulationB X} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  {S : TriangulationB Y} {j : Y → X} {g : Fin S.numVertices → Fin T.numVertices}
  {g' : Fin S.numVertices → Fin T'.numVertices}

/-- Over a common piece the map of the common vertices is the change of coordinates. -/
theorem IsPiece.commonVertexMap_apply (hg : T.IsPiece S j g) (hg' : T'.IsPiece S j g')
    (y : T.complex.stdRealization) (hy : T.toHomeomorph y ∈ range j) :
    commonVertexMap T T' (y : Fin T.numVertices → ℝ) =
      (T'.toHomeomorph.symm (T.toHomeomorph y) : Fin T'.numVertices → ℝ) :=
  commonVertexMap_apply_of_mem_range hg.injective hg'.injective hg.mem hg'.mem hg.apply hg'.apply
    y hy

/-- A piece of a piece is a piece. -/
theorem IsPiece.comp {U : TriangulationB Z} {i : Z → Y}
    {e : Fin U.numVertices → Fin S.numVertices} (hg : T.IsPiece S j g) (he : S.IsPiece U i e) :
    T.IsPiece U (j ∘ i) (g ∘ e) where
  injective := hg.injective.comp he.injective
  mem s hs := by
    classical
    rw [← Finset.image_image]
    exact hg.mem _ (he.mem s hs)
  apply y y' h := by
    classical
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    let z : S.complex.stdRealization := ⟨extend e y.1 0,
      mem_iUnion₂.2 ⟨_, he.mem s hs, extend_mem_closedFace he.injective hys⟩⟩
    rw [hg.apply z y' fun v => (apply_eq_of_comp_eq hg.injective he.injective y z y'
      (fun a => he.injective.extend_apply _ _ a) h v),
      he.apply y z fun a => he.injective.extend_apply _ _ a]
    rfl

/-- The first part of an amalgam is a piece of it. -/
theorem IsAmalgam.isPiece₀ {N : ℕ} {U : TriangulationB Z} {i : Fin N → Fin S.numVertices}
    {k : Fin N → Fin U.numVertices} {j' : Z → X} {g₁ : Fin U.numVertices → Fin T.numVertices}
    (h : IsAmalgam T j j' i k g g₁) : T.IsPiece S j g :=
  ⟨h.strictMono₀.injective, h.mem₀, h.apply₀⟩

/-- The second part of an amalgam is a piece of it. -/
theorem IsAmalgam.isPiece₁ {N : ℕ} {U : TriangulationB Z} {i : Fin N → Fin U.numVertices}
    {k : Fin N → Fin S.numVertices} {j' : Z → X} {g₀ : Fin U.numVertices → Fin T.numVertices}
    (h : IsAmalgam T j' j i k g₀ g) : T.IsPiece S j g :=
  ⟨h.strictMono₁.injective, h.mem₁, h.apply₁⟩

omit [TopologicalSpace Z] in
/-- A piece carried into the interior of the range of a closed embedding is still a
neighbourhood. -/
theorem range_comp_mem_nhds {Y' : Type*} [TopologicalSpace Y'] {σ : Y' → X} {i : Z → Y'}
    (hσ : Topology.IsEmbedding σ) {p : Y'} (hi : range i ∈ 𝓝 p) (hp : range σ ∈ 𝓝 (σ p)) :
    range (σ ∘ i) ∈ 𝓝 (σ p) := by
  rw [hσ.nhds_eq_comap, Filter.mem_comap] at hi
  obtain ⟨V, hV, hVi⟩ := hi
  refine Filter.mem_of_superset (Filter.inter_mem hV hp) ?_
  rintro _ ⟨hy, q, rfl⟩
  obtain ⟨r, hr⟩ := hVi hy
  exact ⟨r, congrArg σ hr⟩

end TriangulationB

end
