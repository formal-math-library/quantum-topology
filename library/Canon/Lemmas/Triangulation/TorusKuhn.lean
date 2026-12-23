/-
The torus of every dimension, triangulated by the Kuhn subdivision of the cubes of a grid.
-/
import Canon.Lemmas.Combinatorics.LayerCake
import Canon.Lemmas.Triangulation.TorusGrid

/-!
# The torus triangulated by cubes cut into simplices

The torus `ℝᵈ / ℤᵈ` is cut by the hyperplanes `x j = i / 3` into `3ᵈ` cubes.  The cube with
lowest vertex `b` has the vertices `b + 1_S`, for the sets `S` of coordinates, and is cut into the
simplices whose vertex sets are chains of such sets for inclusion.  The vertices are numbered by
`finFunctionFinEquiv`.

A point of the realisation has, for every coordinate, a weight at each of the three levels `i`;
the weights of one coordinate form a point of the boundary of a triangle, and the angles of these
points are the coordinates of the image in the torus.  A point is recovered from its weights by
the layer-cake decomposition (`LayerCake.IsChainWeight.eq_of_layerSum_eq`).

## Main definitions

* `TorusKuhn.complex d`: the complex.
* `TorusKuhn.homeomorph d`: the homeomorphism from its realisation onto the torus.
* `TorusKuhn.cubeAffine b`: the affine map which gives the homeomorphism on the cube of `b`.
* `TorusKuhn.IsCubePoint b w`: the vector `w` lives on the vertices of one simplex of that cube.

## Main results

* `TorusKuhn.homeomorph_eq`: the homeomorphism on a closed simplex.
* `TorusKuhn.homeomorph_smooth`: it is smooth on every closed simplex, with injective
  differential.
-/

open Set Topology
open scoped Manifold

namespace TorusKuhn

open AbstractSimplicialComplex Manifold.FlatTorus

variable {d : ℕ}

/-! ### The vertices -/

/-- The vertex with the levels `a`. -/
def vertexAt (a : Fin d → Fin 3) : Fin (3 ^ d) := finFunctionFinEquiv a

/-- The level of a vertex in the coordinate `j`. -/
def level (k : Fin (3 ^ d)) (j : Fin d) : Fin 3 := finFunctionFinEquiv.symm k j

/-- The levels of the vertex with the levels `a` are `a`. -/
theorem level_vertexAt (a : Fin d → Fin 3) : level (vertexAt a) = a :=
  finFunctionFinEquiv.symm_apply_apply a

/-- A vertex is determined by its levels. -/
theorem vertexAt_level (k : Fin (3 ^ d)) : vertexAt (level k) = k :=
  finFunctionFinEquiv.apply_symm_apply k

/-- The vertex `b + 1_S` of the cube with lowest vertex `b`. -/
def cubeVertex (b : Fin d → Fin 3) (S : Finset (Fin d)) : Fin (3 ^ d) :=
  vertexAt fun j => if j ∈ S then b j + 1 else b j

/-- The level of the vertex `b + 1_S` in the coordinate `j`. -/
theorem level_cubeVertex (b : Fin d → Fin 3) (S : Finset (Fin d)) (j : Fin d) :
    level (cubeVertex b S) j = if j ∈ S then b j + 1 else b j :=
  congrFun (level_vertexAt _) j

/-- The vertices of a cube are numbered by the sets of coordinates. -/
theorem cubeVertex_injective (b : Fin d → Fin 3) : Function.Injective (cubeVertex b) := by
  intro S T h
  ext j
  have h' := congrArg (fun k => level k j) h
  simp only [level_cubeVertex] at h'
  have key : b j + 1 ≠ b j := fin_three_add_one_ne (b j)
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp_all [eq_comm]

/-- A vector vanishes outside a chain of vertices of the cube with lowest vertex `b`. -/
structure IsCubePoint (b : Fin d → Fin 3) (w : Fin (3 ^ d) → ℝ) : Prop where
  /-- The vector vanishes outside the cube. -/
  exists_set : ∀ k, w k ≠ 0 → ∃ S, k = cubeVertex b S
  /-- The vertices at which it does not vanish form a chain. -/
  chain : ∀ S T, w (cubeVertex b S) ≠ 0 → w (cubeVertex b T) ≠ 0 → S ⊆ T ∨ T ⊆ S

/-- A vector that vanishes where a vector of a cube does is a vector of the cube. -/
theorem IsCubePoint.mono {b : Fin d → Fin 3} {w w' : Fin (3 ^ d) → ℝ} (hw : IsCubePoint b w)
    (h : ∀ k, w k = 0 → w' k = 0) : IsCubePoint b w' :=
  ⟨fun k hk => hw.exists_set k fun h0 => hk (h k h0),
    fun S T hS hT => hw.chain S T (fun h0 => hS (h _ h0)) fun h0 => hT (h _ h0)⟩

/-- A sum over the vertices of a function living on a cube is a sum over the sets of
coordinates. -/
theorem IsCubePoint.sum_eq {b : Fin d → Fin 3} {w : Fin (3 ^ d) → ℝ} (hw : IsCubePoint b w)
    {f : Fin (3 ^ d) → ℝ} (hf : ∀ k, w k = 0 → f k = 0) :
    ∑ k, f k = ∑ S, f (cubeVertex b S) := by
  classical
  rw [← Finset.sum_image (f := f) fun S _ T _ h => cubeVertex_injective b h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k ?_).symm
  by_contra hne
  obtain ⟨S, rfl⟩ := hw.exists_set k hne
  exact hk (Finset.mem_image_of_mem _ (Finset.mem_univ S))

/-! ### The complex -/

/-- The torus cut into cubes and simplices: the nonempty sets of vertices of one cube that form a
chain. -/
def complex (d : ℕ) : AbstractSimplicialComplex (Fin (3 ^ d)) where
  faces := {s | s.Nonempty ∧ ∃ b : Fin d → Fin 3, (∀ k ∈ s, ∃ S, k = cubeVertex b S) ∧
    ∀ S T, cubeVertex b S ∈ s → cubeVertex b T ∈ s → S ⊆ T ∨ T ⊆ S}
  isRelLowerSet_faces := fun s ⟨hs, b, hcube, hchain⟩ => ⟨hs, fun t hts ht =>
    ⟨ht, b, fun k hk => hcube k (hts hk), fun S T hS hT => hchain S T (hts hS) (hts hT)⟩⟩
  singleton_mem := fun k => by
    have hk : k = cubeVertex (level k) ∅ := by
      conv_lhs => rw [← vertexAt_level k]
      unfold cubeVertex
      simp
    refine ⟨Finset.singleton_nonempty k, level k, fun l hl => ⟨∅, ?_⟩, fun S T hS hT => ?_⟩
    · rw [Finset.mem_singleton.1 hl]
      exact hk
    · rw [cubeVertex_injective _ ((Finset.mem_singleton.1 hS).trans (Finset.mem_singleton.1 hT).symm)]
      exact Or.inl subset_rfl

/-- A vector that vanishes outside a simplex lives on the cube of the simplex. -/
theorem exists_isCubePoint_of_mem {s : Finset (Fin (3 ^ d))} (hs : s ∈ (complex d).faces) :
    ∃ b : Fin d → Fin 3, ∀ w : Fin (3 ^ d) → ℝ, (∀ k, k ∉ s → w k = 0) → IsCubePoint b w := by
  obtain ⟨-, b, hcube, hchain⟩ := hs
  refine ⟨b, fun w hw => ⟨fun k hk => hcube k ?_, fun S T hS hT => hchain S T ?_ ?_⟩⟩
  · by_contra h
    exact hk (hw k h)
  · by_contra h
    exact hS (hw _ h)
  · by_contra h
    exact hT (hw _ h)

/-- A point of the realisation lives on a cube. -/
theorem exists_isCubePoint {y : Fin (3 ^ d) → ℝ} (hy : y ∈ (complex d).stdRealization) :
    ∃ b, IsCubePoint b y := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
  obtain ⟨b, hb⟩ := exists_isCubePoint_of_mem hs
  exact ⟨b, hb y hys.2⟩

/-- A point of the standard simplex that lives on a cube is a point of the realisation. -/
theorem mem_realization_of_isCubePoint {b : Fin d → Fin 3} {y : Fin (3 ^ d) → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin (3 ^ d))) (hb : IsCubePoint b y) :
    y ∈ (complex d).stdRealization := by
  classical
  refine mem_iUnion₂.2 ⟨Finset.univ.filter fun k => y k ≠ 0, ?_, hy, fun k hk => ?_⟩
  · refine ⟨?_, b, fun k hk => hb.exists_set k (Finset.mem_filter.1 hk).2,
      fun S T hS hT => hb.chain S T (Finset.mem_filter.1 hS).2 (Finset.mem_filter.1 hT).2⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hy.2 one_ne_zero)
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  · by_contra h
    exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)

/-! ### The weights of the levels -/

/-- The weight of the level `i` in the coordinate `j`. -/
def weight (w : Fin (3 ^ d) → ℝ) (j : Fin d) (i : Fin 3) : ℝ :=
  ∑ k, if level k j = i then w k else 0

/-- The weights of a coordinate add up to the sum of all entries. -/
theorem sum_weight (w : Fin (3 ^ d) → ℝ) (j : Fin d) : ∑ i, weight w j i = ∑ k, w k := by
  unfold weight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The weights are additive. -/
theorem weight_add (w w' : Fin (3 ^ d) → ℝ) (j : Fin d) (i : Fin 3) :
    weight (w + w') j i = weight w j i + weight w' j i := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The weights commute with scalars. -/
theorem weight_smul (a : ℝ) (w : Fin (3 ^ d) → ℝ) (j : Fin d) (i : Fin 3) :
    weight (a • w) j i = a * weight w j i := by
  unfold weight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The weights depend continuously on the vector. -/
theorem continuous_weight (j : Fin d) : Continuous fun w : Fin (3 ^ d) → ℝ => weight w j :=
  continuous_pi fun i => continuous_finsetSum _ fun k _ => by
    by_cases h : level k j = i
    · simp only [h, if_true]; exact continuous_apply k
    · simp only [h, if_false]; exact continuous_const

/-- The weights of a point of the standard simplex form a point of the standard simplex. -/
theorem weight_mem_stdSimplex {y : Fin (3 ^ d) → ℝ} (hy : y ∈ stdSimplex ℝ (Fin (3 ^ d)))
    (j : Fin d) : weight y j ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hy.1 k; exact le_rfl],
    (sum_weight y j).trans hy.2⟩

/-- For a vector of the cube of `b`, the weight of the level `i` is the sum over the vertices of
the cube at this level. -/
theorem IsCubePoint.weight_eq {b : Fin d → Fin 3} {w : Fin (3 ^ d) → ℝ} (hw : IsCubePoint b w)
    (j : Fin d) (i : Fin 3) :
    weight w j i = ∑ S, if (if j ∈ S then b j + 1 else b j) = i then w (cubeVertex b S) else 0 := by
  unfold weight
  rw [hw.sum_eq (f := fun k => if level k j = i then w k else 0) fun k hk => by simp [hk]]
  exact Finset.sum_congr rfl fun S _ => by rw [level_cubeVertex]

/-- A vector of the cube of `b` has no weight at the level `b j + 2`. -/
theorem IsCubePoint.weight_add_two {b : Fin d → Fin 3} {w : Fin (3 ^ d) → ℝ}
    (hw : IsCubePoint b w) (j : Fin d) : weight w j (b j + 2) = 0 := by
  rw [hw.weight_eq]
  refine Finset.sum_eq_zero fun S _ => if_neg ?_
  split_ifs
  · exact (fin_three_add_two_ne_add_one (b j)).symm
  · exact (fin_three_add_two_ne (b j)).symm

/-- The weight of the level `b j + 1` is the sum over the sets that contain `j`. -/
theorem IsCubePoint.weight_add_one {b : Fin d → Fin 3} {w : Fin (3 ^ d) → ℝ}
    (hw : IsCubePoint b w) (j : Fin d) :
    weight w j (b j + 1) = ∑ S, if j ∈ S then w (cubeVertex b S) else 0 := by
  rw [hw.weight_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : j ∈ S <;> simp [h, (fin_three_add_one_ne (b j)).symm]

/-- The weights of a point of the realisation form a point of the boundary of a triangle. -/
theorem weight_mem_hollowTriangle {y : Fin (3 ^ d) → ℝ} (hy : y ∈ (complex d).stdRealization)
    (j : Fin d) : weight y j ∈ hollowTriangle.stdRealization := by
  obtain ⟨b, hb⟩ := exists_isCubePoint hy
  have hs := weight_mem_stdSimplex ((complex d).realization_subset_stdSimplex hy) j
  refine mem_hollowTriangle_of_eq_zero hs.1 ?_ (b j + 2) (hb.weight_add_two j)
  have h := hs.2
  rwa [Fin.sum_univ_three] at h

/-- A vector of a cube whose weights at the upper levels and whose sum vanish is zero. -/
theorem IsCubePoint.eq_zero {b : Fin d → Fin 3} {w : Fin (3 ^ d) → ℝ} (hw : IsCubePoint b w)
    (h : ∀ j, weight w j (b j + 1) = 0) (hsum : ∑ k, w k = 0) : w = 0 := by
  classical
  have hne : ∀ S : Finset (Fin d), S.Nonempty → w (cubeVertex b S) = 0 := by
    intro S hS
    by_contra hne
    refine hne (LayerCake.eq_zero_of_sum_chain_eq_zero
      (Finset.univ.filter fun T : Finset (Fin d) => T.Nonempty ∧ w (cubeVertex b T) ≠ 0)
      (fun T hT U hU => hw.chain T U (Finset.mem_filter.1 hT).2.2 (Finset.mem_filter.1 hU).2.2)
      (fun T hT => (Finset.mem_filter.1 hT).2.1) (fun T => w (cubeVertex b T)) (fun j => ?_) S
      (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS, hne⟩))
    refine Eq.trans ?_ ((hw.weight_add_one j).symm.trans (h j))
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
    split_ifs with hj
    · by_contra h0
      exact hT (Finset.mem_filter.2 ⟨Finset.mem_univ T, ⟨j, hj⟩, h0⟩)
    · rfl
  have hempty : w (cubeVertex b ∅) = 0 := by
    rw [hw.sum_eq (f := w) fun _ h => h, Finset.sum_eq_single ∅
      (fun S _ hS => hne S (Finset.nonempty_iff_ne_empty.2 hS))
      (fun h => absurd (Finset.mem_univ _) h)] at hsum
    exact hsum
  funext k
  by_contra hk
  obtain ⟨S, rfl⟩ := hw.exists_set k hk
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact hk hempty
  · exact hk (hne S hS)

/-- A point of a cube lives on the cube of every other lowest vertex `m` for which the weights of
the levels `m j + 2` vanish and those of the levels `m j` do not. -/
theorem IsCubePoint.change {b m : Fin d → Fin 3} {y : Fin (3 ^ d) → ℝ} (hy : IsCubePoint b y)
    (h0 : ∀ k, 0 ≤ y k) (hm : ∀ j, 0 < weight y j (m j)) (hm2 : ∀ j, weight y j (m j + 2) = 0) :
    IsCubePoint m y := by
  classical
  have hmb : ∀ j, m j = b j ∨ m j = b j + 1 := fun j => by
    rcases fin_three_cases (b j) (m j) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hy.weight_add_two j) (h ▸ hm j).ne'
  have hdeg : ∀ S, y (cubeVertex b S) ≠ 0 → ∀ j, m j ≠ b j → j ∈ S := fun S hS j hj => by
    by_contra hjS
    have h2 := hm2 j
    rw [(hmb j).resolve_left hj, fin_three_add_one_add_two] at h2
    refine hS (le_antisymm ?_ (h0 _))
    rw [← h2]
    have hle := Finset.single_le_sum (f := fun k => if level k j = b j then y k else 0)
      (fun k _ => by split_ifs <;> [exact h0 k; exact le_rfl]) (Finset.mem_univ (cubeVertex b S))
    rwa [level_cubeVertex, if_neg hjS, if_pos rfl] at hle
  let D : Finset (Fin d) := Finset.univ.filter fun j => m j ≠ b j
  have hrep : ∀ S, y (cubeVertex b S) ≠ 0 → cubeVertex b S = cubeVertex m (S \ D) := fun S hS => by
    unfold cubeVertex
    congr 1
    funext j
    by_cases hj : m j = b j
    · simp [D, hj]
    · have hjS := hdeg S hS j hj
      rw [if_pos hjS, if_neg (by simp [D, hj]), (hmb j).resolve_left hj]
  refine ⟨fun k hk => ?_, fun S T hS hT => ?_⟩
  · obtain ⟨S, rfl⟩ := hy.exists_set k hk
    exact ⟨S \ D, hrep S hk⟩
  · obtain ⟨S', hS'⟩ := hy.exists_set _ hS
    obtain ⟨T', hT'⟩ := hy.exists_set _ hT
    rw [hS'] at hS
    rw [hT'] at hT
    rw [cubeVertex_injective m (hS'.trans (hrep S' hS)),
      cubeVertex_injective m (hT'.trans (hrep T' hT))]
    exact (hy.chain S' T' hS hT).imp (fun h => Finset.sdiff_subset_sdiff h subset_rfl)
      fun h => Finset.sdiff_subset_sdiff h subset_rfl

/-- A point of the realisation is determined by its weights. -/
theorem eq_of_weight_eq {y y' : Fin (3 ^ d) → ℝ} (hy : y ∈ (complex d).stdRealization)
    (hy' : y' ∈ (complex d).stdRealization) (h : weight y = weight y') : y = y' := by
  classical
  choose m hm hm2 using fun j => exists_pos_of_mem_hollowTriangle (weight_mem_hollowTriangle hy j)
  obtain ⟨b, hb⟩ := exists_isCubePoint hy
  obtain ⟨b', hb'⟩ := exists_isCubePoint hy'
  have hs := (complex d).realization_subset_stdSimplex hy
  have hs' := (complex d).realization_subset_stdSimplex hy'
  have hc := hb.change hs.1 hm hm2
  have hc' := hb'.change hs'.1 (fun j => h ▸ hm j) fun j => h ▸ hm2 j
  let c : (Fin (3 ^ d) → ℝ) → Finset (Fin d) → ℝ := fun z S =>
    if S.Nonempty then z (cubeVertex m S) else 0
  have hmem : ∀ z S, c z S ≠ 0 → S.Nonempty ∧ z (cubeVertex m S) ≠ 0 := fun z S hne => by
    by_cases hS : S.Nonempty
    · exact ⟨hS, by simpa [c, hS] using hne⟩
    · simp [c, hS] at hne
  have hweight : ∀ z, IsCubePoint m z → (∀ k, 0 ≤ z k) → LayerCake.IsChainWeight (c z) ∧
      LayerCake.layerSum (c z) = fun j => weight z j (m j + 1) := fun z hz h0 => by
    refine ⟨⟨fun S => ?_, fun S hS => (hmem z S hS).1,
      fun S T hS hT => hz.chain S T (hmem z S hS).2 (hmem z T hT).2⟩, funext fun j => ?_⟩
    · show 0 ≤ if S.Nonempty then z (cubeVertex m S) else 0
      split_ifs <;> [exact h0 _; exact le_rfl]
    · rw [hz.weight_add_one, LayerCake.layerSum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs with hj
      · exact if_pos ⟨j, hj⟩
      · rfl
  obtain ⟨h1, h2⟩ := hweight y hc hs.1
  obtain ⟨h1', h2'⟩ := hweight y' hc' hs'.1
  have heq : c y = c y' := h1.eq_of_layerSum_eq h1' (by rw [h2, h2', h])
  have key : ∀ S : Finset (Fin d), S.Nonempty → y (cubeVertex m S) = y' (cubeVertex m S) :=
    fun S hS => by simpa [c, hS] using congrFun heq S
  have key0 : y (cubeVertex m ∅) = y' (cubeVertex m ∅) := by
    have e := hs.2.trans hs'.2.symm
    rw [hc.sum_eq (f := y) fun _ h => h, hc'.sum_eq (f := y') fun _ h => h,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at e
    rwa [Finset.sum_congr rfl fun S hS => key S
      (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS)), add_left_inj] at e
  funext k
  by_cases hk : ∃ S, k = cubeVertex m S
  · obtain ⟨S, rfl⟩ := hk
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact key0
    · exact key S hS
  · have e1 : y k = 0 := by_contra fun hne => hk (hc.exists_set k hne)
    have e2 : y' k = 0 := by_contra fun hne => hk (hc'.exists_set k hne)
    rw [e1, e2]

/-! ### The map to the torus -/

/-- The map from the realisation to the torus: its coordinates are the angles of the weights. -/
noncomputable def toTorus (y : (complex d).stdRealization) : Manifold.FlatTorus d :=
  proj (WithLp.toLp 2 fun j => hollowTriangleAngle (weight y.1 j))

/-- The map to the torus is continuous. -/
theorem continuous_toTorus : Continuous (toTorus : _ → Manifold.FlatTorus d) :=
  continuous_pi fun j => hollowTriangleToCircle.continuous.comp
    (Continuous.subtype_mk ((continuous_weight j).comp continuous_subtype_val)
      fun y : (complex d).stdRealization => weight_mem_hollowTriangle y.2 j)

/-- The affine map of the cube with lowest vertex `b`: its coordinate `j` is a third of `b j`
plus the weight of the level `b j + 1`. -/
noncomputable def cubeAffine (b : Fin d → Fin 3) (w : Fin (3 ^ d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => ((b j : ℕ) + weight w j (b j + 1)) / 3

/-- The value of the affine map of a cube. -/
theorem cubeAffine_apply (b : Fin d → Fin 3) (w : Fin (3 ^ d) → ℝ) (j : Fin d) :
    cubeAffine b w j = ((b j : ℕ) + weight w j (b j + 1)) / 3 := rfl

/-- On the points of a cube, the map to the torus is the affine map followed by the projection. -/
theorem toTorus_eq (y : (complex d).stdRealization) {b : Fin d → Fin 3}
    (hb : IsCubePoint b y.1) : toTorus y = proj (cubeAffine b y.1) := by
  have hy := (complex d).realization_subset_stdSimplex y.2
  unfold toTorus
  rw [proj_eq_proj_iff]
  intro j
  have h1 := angle_eq_angle_iff.1
    (angle_hollowTriangleAngle (weight_mem_stdSimplex hy j) (hb.weight_add_two j))
  rwa [hollowTriangleEdgeAngle_add_two] at h1

/-- The map to the torus is injective. -/
theorem toTorus_injective : Function.Injective (toTorus : _ → Manifold.FlatTorus d) := by
  intro y y' h
  refine Subtype.ext (eq_of_weight_eq y.2 y'.2 (funext fun j => ?_))
  have h1 : hollowTriangleToTorus ⟨weight y.1 j, weight_mem_hollowTriangle y.2 j⟩ =
      hollowTriangleToTorus ⟨weight y'.1 j, weight_mem_hollowTriangle y'.2 j⟩ :=
    funext fun _ => congrFun h j
  exact congrArg Subtype.val (hollowTriangleToTorus_injective h1)

/-- The map to the torus is surjective. -/
theorem toTorus_surjective : Function.Surjective (toTorus : _ → Manifold.FlatTorus d) := by
  classical
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  choose b s n hs0 hs1 hn using fun j => exists_fin_three_add (x j)
  obtain ⟨c, hc, hcs⟩ := LayerCake.exists_isChainWeight s hs0
  have hσ : ∑ S, c S ≤ 1 := by
    by_cases hne : ∃ S, c S ≠ 0
    · obtain ⟨j, -, hj⟩ := hc.exists_layerSum_eq_sum hne
      rw [← hj, hcs]
      exact hs1 j
    · push Not at hne
      simp [hne]
  have hc0 : c ∅ = 0 := by
    by_contra h0
    exact Finset.not_nonempty_empty (hc.nonempty ∅ h0)
  let a : Finset (Fin d) → ℝ := fun S => if S = ∅ then 1 - ∑ T, c T else c S
  let y : Fin (3 ^ d) → ℝ := fun k => ∑ S, if k = cubeVertex b S then a S else 0
  have hval : ∀ S, y (cubeVertex b S) = a S := fun S => by
    show ∑ T, (if cubeVertex b S = cubeVertex b T then a T else 0) = a S
    simp [(cubeVertex_injective b).eq_iff]
  have hb : IsCubePoint b y := by
    refine ⟨fun k hk => ?_, fun S T hS hT => ?_⟩
    · obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      exact ⟨S, by_contra fun h => hS (if_neg h)⟩
    · rw [hval] at hS hT
      rcases S.eq_empty_or_nonempty with rfl | hS'
      · exact Or.inl (Finset.empty_subset T)
      rcases T.eq_empty_or_nonempty with rfl | hT'
      · exact Or.inr (Finset.empty_subset S)
      simp only [a, Finset.nonempty_iff_ne_empty.1 hS', Finset.nonempty_iff_ne_empty.1 hT',
        if_false] at hS hT
      exact hc.chain S T hS hT
  have hy : y ∈ stdSimplex ℝ (Fin (3 ^ d)) := by
    refine ⟨fun k => Finset.sum_nonneg fun S _ => ?_, ?_⟩
    · split_ifs
      · show 0 ≤ if S = ∅ then 1 - ∑ T, c T else c S
        split_ifs
        exacts [sub_nonneg.2 hσ, hc.nonneg S]
      · exact le_rfl
    · rw [hb.sum_eq (f := y) fun _ h => h, Finset.sum_congr rfl fun S _ => hval S,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      have e : ∑ S ∈ Finset.univ.erase ∅, a S = ∑ S, c S := by
        rw [← Finset.add_sum_erase _ c (Finset.mem_univ ∅), hc0, zero_add]
        exact Finset.sum_congr rfl fun S hS => if_neg (Finset.ne_of_mem_erase hS)
      rw [e]
      exact sub_add_cancel _ _
  refine ⟨⟨y, mem_realization_of_isCubePoint hy hb⟩, ?_⟩
  rw [toTorus_eq _ hb, proj_eq_proj_iff]
  intro j
  refine ⟨-n j, ?_⟩
  have e : weight y j (b j + 1) = s j := by
    rw [hb.weight_add_one, ← hcs, LayerCake.layerSum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hj
    · rw [hval]
      exact if_neg (Finset.ne_empty_of_mem hj)
    · rfl
  rw [cubeAffine_apply, e, Int.cast_neg, ← hn j]
  ring

/-- The homeomorphism from the realisation onto the torus `ℝᵈ / ℤᵈ`. -/
noncomputable def homeomorph (d : ℕ) : (complex d).stdRealization ≃ₜ Manifold.FlatTorus d :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨toTorus_injective, toTorus_surjective⟩) continuous_toTorus

/-- The homeomorphism is the map `toTorus`. -/
theorem homeomorph_apply (y : (complex d).stdRealization) : homeomorph d y = toTorus y := rfl

/-! ### The homeomorphism on a closed simplex, and its derivatives -/

/-- The linear part of the affine map of a cube. -/
noncomputable def cubeLinear (b : Fin d → Fin 3) :
    (Fin (3 ^ d) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun j => weight v j (b j + 1) / 3
      map_add' := fun v w => by
        ext j
        simp [weight_add, add_div]
      map_smul' := fun a v => by
        ext j
        simp [weight_smul, mul_div_assoc] }

/-- The value of the linear part of the affine map of a cube. -/
theorem cubeLinear_apply (b : Fin d → Fin 3) (v : Fin (3 ^ d) → ℝ) (j : Fin d) :
    cubeLinear b v j = weight v j (b j + 1) / 3 := rfl

/-- The affine map of a cube is its linear part followed by a translation. -/
theorem cubeAffine_eq (b : Fin d → Fin 3) (w : Fin (3 ^ d) → ℝ) :
    cubeAffine b w = cubeLinear b w + WithLp.toLp 2 fun j => ((b j : ℕ) : ℝ) / 3 := by
  ext j
  show ((b j : ℕ) + weight w j (b j + 1)) / 3 = weight w j (b j + 1) / 3 + ((b j : ℕ) : ℝ) / 3
  ring

/-- The affine map of a cube has its linear part as derivative. -/
theorem hasFDerivAt_cubeAffine (b : Fin d → Fin 3) (y : Fin (3 ^ d) → ℝ) :
    HasFDerivAt (cubeAffine b) (cubeLinear b) y :=
  (((cubeLinear b).hasFDerivAt (x := y)).add_const _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => cubeAffine_eq b w)

/-- On a closed simplex, the linear part of the affine map of its cube is injective on the
tangent vectors. -/
theorem eq_zero_of_cubeLinear_eq_zero {b : Fin d → Fin 3} {v : Fin (3 ^ d) → ℝ}
    (hv : IsCubePoint b v) (hsum : ∑ k, v k = 0) (h : cubeLinear b v = 0) : v = 0 :=
  hv.eq_zero (fun j => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) h
    simpa [cubeLinear_apply] using this) hsum

/-- **The homeomorphism on a closed simplex**: it is the affine map of the cube of the simplex,
followed by the projection. -/
theorem homeomorph_eq {s : Finset (Fin (3 ^ d))} (hs : s ∈ (complex d).faces) :
    ∃ b : Fin d → Fin 3, (∀ w : Fin (3 ^ d) → ℝ, (∀ k, k ∉ s → w k = 0) → IsCubePoint b w) ∧
      ∀ y : (complex d).stdRealization, (y : Fin (3 ^ d) → ℝ) ∈ closedFace s →
        homeomorph d y = proj (cubeAffine b y) := by
  obtain ⟨b, hb⟩ := exists_isCubePoint_of_mem hs
  exact ⟨b, hb, fun y hy => toTorus_eq y (hb _ hy.2)⟩

/-- A derivative within a closed simplex, of a map which agrees there with the affine map of a
cube followed by the projection, takes a tangent vector to its image under the linear part. -/
theorem hasMFDerivWithinAt_apply {s : Finset (Fin (3 ^ d))} {b : Fin d → Fin 3}
    {g : (Fin (3 ^ d) → ℝ) → Manifold.FlatTorus d}
    (hg : ∀ w ∈ closedFace s, g w = proj (cubeAffine b w))
    {y : Fin (3 ^ d) → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin (3 ^ d) → ℝ) y →L[ℝ] TangentSpace (𝓡 d) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin (3 ^ d) → ℝ) (𝓡 d) g (closedFace s) y L)
    {v : Fin (3 ^ d) → ℝ} (hv : ∀ k, k ∉ s → v k = 0) (hsum : ∑ k, v k = 0) :
    L v = cubeLinear b v :=
  hasMFDerivWithinAt_closedFace_apply hL hg
    (hasFDerivAt_cubeAffine b y).hasFDerivWithinAt hy hv hsum

/-- **The homeomorphism is smooth on every closed simplex, with injective differential.** -/
theorem homeomorph_smooth (n : WithTop ℕ∞) {s : Finset (Fin (3 ^ d))}
    (hs : s ∈ (complex d).faces) :
    ∃ g : (Fin (3 ^ d) → ℝ) → Manifold.FlatTorus d,
      (∀ y : (complex d).stdRealization, (y : Fin (3 ^ d) → ℝ) ∈ closedFace s →
        g y = homeomorph d y) ∧
      ContMDiffOn 𝓘(ℝ, Fin (3 ^ d) → ℝ) (𝓡 d) n g (closedFace s) ∧
      ∀ y ∈ closedFace s,
        ∀ L : TangentSpace 𝓘(ℝ, Fin (3 ^ d) → ℝ) y →L[ℝ] TangentSpace (𝓡 d) (g y),
        HasMFDerivWithinAt 𝓘(ℝ, Fin (3 ^ d) → ℝ) (𝓡 d) g (closedFace s) y L →
        ∀ v : Fin (3 ^ d) → ℝ, (∀ k, k ∉ s → v k = 0) → ∑ k, v k = 0 → L v = 0 → v = 0 := by
  obtain ⟨b, hb, h1⟩ := homeomorph_eq hs
  have hsm : ContMDiff 𝓘(ℝ, Fin (3 ^ d) → ℝ) (𝓡 d) n
      (fun w : Fin (3 ^ d) → ℝ => proj (cubeAffine b w)) := by
    have h : ContDiff ℝ n (cubeAffine b) := by
      rw [funext (cubeAffine_eq b)]
      exact (cubeLinear b).contDiff.add contDiff_const
    exact (contMDiff_proj (d := d) n).comp h.contMDiff
  refine ⟨fun w => proj (cubeAffine b w), fun y hy => (h1 y hy).symm, hsm.contMDiffOn,
    fun y hy L hL v hv hsum hLv => ?_⟩
  refine eq_zero_of_cubeLinear_eq_zero (hb v hv) hsum ?_
  rw [← hasMFDerivWithinAt_apply (fun _ _ => rfl) hy hL hv hsum]
  exact hLv

end TorusKuhn
