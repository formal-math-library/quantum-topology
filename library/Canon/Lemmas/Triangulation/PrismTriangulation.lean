/-
The prism over a triangulation, as a triangulation of the product with the unit interval.
-/
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.Realization

/-!
# The prism over a triangulation

Let `T` be a triangulation of a space `X` with the vertices `0, …, n - 1`.  The prism over `T` is
the triangulation of the cylinder `X × [0, 1]` with the `2 n` vertices `a⁰` (the bottom copies,
numbered first) and `a¹` (the top copies), whose simplices are the sets
`{a₀⁰, …, aᵢ⁰, aⱼ¹, …, a_d¹}` with `a₀ < ⋯ < aᵢ ≤ aⱼ < ⋯ < a_d` vertices of a simplex of `T`.
Over a `d`-simplex of `T` these are the `d + 1` simplices `a₀⁰ … aᵢ⁰ aᵢ¹ … a_d¹` of the usual
decomposition of the prism `Δ^d × [0, 1]`, and their faces.

A point of the realisation of the prism, with weights `z` on the `2 n` vertices, goes to the
point of the realisation of `T` with the weights `z (a⁰) + z (a¹)`, at the height `∑ z (a¹)`.
This map is a continuous bijection, so a homeomorphism.  Conversely the point over `x` at the
height `t` is found by stacking the weights of `x` in the order of the vertices: the part of the
stack below the level `1 - t` is the bottom layer, the rest is the top layer.

## Main definitions and results

* `TriangulationB.prismFaces`, `TriangulationB.prismComplex`: the simplices of the prism.
* `TriangulationB.prismMap`, `TriangulationB.bijective_prismMap`, `TriangulationB.prismHomeomorph`:
  the realisation of the prism is the product of the realisation of `T` with the unit interval.
* `TriangulationB.prismTriangulation`: the prism as a triangulation of `X × [0, 1]`.
* `TriangulationB.prismTriangulation_toSingular_castAdd`,
  `TriangulationB.prismTriangulation_toSingular_natAdd`: the bottom and the top copy of a simplex
  of `T` are the simplex at height `0` and at height `1`.
-/

namespace TriangulationB

open AbstractSimplicialComplex

section Clamp

variable {n : ℕ}

/-- The sum of the first `m` values of a function on `Fin n`, the values beyond `n` counting as
zero. -/
noncomputable def partialSum (x : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, if h : k < n then x ⟨k, h⟩ else 0

/-- The empty partial sum is zero. -/
theorem partialSum_zero (x : Fin n → ℝ) : partialSum x 0 = 0 :=
  Finset.sum_range_zero _

/-- The partial sums add one value at a time. -/
theorem partialSum_succ (x : Fin n → ℝ) (i : Fin n) :
    partialSum x (i + 1) = partialSum x i + x i := by
  rw [partialSum, Finset.sum_range_succ, dif_pos i.isLt]
  rfl

/-- The last partial sum is the sum of all values. -/
theorem partialSum_self (x : Fin n → ℝ) : partialSum x n = ∑ i, x i := by
  rw [partialSum, ← Fin.sum_univ_eq_sum_range (fun k => if h : k < n then x ⟨k, h⟩ else 0) n]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]

/-- The partial sums of non-negative values increase. -/
theorem partialSum_mono {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (h : a ≤ b) :
    partialSum x a ≤ partialSum x b := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => ?_
  split_ifs
  · exact hx _
  · exact le_rfl

/-- The part of the `i`-th value that lies below the level `r`, when the values are stacked in
order. -/
noncomputable def lowerPart (x : Fin n → ℝ) (r : ℝ) (i : Fin n) : ℝ :=
  max 0 (min (x i) (r - partialSum x i))

/-- The part below a level is non-negative. -/
theorem lowerPart_nonneg (x : Fin n → ℝ) (r : ℝ) (i : Fin n) : 0 ≤ lowerPart x r i :=
  le_max_left _ _

/-- The part of a non-negative value below a level is at most the value. -/
theorem lowerPart_le {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (r : ℝ) (i : Fin n) :
    lowerPart x r i ≤ x i :=
  max_le (hx i) (min_le_left _ _)

/-- The part of the `i`-th value below the level `r` is the increase, from the `i`-th partial sum
to the next, of the partial sum cut off at `r`. -/
theorem lowerPart_eq_sub {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (r : ℝ) (i : Fin n) :
    lowerPart x r i = min (partialSum x (i + 1)) r - min (partialSum x i) r := by
  rw [lowerPart, partialSum_succ]
  rcases le_total r (partialSum x i) with h | h
  · rw [min_eq_right h, min_eq_right (h.trans (le_add_of_nonneg_right (hx i))), sub_self]
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 h))
  · rw [min_eq_left h, max_eq_right (le_min (hx i) (sub_nonneg.2 h)), ← min_sub_sub_right,
      add_sub_cancel_left]

/-- The parts below a level `r` between `0` and the total add up to `r`. -/
theorem sum_lowerPart {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ ∑ i, x i) : ∑ i, lowerPart x r i = r := by
  rw [Finset.sum_congr rfl fun i _ => lowerPart_eq_sub hx r i,
    Fin.sum_univ_eq_sum_range (fun m => min (partialSum x (m + 1)) r - min (partialSum x m) r) n,
    Finset.sum_range_sub (fun m => min (partialSum x m) r), partialSum_self, partialSum_zero,
    min_eq_right h1, min_eq_left h0, sub_zero]

/-- If a part of the `i`-th value lies below the level, the `i`-th partial sum is below it. -/
theorem lowerPart_ne_zero {x : Fin n → ℝ} {r : ℝ} {i : Fin n} (h : lowerPart x r i ≠ 0) :
    partialSum x i < r := by
  by_contra hr
  exact h (max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 (not_lt.1 hr))))

/-- If a part of the `i`-th value lies above the level, the next partial sum is above it. -/
theorem lowerPart_ne_self {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ} {i : Fin n}
    (h : lowerPart x r i ≠ x i) : r < partialSum x (i + 1) := by
  by_contra hr
  rw [partialSum_succ, not_lt] at hr
  refine h ?_
  rw [lowerPart, min_eq_left (le_sub_iff_add_le'.2 hr)]
  exact max_eq_right (hx i)

end Clamp

section PrismComplex

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The vertex of `T` over which a vertex of the prism lies: the bottom and the top copy of a
vertex both lie over it. -/
def prismProj (n : ℕ) (k : Fin (n + n)) : Fin n :=
  Fin.addCases (motive := fun _ => Fin n) id id k

/-- The bottom copy of a vertex lies over it. -/
theorem prismProj_castAdd (n : ℕ) (i : Fin n) : prismProj n (Fin.castAdd n i) = i :=
  Fin.addCases_left i

/-- The top copy of a vertex lies over it. -/
theorem prismProj_natAdd (n : ℕ) (i : Fin n) : prismProj n (Fin.natAdd n i) = i :=
  Fin.addCases_right i

/-- The simplices of the prism over a triangulation `T`: the sets of bottom copies of vertices
in `A` and top copies of vertices in `B`, where `A ∪ B` is a simplex of `T` and no element of `B`
comes before an element of `A`. -/
def prismFaces : Set (Finset (Fin (T.numVertices + T.numVertices))) :=
  {s | s.image (prismProj T.numVertices) ∈ T.faces ∧
    ∀ a b : Fin T.numVertices, Fin.natAdd T.numVertices a ∈ s →
      Fin.castAdd T.numVertices b ∈ s → b ≤ a}

/-- The prism over a triangulation as one of Mathlib's abstract simplicial complexes. -/
def prismComplex : AbstractSimplicialComplex (Fin (T.numVertices + T.numVertices)) where
  faces := T.prismFaces
  isRelLowerSet_faces := fun s hs =>
    ⟨Finset.image_nonempty.1 (T.nonempty_of_mem _ hs.1), fun t hts ht =>
      ⟨T.down_closed _ hs.1 _ (Finset.image_subset_image hts) (ht.image _),
        fun a b ha hb => hs.2 a b (hts ha) (hts hb)⟩⟩
  singleton_mem := fun v =>
    ⟨by rw [Finset.image_singleton]; exact T.singleton_mem _, fun a b ha hb =>
      absurd ((Finset.mem_singleton.1 hb).trans (Finset.mem_singleton.1 ha).symm)
        (castAdd_ne_natAdd b a)⟩

end PrismComplex

section PrismMap

variable {n : ℕ}

/-- The sum of the bottom and the top layer of a point of the prism. -/
def prismBase (z : Fin (n + n) → ℝ) (i : Fin n) : ℝ :=
  z (Fin.castAdd n i) + z (Fin.natAdd n i)

/-- The total weight of the top layer of a point of the prism. -/
def prismHeight (z : Fin (n + n) → ℝ) : ℝ :=
  ∑ i, z (Fin.natAdd n i)

/-- The sum of the two layers has the same total weight as the point. -/
theorem sum_prismBase (z : Fin (n + n) → ℝ) : ∑ i, prismBase z i = ∑ k, z k := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

/-- A point with non-negative coordinates whose top weights do not come before its bottom
weights is determined by the sum of its layers and its height: if the bottom weight of the
first differs from that of the second at some vertex, it is not the larger one at the first such
vertex. -/
theorem prism_not_lt {z z' : Fin (n + n) → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hO' : ∀ a b : Fin n, z' (Fin.natAdd n a) ≠ 0 → z' (Fin.castAdd n b) ≠ 0 → b ≤ a)
    (hx : ∀ i, prismBase z i = prismBase z' i) (ht : prismHeight z = prismHeight z')
    (i : Fin n) (hlt : ∀ j < i, z (Fin.castAdd n j) = z' (Fin.castAdd n j)) :
    ¬ z' (Fin.castAdd n i) < z (Fin.castAdd n i) := by
  intro hi
  have htop : z' (Fin.natAdd n i) ≠ 0 := by
    have h := hx i
    unfold prismBase at h
    have h0 := hz (Fin.natAdd n i)
    intro h'
    rw [h', add_zero] at h
    linarith
  have hδ : ∀ b, 0 ≤ z (Fin.castAdd n b) - z' (Fin.castAdd n b) := by
    intro b
    rcases lt_trichotomy b i with hb | hb | hb
    · rw [hlt b hb, sub_self]
    · rw [hb]
      exact sub_nonneg.2 hi.le
    · have h0 : z' (Fin.castAdd n b) = 0 := by
        by_contra h
        exact absurd (hO' i b htop h) (not_le.2 hb)
      rw [h0, sub_zero]
      exact hz _
  have hsum : ∑ b, (z (Fin.castAdd n b) - z' (Fin.castAdd n b)) = 0 := by
    have h1 := sum_prismBase z
    have h2 := sum_prismBase z'
    rw [Finset.sum_congr rfl fun i _ => hx i, h2, Fin.sum_univ_add z', Fin.sum_univ_add z] at h1
    unfold prismHeight at ht
    rw [Finset.sum_sub_distrib]
    linarith
  have hle := Finset.single_le_sum (f := fun b => z (Fin.castAdd n b) - z' (Fin.castAdd n b))
    (fun b _ => hδ b) (Finset.mem_univ i)
  rw [hsum] at hle
  exact absurd (sub_pos.2 hi) (not_lt.2 hle)

/-- A point with non-negative coordinates whose top weights do not come before its bottom
weights is determined by the sum of its layers and its height. -/
theorem prism_eq_of_base_eq {z z' : Fin (n + n) → ℝ} (hz : ∀ k, 0 ≤ z k) (hz' : ∀ k, 0 ≤ z' k)
    (hO : ∀ a b : Fin n, z (Fin.natAdd n a) ≠ 0 → z (Fin.castAdd n b) ≠ 0 → b ≤ a)
    (hO' : ∀ a b : Fin n, z' (Fin.natAdd n a) ≠ 0 → z' (Fin.castAdd n b) ≠ 0 → b ≤ a)
    (hx : ∀ i, prismBase z i = prismBase z' i) (ht : prismHeight z = prismHeight z') :
    z = z' := by
  have hbot : ∀ i, z (Fin.castAdd n i) = z' (Fin.castAdd n i) := by
    by_contra h
    rw [not_forall] at h
    have hne : (Finset.univ.filter fun i => z (Fin.castAdd n i) ≠ z' (Fin.castAdd n i)).Nonempty :=
      h.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
    have hmem := Finset.min'_mem _ hne
    have hmin : ∀ j < Finset.min' _ hne, z (Fin.castAdd n j) = z' (Fin.castAdd n j) := by
      intro j hj
      by_contra hj'
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj'⟩))
        (not_le.2 hj)
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 hmem).2 with hlt | hgt
    · exact prism_not_lt hz' hO (fun i => (hx i).symm) ht.symm _
        (fun j hj => (hmin j hj).symm) hlt
    · exact prism_not_lt hz hO' hx ht _ hmin hgt
  funext k
  induction k using Fin.addCases with
  | left i => exact hbot i
  | right i =>
    have h := hx i
    unfold prismBase at h
    rw [hbot i] at h
    exact add_left_cancel h

/-- The sum of the two layers of a point of a closed face lies in the closed face of the vertices
under the face. -/
theorem prismBase_mem_closedFace {s : Finset (Fin (n + n))} {z : Fin (n + n) → ℝ}
    (hz : z ∈ closedFace s) : prismBase z ∈ closedFace (s.image (prismProj n)) := by
  refine ⟨⟨fun i => add_nonneg (hz.1.1 _) (hz.1.1 _), (sum_prismBase z).trans hz.1.2⟩,
    fun i hi => ?_⟩
  have h1 : Fin.castAdd n i ∉ s := fun h =>
    hi (Finset.mem_image.2 ⟨_, h, prismProj_castAdd n i⟩)
  have h2 : Fin.natAdd n i ∉ s := fun h =>
    hi (Finset.mem_image.2 ⟨_, h, prismProj_natAdd n i⟩)
  unfold prismBase
  rw [hz.2 _ h1, hz.2 _ h2, add_zero]

/-- The height of a point of the standard simplex lies in the unit interval. -/
theorem prismHeight_mem_Icc {z : Fin (n + n) → ℝ} (hz : z ∈ stdSimplex ℝ (Fin (n + n))) :
    prismHeight z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => hz.1 _, ?_⟩
  have h := hz.2
  rw [Fin.sum_univ_add] at h
  have h0 : 0 ≤ ∑ i, z (Fin.castAdd n i) := Finset.sum_nonneg fun i _ => hz.1 _
  unfold prismHeight
  linarith

/-- The point of the prism with a given sum of layers `x` and height `t`: the weights `x` are
stacked in the order of the vertices, and the part below the level `1 - t` goes to the bottom
layer. -/
noncomputable def prismPoint (x : Fin n → ℝ) (t : ℝ) : Fin (n + n) → ℝ :=
  Fin.append (lowerPart x (1 - t)) fun i => x i - lowerPart x (1 - t) i

/-- The weights of the point over non-negative weights are non-negative. -/
theorem prismPoint_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (t : ℝ) (k : Fin (n + n)) :
    0 ≤ prismPoint x t k := by
  unfold prismPoint
  induction k using Fin.addCases with
  | left i => rw [Fin.append_left]; exact lowerPart_nonneg x _ i
  | right i => rw [Fin.append_right]; exact sub_nonneg.2 (lowerPart_le hx _ i)

/-- The two layers of the point over `x` add up to `x`. -/
theorem prismBase_prismPoint (x : Fin n → ℝ) (t : ℝ) : prismBase (prismPoint x t) = x := by
  funext i
  unfold prismBase prismPoint
  rw [Fin.append_left, Fin.append_right, add_sub_cancel]

/-- The point over `x` at the height `t` has height `t`. -/
theorem prismHeight_prismPoint {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : prismHeight (prismPoint x t) = t := by
  unfold prismHeight prismPoint
  simp only [Fin.append_right]
  rw [Finset.sum_sub_distrib, h1,
    sum_lowerPart hx (sub_nonneg.2 ht.2) (by rw [h1]; exact sub_le_self 1 ht.1)]
  ring

/-- The top weights of the point over `x` at a given height do not come before its bottom
weights. -/
theorem prismPoint_order {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (t : ℝ) (a b : Fin n)
    (ha : prismPoint x t (Fin.natAdd n a) ≠ 0) (hb : prismPoint x t (Fin.castAdd n b) ≠ 0) :
    b ≤ a := by
  unfold prismPoint at ha hb
  rw [Fin.append_right] at ha
  rw [Fin.append_left] at hb
  by_contra hab
  have h1 := lowerPart_ne_zero hb
  have h2 := lowerPart_ne_self hx (fun h => ha (by rw [h, sub_self]))
  have h3 := partialSum_mono hx (show (a : ℕ) + 1 ≤ b from not_le.1 hab)
  linarith

end PrismMap

section Prism

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The top weights of a point of the prism do not come before its bottom weights. -/
theorem prism_order {z : Fin (T.numVertices + T.numVertices) → ℝ}
    (hz : z ∈ T.prismComplex.stdRealization) (a b : Fin T.numVertices)
    (ha : z (Fin.natAdd T.numVertices a) ≠ 0) (hb : z (Fin.castAdd T.numVertices b) ≠ 0) :
    b ≤ a := by
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
  exact hs.2 a b (mem_of_mem_closedFace_of_ne_zero hzs ha)
    (mem_of_mem_closedFace_of_ne_zero hzs hb)

/-- The map from the realisation of the prism to the product of the realisation of the
triangulation with the unit interval: the sum of the two layers, and the weight of the top
layer. -/
noncomputable def prismMap (z : T.prismComplex.stdRealization) :
    T.complex.stdRealization × unitInterval :=
  (⟨prismBase z.1, by
      obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 z.2
      exact Set.mem_iUnion₂.2 ⟨_, hs.1, prismBase_mem_closedFace hzs⟩⟩,
    ⟨prismHeight z.1, prismHeight_mem_Icc (T.prismComplex.realization_subset_stdSimplex z.2)⟩)

/-- The map from the realisation of the prism is continuous. -/
theorem continuous_prismMap : Continuous T.prismMap := by
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    (Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _)
  · exact ((continuous_apply _).comp continuous_subtype_val).add
      ((continuous_apply _).comp continuous_subtype_val)
  · exact (continuous_apply _).comp continuous_subtype_val

/-- The map from the realisation of the prism to the product of the realisation of the
triangulation with the unit interval is a bijection. -/
theorem bijective_prismMap : Function.Bijective T.prismMap := by
  constructor
  · intro z z' h
    have hz := T.prismComplex.realization_subset_stdSimplex z.2
    have hz' := T.prismComplex.realization_subset_stdSimplex z'.2
    refine Subtype.ext (prism_eq_of_base_eq hz.1 hz'.1 (T.prism_order z.2) (T.prism_order z'.2)
      (fun i => congrFun (congrArg (fun p => (p.1 : Fin T.numVertices → ℝ)) h) i)
      (congrArg (fun p => (p.2 : ℝ)) h))
  · rintro ⟨⟨x, hx⟩, ⟨t, ht⟩⟩
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    have hx0 : ∀ i, 0 ≤ x i := hxs.1.1
    have hsum : ∑ k, prismPoint x t k = 1 := by
      rw [← sum_prismBase, prismBase_prismPoint]
      exact hxs.1.2
    classical
    have hmem : prismPoint x t ∈ T.prismComplex.stdRealization := by
      refine Set.mem_iUnion₂.2 ⟨Finset.univ.filter fun k => prismPoint x t k ≠ 0, ⟨?_, ?_⟩,
        ⟨fun k => prismPoint_nonneg hx0 t k, hsum⟩, fun k hk => ?_⟩
      · refine T.down_closed s hs _ (fun i hi => ?_) ?_
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
          have hk' := (Finset.mem_filter.1 hk).2
          refine mem_of_mem_closedFace_of_ne_zero hxs fun h0 => hk' ?_
          have hb := congrFun (prismBase_prismPoint x t) (prismProj T.numVertices k)
          rw [h0] at hb
          unfold prismBase at hb
          have h1 := prismPoint_nonneg hx0 t (Fin.castAdd _ (prismProj T.numVertices k))
          have h2 := prismPoint_nonneg hx0 t (Fin.natAdd _ (prismProj T.numVertices k))
          induction k using Fin.addCases with
          | left i =>
            rw [prismProj_castAdd] at hb h1 h2
            linarith
          | right i =>
            rw [prismProj_natAdd] at hb h1 h2
            linarith
        · refine Finset.Nonempty.image ?_ _
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
          rw [Finset.sum_eq_zero fun k hk => not_not.1 (hempty hk)] at hsum
          exact zero_ne_one hsum
      · intro a b ha hb
        exact prismPoint_order hx0 t a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      · by_contra h
        exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
    refine ⟨⟨prismPoint x t, hmem⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact prismBase_prismPoint x t
    · exact prismHeight_prismPoint hx0 hxs.1.2 ht

/-- The realisation of the prism over a triangulation is the product of the realisation of the
triangulation with the unit interval. -/
noncomputable def prismHomeomorph :
    T.prismComplex.stdRealization ≃ₜ T.complex.stdRealization × unitInterval :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ T.bijective_prismMap)
    T.continuous_prismMap

/-- The prism over a triangulation `T` of `X` as a triangulation of `X × [0, 1]`: its vertices
are the bottom copies of the vertices of `T` followed by their top copies. -/
noncomputable def prismTriangulation : TriangulationB (X × unitInterval) :=
  TriangulationB.ofHomeomorph T.prismComplex
    (T.prismHomeomorph.trans (T.toHomeomorph.prodCongr (Homeomorph.refl unitInterval)))

/-- The bottom copy of a simplex of `T` is a simplex of the prism. -/
theorem map_castAdd_mem_prismFaces {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.map (Fin.castAddOrderEmb T.numVertices).toEmbedding ∈ T.prismFaces := by
  refine ⟨?_, fun a b ha _ => ?_⟩
  · have h : (s.map (Fin.castAddOrderEmb T.numVertices).toEmbedding).image
        (prismProj T.numVertices) = s := by
      ext i
      simp only [Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        Fin.castAddOrderEmb_apply, exists_exists_and_eq_and, prismProj_castAdd,
        exists_eq_right]
    rw [h]
    exact hs
  · obtain ⟨c, -, hc⟩ := Finset.mem_map.1 ha
    exact absurd hc (castAdd_ne_natAdd c a)

/-- The top copy of a simplex of `T` is a simplex of the prism. -/
theorem map_natAdd_mem_prismFaces {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.map (Fin.natAddOrderEmb T.numVertices).toEmbedding ∈ T.prismFaces := by
  refine ⟨?_, fun a b _ hb => ?_⟩
  · have h : (s.map (Fin.natAddOrderEmb T.numVertices).toEmbedding).image
        (prismProj T.numVertices) = s := by
      ext i
      simp only [Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        Fin.natAddOrderEmb_apply, exists_exists_and_eq_and, prismProj_natAdd,
        exists_eq_right]
    rw [h]
    exact hs
  · obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hb
    exact absurd hc.symm (castAdd_ne_natAdd b c)

/-- A simplex of the prism whose vertices are the bottom copies of the vertices of a simplex `s`
of `T` is the simplex `s` at height `0`. -/
theorem prismTriangulation_toSingular_castAdd {d : ℕ} (s : T.Simplex d)
    (t : T.prismTriangulation.Simplex d)
    (ht : ∀ i, t.vertex i = Fin.castAdd T.numVertices (s.vertex i))
    (p : stdSimplex ℝ (Fin (d + 1))) : t.toSingular p = (s.toSingular p, 0) := by
  have hz := coe_stdSimplex_map_castAdd (n := T.numVertices) s.vertex t.vertex ht p
  refine Prod.ext (congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))) (Subtype.ext ?_)
  · change prismBase (stdSimplex.map _ p : Fin (T.numVertices + T.numVertices) → ℝ) i = _
    rw [hz]
    unfold prismBase
    rw [Fin.append_left, Fin.append_right, Pi.zero_apply, add_zero]
  · change prismHeight (stdSimplex.map _ p : Fin (T.numVertices + T.numVertices) → ℝ) = 0
    rw [hz]
    unfold prismHeight
    simp only [Fin.append_right, Pi.zero_apply, Finset.sum_const_zero]

/-- A simplex of the prism whose vertices are the top copies of the vertices of a simplex `s` of
`T` is the simplex `s` at height `1`. -/
theorem prismTriangulation_toSingular_natAdd {d : ℕ} (s : T.Simplex d)
    (t : T.prismTriangulation.Simplex d)
    (ht : ∀ i, t.vertex i = Fin.natAdd T.numVertices (s.vertex i))
    (p : stdSimplex ℝ (Fin (d + 1))) : t.toSingular p = (s.toSingular p, 1) := by
  have hz := coe_stdSimplex_map_natAdd (m := T.numVertices) s.vertex t.vertex ht p
  refine Prod.ext (congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))) (Subtype.ext ?_)
  · change prismBase (stdSimplex.map _ p : Fin (T.numVertices + T.numVertices) → ℝ) i = _
    rw [hz]
    unfold prismBase
    rw [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_add]
  · change prismHeight (stdSimplex.map _ p : Fin (T.numVertices + T.numVertices) → ℝ) = 1
    rw [hz]
    unfold prismHeight
    simp only [Fin.append_right]
    exact (stdSimplex.map s.vertex p).2.2

end Prism

end TriangulationB
