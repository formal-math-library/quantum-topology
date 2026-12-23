/-
When the characteristic map of a face of an ideal triangulation is an embedding.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces

/-!
# Faces whose characteristic map is an embedding

The characteristic map of a face of an ideal triangulation is a closed map.  So it is an
embedding as soon as it is injective, which happens exactly when the three sides of the face lie
on three different edges.  On the interior of the triangle it is always an embedding, and it is
never an open map when a side of the face is glued to a side of another face.

## Main statements

* `Surface.IdealTriangulation.isEmbedding_faceMap_iff`,
  `Surface.IdealTriangulation.isClosedEmbedding_faceMap_iff`
* `Surface.IdealTriangulation.isEmbedding_faceMap_interior`
* `Surface.IdealTriangulation.closure_image_setOf_forall_pos`
* `Surface.IdealTriangulation.not_isOpen_faceSet_of_side_eq`
-/

open Topology

namespace Surface

namespace IdealTriangulation

open DiagonalExchange

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The characteristic map of a face is a closed embedding exactly when the three sides of the
face lie on three different edges. -/
theorem isClosedEmbedding_faceMap_iff (f : F) :
    IsClosedEmbedding (T.faceMap f) ↔ Function.Injective (T.side f) := by
  rw [← T.faceMap_injective_iff]
  exact ⟨fun h => h.injective, fun h =>
    IsClosedEmbedding.of_continuous_injective_isClosedMap (T.continuous_faceMap f) h
      (T.isClosedMap_faceMap f)⟩

/-- The characteristic map of a face is an embedding exactly when the three sides of the face
lie on three different edges. -/
theorem isEmbedding_faceMap_iff (f : F) :
    IsEmbedding (T.faceMap f) ↔ Function.Injective (T.side f) :=
  ⟨fun h => (T.faceMap_injective_iff f).1 h.injective,
    fun h => ((T.isClosedEmbedding_faceMap_iff f).2 h).isEmbedding⟩

/-- The interior of the ideal triangle, where the three barycentric coordinates are positive,
is open. -/
theorem isOpen_setOf_forall_pos : IsOpen {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  have h : {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} =
      ⋂ i, {x : idealTriangle | 0 < (x : Fin 3 → ℝ) i} := by
    ext x
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_coord i)

/-- The interior of the ideal triangle is dense in it: every point of a side is a limit of points
with three positive coordinates. -/
theorem dense_setOf_forall_pos : Dense {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  have hmem : ∀ t : ℝ, (fun i => (1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) i +
      min (max t 0) (1 / 2) / 3) ∈ idealTriangle := by
    intro t
    have h0 : 0 ≤ min (max t 0) (1 / 2) := le_min (le_max_right _ _) (by norm_num)
    have h1 : min (max t 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hs := idealTriangle_sum_three x.2
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · have := idealTriangle_nonneg x.2 i
      have : 0 ≤ (1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) i :=
        mul_nonneg (by linarith) this
      show 0 ≤ (1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) i + min (max t 0) (1 / 2) / 3
      linarith
    · show (1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) 0 + min (max t 0) (1 / 2) / 3 +
        ((1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) 1 + min (max t 0) (1 / 2) / 3) +
        ((1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) 2 + min (max t 0) (1 / 2) / 3) = 1
      linear_combination (1 - min (max t 0) (1 / 2)) * hs
    · have hlt := idealTriangle_lt_one x.2 i
      have : (1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) i < (1 - min (max t 0) (1 / 2)) * 1 :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      show (1 - min (max t 0) (1 / 2)) * (x : Fin 3 → ℝ) i + min (max t 0) (1 / 2) / 3 ≠ 1
      linarith
  let P : ℝ → idealTriangle := fun t => ⟨_, hmem t⟩
  have hP : Continuous P := by
    have hc : Continuous fun t : ℝ => min (max t 0) (1 / 2) :=
      (continuous_id.max continuous_const).min continuous_const
    exact Continuous.subtype_mk (continuous_pi fun i =>
      ((continuous_const.sub hc).mul continuous_const).add (hc.div_const 3)) _
  have h0 : P 0 ∈ U := by
    have : P 0 = x := by
      refine Subtype.ext (funext fun i => ?_)
      show (1 - min (max (0 : ℝ) 0) (1 / 2)) * (x : Fin 3 → ℝ) i + min (max (0 : ℝ) 0) (1 / 2) / 3 =
        (x : Fin 3 → ℝ) i
      rw [max_self, min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    rw [this]
    exact hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hP) 0 h0
  have ht0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have ht1 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hin : min (ε / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval : min (max (min (ε / 2) (1 / 2)) 0) (1 / 2) = min (ε / 2) (1 / 2) := by
    rw [max_eq_left ht0.le, min_eq_left ht1]
  refine ⟨P (min (ε / 2) (1 / 2)), hball hin, fun i => ?_⟩
  have := idealTriangle_nonneg x.2 i
  have : 0 ≤ (1 - min (ε / 2) (1 / 2)) * (x : Fin 3 → ℝ) i := mul_nonneg (by linarith) this
  show 0 < (1 - min (max (min (ε / 2) (1 / 2)) 0) (1 / 2)) * (x : Fin 3 → ℝ) i +
    min (max (min (ε / 2) (1 / 2)) 0) (1 / 2) / 3
  rw [hval]
  linarith

/-- The face is the closure of the open face, the image of the interior of the triangle. -/
theorem closure_image_setOf_forall_pos (f : F) :
    closure (T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) = T.faceSet f := by
  apply subset_antisymm
  · refine closure_minimal (Set.image_subset_range _ _) ?_
    have h := T.isClosedMap_faceMap f _ isClosed_univ
    rwa [Set.image_univ] at h
  · rintro _ ⟨x, rfl⟩
    exact image_closure_subset_closure_image (T.continuous_faceMap f)
      ⟨x, dense_setOf_forall_pos x, rfl⟩

/-- On the interior of the triangle the characteristic map of every face is an embedding: the
open face is an embedded open triangle, whether or not sides of the face are glued to each
other. -/
theorem isEmbedding_faceMap_interior (f : F) :
    IsEmbedding fun x : {x : idealTriangle // ∀ i, 0 < (x : Fin 3 → ℝ) i} => T.faceMap f x := by
  have hcont : Continuous fun x : {x : idealTriangle // ∀ i, 0 < (x : Fin 3 → ℝ) i} =>
      T.faceMap f x := (T.continuous_faceMap f).comp continuous_subtype_val
  refine ⟨⟨le_antisymm hcont.le_induced ?_⟩, ?_⟩
  · intro V hV
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    refine isOpen_induced_iff.2
      ⟨(T.faceMap f '' (V' ∩ {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i})ᶜ)ᶜ, ?_, ?_⟩
    · exact (T.isClosedMap_faceMap f _
        (hV'.inter isOpen_setOf_forall_pos).isClosed_compl).isOpen_compl
    · ext u
      constructor
      · intro hu
        by_contra hu'
        exact hu ⟨u.1, fun h => hu' h.1, rfl⟩
      · rintro hu ⟨c, hc, hcu⟩
        exact hc ((T.eq_of_faceMap_eq_of_pos u.2 hcu.symm).2 ▸ ⟨hu, u.2⟩)
  · intro u v huv
    exact Subtype.ext (T.eq_of_faceMap_eq_of_pos u.2 huv).2

/-- A face with a side glued to a side of another face is not an open subset of the surface:
near a point of that side there are points of the other face. -/
theorem not_isOpen_faceSet_of_side_eq {f g : F} (hfg : f ≠ g) {k l : Fin 3}
    (h : T.side f k = T.side g l) : ¬IsOpen (T.faceSet f) := by
  intro hopen
  have htr := (T.isOpen_iff_faceMap.1 hopen) g
  have hmem : ∀ t : ℝ, tri l ((1 - min (max t 0) (1 / 2)) / 2) ((1 - min (max t 0) (1 / 2)) / 2)
      (min (max t 0) (1 / 2)) ∈ idealTriangle := by
    intro t
    have h0 : 0 ≤ min (max t 0) (1 / 2) := le_min (le_max_right _ _) (by norm_num)
    have h1 : min (max t 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    exact tri_mem l (by linarith) (by linarith) h0 (by ring) (by linarith) (by linarith)
      (by linarith)
  let P : ℝ → idealTriangle := fun t => ⟨_, hmem t⟩
  have hP : Continuous P := by
    have hc : Continuous fun t : ℝ => min (max t 0) (1 / 2) :=
      (continuous_id.max continuous_const).min continuous_const
    exact Continuous.subtype_mk (continuous_tri l (((continuous_const.sub hc).div_const 2))
      ((continuous_const.sub hc).div_const 2) hc) _
  have h0 : P 0 ∈ {y : idealTriangle | T.faceMap g y ∈ T.faceSet f} := by
    have hm : tri k (1 / 2) (1 / 2) 0 ∈ idealTriangle :=
      tri_mem k (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    refine ⟨⟨_, hm⟩, T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, ?_, h, ?_, ?_, ?_, ?_⟩)⟩
    · exact fun hh => hfg (congrArg Prod.fst hh)
    · exact tri_add_two k _ _ _
    · show tri l _ _ _ (l + 2) = 0
      rw [tri_add_two]
      norm_num
    · show tri l _ _ _ l = tri k _ _ _ (k + 1)
      rw [tri_self, tri_add_one]
      norm_num
    · show tri l _ _ _ (l + 1) = tri k _ _ _ k
      rw [tri_add_one, tri_self]
      norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (htr.preimage hP) 0 h0
  have ht0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have ht1 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hin : min (ε / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨x, hx⟩ := hball hin
  have hval : min (max (min (ε / 2) (1 / 2)) 0) (1 / 2) = min (ε / 2) (1 / 2) := by
    rw [max_eq_left ht0.le, min_eq_left ht1]
  have hpos : ∀ i, 0 < (P (min (ε / 2) (1 / 2)) : Fin 3 → ℝ) i := by
    intro i
    show 0 < tri l _ _ _ i
    rw [hval]
    unfold tri
    split_ifs <;> linarith
  exact hfg (T.eq_of_faceMap_eq_of_pos hpos hx.symm).1.symm

end IdealTriangulation

end Surface
