/-
The pieces of the complement in the coordinates of a block model.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelMetric
import Canon.Lemmas.Topology.FundamentalShadowLink.Pieces

/-!
# The pieces in a block model

Without its edges the piece of a block is embedded in the hyperbolic space by the tetrahedron of
the model: the hexagons go to the faces, the triangles to the truncations, and the matching
isometries act as the gluing.

## Main results

* `FundamentalShadowLink.BlockModel.chart`, `isEmbedding_chart`, `across_chart`.
* `FundamentalShadowLink.BlockModel.image_innerPiece`, `dense_innerPiece`.
* `FundamentalShadowLink.BlockModel.eventually_exists_chart_hexagon`,
  `eventually_exists_chart_triangle`.
-/

noncomputable section

open Matrix Set Topology Filter
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}

/-- A point of the complement in the space without the cusps. -/
def toPunctured (x : D.Complement) : D.Punctured a := ⟨x.1, fun h => x.2 h.1⟩

/-- The complement is continuously included. -/
theorem continuous_toPunctured : Continuous (toPunctured : D.Complement → D.Punctured a) :=
  continuous_subtype_val.subtype_mk _

/-- The points of the piece on no hexagon and no triangle. -/
def innerPiece : Set OpenPiece := {q | ∀ k, 0 < q.1 k ∧ q.1 k < 2 / 3}

/-- They form a preconnected set. -/
theorem isPreconnected_innerPiece : IsPreconnected innerPiece := by
  refine isPreconnected_setOf_convex (s := {x | ∀ k, 0 < x k ∧ x k < 2 / 3}) ?_
  rw [show {x : Fin 4 → ℝ | ∀ k, 0 < x k ∧ x k < 2 / 3} = univ.pi fun _ => Ioo (0 : ℝ) (2 / 3) by
    ext x; simp [Set.mem_pi]]
  exact convex_pi fun _ _ => convex_Ioo _ _

/-- They are dense. -/
theorem dense_innerPiece : Dense innerPiece := fun q => by
  let m : Fin 4 → ℝ := fun _ => 1 / 4
  have hm : m ∈ openPiece := by
    refine ⟨⟨fun i => ?_, by simp [m]⟩, fun i j hi => ?_⟩
    · norm_num [m]
    · norm_num [m] at hi
  have hconv : ∀ t : unitInterval, (1 - (t : ℝ)) • q.1 + (t : ℝ) • m ∈ openPiece := fun t =>
    convex_openPiece q.2 hm (by linarith [t.2.2]) t.2.1 (by ring)
  let f : unitInterval → OpenPiece := fun t => ⟨_, hconv t⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hsub : ∀ t : unitInterval, t ∈ ({0}ᶜ : Set unitInterval) → f t ∈ innerPiece := fun t ht k =>
      by
    have h0 : 0 < (t : ℝ) := t.2.1.lt_of_ne' fun e => ht (Subtype.ext e)
    have := q.2.1.1 k
    simp only [f, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [t.2.2]
  have h0 : (0 : unitInterval) ∈ closure ({0}ᶜ : Set unitInterval) := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    infer_instance
  have := map_mem_closure hf h0 hsub
  rwa [show f 0 = q from Subtype.ext (by simp [f])] at this

namespace BlockModel

variable (Y : D.BlockModel a)

/-- A point of the piece is off the cusps. -/
theorem block_mem_openBlock (v : Fin g) (q : OpenPiece) : q.block ∈ D.openBlock a v := fun h =>
  D.mk_block_notMem_link v false q h.1

/-- The point of the tetrahedron of a point of the piece. -/
def toBody (v : Fin g) : C(OpenPiece, (Y.tet v).body) where
  toFun q := (Y.block v).symm ⟨q.block, block_mem_openBlock v q⟩
  continuous_toFun :=
    (Y.block v).symm.continuous.comp (OpenPiece.continuous_block.subtype_mk _)

/-- The point goes back to the piece point. -/
theorem block_toBody (v : Fin g) (q : OpenPiece) : (Y.block v (Y.toBody v q)).1 = q.block :=
  congrArg Subtype.val ((Y.block v).apply_symm_apply _)

/-- The piece in the tetrahedron. -/
def chart (v : Fin g) : C(OpenPiece, Hyperbolic.UpperHalfSpace) :=
  (⟨Subtype.val, continuous_subtype_val⟩ :
    C((Y.tet v).body, Hyperbolic.UpperHalfSpace)).comp (Y.toBody v)

variable {Y} {v : Fin g} {q r : OpenPiece} {X : Hyperbolic.UpperHalfSpace}

theorem chart_mem : Y.chart v q ∈ (Y.tet v).body := (Y.toBody v q).2

/-- The chart inverts the homeomorphism of the block. -/
theorem block_chart : ((Y.block v) ⟨Y.chart v q, chart_mem⟩).1 = q.block :=
  Y.block_toBody v q

/-- The chart is an embedding. -/
theorem isEmbedding_chart : IsEmbedding (Y.chart v) := by
  have h1 : IsEmbedding OpenPiece.block :=
    IsEmbedding.of_comp OpenPiece.continuous_block continuous_subtype_val IsEmbedding.subtypeVal
  have h2 : IsEmbedding fun q : OpenPiece =>
      (⟨q.block, block_mem_openBlock v q⟩ : D.OpenBlock a v) :=
    IsEmbedding.of_comp (OpenPiece.continuous_block.subtype_mk _) continuous_subtype_val h1
  exact (IsEmbedding.subtypeVal.comp (Y.block v).symm.isEmbedding).comp h2

/-- The chart is the piece of the glued space. -/
theorem glue_chart (b : Bool) :
    Y.glue (v, b) ⟨Y.chart v q, chart_mem⟩ = toPunctured (D.pieceMap v b q) :=
  Subtype.ext (congrArg (fun z => Quot.mk D.Glued (v, z, b)) block_chart)

/-- The hexagons go to the faces. -/
theorem faceCoord_chart_eq_zero (i : Fin 4) :
    (Y.tet v).faceCoord (Y.chart v q) i = 0 ↔ q.1 i = 0 := by
  rw [← Y.block_eq_zero v ⟨_, chart_mem⟩ i, block_chart]
  rfl

/-- The triangles go to the truncations. -/
theorem mulVec_chart_eq_zero (i : Fin 4) :
    ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord (Y.chart v q)) i = 0 ↔ q.1 i = 2 / 3 := by
  rw [← Y.block_eq_two_thirds v ⟨_, chart_mem⟩ i, block_chart]
  rfl

/-- The points of the tetrahedron off the edges. -/
theorem exists_chart_eq (hX : X ∈ (Y.tet v).body)
    (he : ∀ i j, (Y.tet v).faceCoord X i = 0 → (Y.tet v).faceCoord X j = 0 → i = j) :
    ∃ q, Y.chart v q = X := by
  set b := (Y.block v ⟨X, hX⟩).1 with hb
  refine ⟨⟨b.1, b.2, fun i j hi hj => he i j ?_ ?_⟩, ?_⟩
  · exact (Y.block_eq_zero v ⟨X, hX⟩ i).1 hi
  · exact (Y.block_eq_zero v ⟨X, hX⟩ j).1 hj
  · exact congrArg Subtype.val ((Y.block v).symm_apply_eq.2
      (Subtype.ext rfl : _ = Y.block v ⟨X, hX⟩))

/-- The inner points go to the interior. -/
theorem chart_mem_interior (hq : q ∈ innerPiece) : Y.chart v q ∈ Y.interior v := fun i =>
  ⟨(chart_mem i).1.lt_of_ne fun e => (hq i).1.ne' ((faceCoord_chart_eq_zero i).1 e.symm),
    (chart_mem i).2.lt_of_ne fun e => (hq i).2.ne ((mulVec_chart_eq_zero i).1 e.symm)⟩

/-- **The interior is the image of the inner points.** -/
theorem image_innerPiece : Y.chart v '' innerPiece = Y.interior v := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => chart_mem_interior hq) fun X hX => ?_
  obtain ⟨q, rfl⟩ := exists_chart_eq (Y := Y) (fun i => ⟨(hX i).1.le, (hX i).2.le⟩)
    fun i j hi _ => absurd hi (hX i).1.ne'
  refine mem_image_of_mem _ fun k => ⟨(q.2.1.1 k).1.lt_of_ne fun e => ?_,
    (q.2.1.1 k).2.lt_of_ne fun e => ?_⟩
  · exact (hX k).1.ne' ((faceCoord_chart_eq_zero k).2 e.symm)
  · exact (hX k).2.ne' ((mulVec_chart_eq_zero k).2 e)

/-- The interior is nonempty. -/
theorem nonempty_interior (v : Fin g) : (Y.interior v).Nonempty := by
  obtain ⟨q, hq, -⟩ := dense_innerPiece.exists_mem_open isOpen_univ univ_nonempty
  exact ⟨_, chart_mem_interior hq⟩

/-- **The matching acts as the gluing.** -/
theorem across_chart {i : Fin 4} (hq : q ∈ triangle i) :
    Y.across v i (Y.chart v q) =
      Y.chart (D.partner (v, i)).1 (permPiece (D.gluing (v, i)) q) := by
  have hw := (mulVec_chart_eq_zero (Y := Y) (v := v) i).2 hq
  set Z : (Y.tet (D.partner (v, i)).1).body :=
    ⟨_, Y.across_mem v i _ chart_mem hw⟩
  have h := Y.block_across v i ⟨_, chart_mem⟩ Z hw rfl
  rw [block_chart] at h
  show Z.1 = ((Y.block _).symm _).1
  rw [← (Y.block _).symm_apply_apply Z]
  exact congrArg (fun z => ((Y.block _).symm z).1) (Subtype.ext (h.trans (Subtype.ext rfl)))

/-- Near an inner point of a hexagon the points of its plane are charted. -/
theorem eventually_exists_chart_hexagon (j : Fin 4) :
    ∀ᶠ X in 𝓝 (Y.chart v (hexCentre j)), (Y.tet v).faceCoord X j = 0 →
      ∃ q ∈ hexagon j, Y.chart v q = X := by
  have hu : ∀ i, Continuous fun X => (Y.tet v).faceCoord X i :=
    fun i => (continuous_apply i).comp (Y.tet v).continuous_faceCoord
  have hw : ∀ i, Continuous fun X => ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i :=
    fun i => by simp only [mulVec, dotProduct]; fun_prop
  have h1 : ∀ᶠ X in 𝓝 (Y.chart v (hexCentre j)), ∀ i, i ≠ j → 0 < (Y.tet v).faceCoord X i := by
    refine eventually_all.2 fun i => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun X h => absurd rfl h
    · refine ((hu i).continuousAt.eventually (eventually_gt_nhds ?_)).mono fun X h _ => h
      exact (chart_mem i).1.lt_of_ne fun e => by
        simpa [hij] using (faceCoord_chart_eq_zero i).1 e.symm
  have h2 : ∀ᶠ X in 𝓝 (Y.chart v (hexCentre j)),
      ∀ i, 0 < ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i := by
    refine eventually_all.2 fun i => (hw i).continuousAt.eventually (eventually_gt_nhds ?_)
    refine (chart_mem i).2.lt_of_ne fun e => ?_
    have := (mulVec_chart_eq_zero i).1 e.symm
    rw [hexCentre_apply] at this
    split_ifs at this <;> norm_num at this
  filter_upwards [h1, h2] with X hX1 hX2 hX0
  obtain ⟨q, rfl⟩ := exists_chart_eq (Y := Y) (v := v) (X := X) (fun i => ⟨by
      rcases eq_or_ne i j with rfl | h
      · exact hX0.ge
      · exact (hX1 i h).le, (hX2 i).le⟩) fun i k hi hk => by
    rw [show i = j from by_contra fun h => (hX1 i h).ne' hi,
      show k = j from by_contra fun h => (hX1 k h).ne' hk]
  exact ⟨q, (faceCoord_chart_eq_zero j).1 hX0, rfl⟩

/-- Near an inner point of a triangle the points of its plane are charted. -/
theorem eventually_exists_chart_triangle (i : Fin 4) :
    ∀ᶠ X in 𝓝 (Y.chart v (triCentre i)),
      ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i = 0 →
        ∃ q ∈ triangle i, Y.chart v q = X := by
  have hu : ∀ i, Continuous fun X => (Y.tet v).faceCoord X i :=
    fun i => (continuous_apply i).comp (Y.tet v).continuous_faceCoord
  have hw : ∀ i, Continuous fun X => ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i :=
    fun i => by simp only [mulVec, dotProduct]; fun_prop
  have h1 : ∀ᶠ X in 𝓝 (Y.chart v (triCentre i)), ∀ k, 0 < (Y.tet v).faceCoord X k := by
    refine eventually_all.2 fun k => (hu k).continuousAt.eventually (eventually_gt_nhds ?_)
    refine (chart_mem k).1.lt_of_ne fun e => ?_
    have := (faceCoord_chart_eq_zero k).1 e.symm
    rw [triCentre_apply] at this
    split_ifs at this <;> norm_num at this
  have h2 : ∀ᶠ X in 𝓝 (Y.chart v (triCentre i)),
      ∀ k, k ≠ i → 0 < ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) k := by
    refine eventually_all.2 fun k => ?_
    rcases eq_or_ne k i with rfl | hki
    · exact Eventually.of_forall fun X h => absurd rfl h
    · refine ((hw k).continuousAt.eventually (eventually_gt_nhds ?_)).mono fun X h _ => h
      refine (chart_mem k).2.lt_of_ne fun e => ?_
      have := (mulVec_chart_eq_zero k).1 e.symm
      rw [triCentre_apply, if_neg hki] at this
      norm_num at this
  filter_upwards [h1, h2] with X hX1 hX2 hX0
  obtain ⟨q, rfl⟩ := exists_chart_eq (Y := Y) (v := v) (X := X) (fun k => ⟨(hX1 k).le, by
      rcases eq_or_ne k i with rfl | h
      · exact hX0.ge
      · exact (hX2 k h).le⟩) fun k _ hk _ => absurd hk (hX1 k).ne'
  exact ⟨q, (mulVec_chart_eq_zero i).1 hX0, rfl⟩

end BlockModel

end FundamentalShadowLink
