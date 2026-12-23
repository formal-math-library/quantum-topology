/-
The cone manifold of a block model.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelExhaustion
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.HausdorffVolumeOn
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PieceVolume

/-!
# The metric of a block model

The distance glued from the tetrahedra makes the space without the cusps a complete hyperbolic
cone manifold with the angles of the parameters, whose volume is the sum of those of the
tetrahedra.

## Main results

* `FundamentalShadowLink.BlockModel.metric`, with `metric_topology`, `completeSpace_metric`,
  `isConeManifold_metric`.
* `FundamentalShadowLink.BlockModel.exists_dist_glue_eq`: the pieces are locally isometric.
* `FundamentalShadowLink.BlockModel.metricVolume_metric`.
-/

noncomputable section

open Matrix Set Topology Filter Metric MeasureTheory
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace FundamentalShadowLink.BlockModel

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  (Y : D.BlockModel a)

/-- The pieces are complete. -/
instance completeSpace_piece (p : Fin g × Bool) :
    CompleteSpace (Y.Piece p) :=
  (Y.tet p.1).isClosed_body.completeSpace_coe

/-- The fibres of a piece are finite. -/
theorem finite_glue_preimage (x : D.Punctured a) (p : Fin g × Bool) :
    (Y.glue p ⁻¹' {x}).Finite := by
  rcases (Y.glue p ⁻¹' {x}).eq_empty_or_nonempty with h | ⟨X₀, hX₀⟩
  · simp [h]
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine (((Set.finite_range fun i => Y.across p.1 i X₀.1).insert X₀.1)).subset ?_
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨v, b⟩ := p
  rcases Y.glue_eq_iff.1 ((hX₀ : Y.glue (v, b) X₀ = x).trans (Eq.symm hX)) with
    ⟨-, h2, -⟩ | ⟨i, -, -, h2, -⟩
  · exact Or.inl h2.symm
  · exact Or.inr ⟨i, h2.symm⟩

/-- Chains join any two points. -/
theorem exists_chain (y z : D.Punctured a) : ∃ L, Metric.Glued.Chain Y.glue y z L := by
  have hin : ∀ p (X Z : Y.Piece p), ∃ L, Metric.Glued.Chain Y.glue (Y.glue p X) (Y.glue p Z) L :=
    fun p X Z => ⟨_, Metric.Glued.Chain.refl.step p X Z⟩
  have htrans : ∀ {y z w}, (∃ L, Metric.Glued.Chain Y.glue y z L) →
      (∃ L, Metric.Glued.Chain Y.glue z w L) → ∃ L, Metric.Glued.Chain Y.glue y w L :=
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩
  have hopen : ∀ v (q : Block), (∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ q.1 k ≠ 0) →
      q ∈ D.openBlock a v := fun v q hq h => by
    obtain ⟨i, j, hij, h0, -⟩ := (D.mk_mem_cusps_iff a v q false).1 h
    obtain ⟨k, hki, hkj, hk⟩ := hq i j hij
    exact hk (h0 k hki hkj)
  let face : Block := ⟨![0, 1 / 3, 1 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num⟩
  let tri : Fin 4 → Block := fun i => ⟨fun k => if k = i then 2 / 3 else 1 / 9,
    fun k => by dsimp only; split_ifs <;> norm_num,
    by fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num⟩
  have hface : ∀ v, face ∈ D.openBlock a v := fun v => hopen v face (by
    intro i j hij
    obtain ⟨k, h1, h2, h3⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ k ≠ 0 := by
      revert i j; decide
    exact ⟨k, h1, h2, by fin_cases k <;> simp_all [face]⟩)
  have htri : ∀ v i, tri i ∈ D.openBlock a v := fun v i => hopen v (tri i) (by
    intro j l hjl
    obtain ⟨k, h1, h2⟩ : ∃ k : Fin 4, k ≠ j ∧ k ≠ l := by revert j l; decide
    exact ⟨k, h1, h2, by simp only [tri]; split_ifs <;> norm_num⟩)
  have hblock : ∀ v b b' (X Z : (Y.tet v).body),
      ∃ L, Metric.Glued.Chain Y.glue (Y.glue (v, b) X) (Y.glue (v, b') Z) L := by
    intro v b b' X Z
    set F := (Y.block v).symm ⟨face, hface v⟩
    have h0 : (Y.tet v).faceCoord F.1 0 = 0 := (Y.block_eq_zero v F 0).1 (by simp [F, face])
    refine htrans (hin (v, b) X F) ?_
    rw [Y.glue_layer F h0 b b']
    exact hin (v, b') F Z
  obtain ⟨⟨v, b⟩, X, rfl⟩ := Y.exists_glue_eq y
  obtain ⟨⟨w, c⟩, Z, rfl⟩ := Y.exists_glue_eq z
  suffices h : ∀ c (Z : (Y.tet w).body),
      ∃ L, Metric.Glued.Chain Y.glue (Y.glue (v, b) X) (Y.glue (w, c) Z) L from h c Z
  have hvw := D.connected v w
  clear Z c
  induction hvw with
  | refl => exact fun c Z => hblock v b c X Z
  | @tail u u' _ huu ih =>
    intro c Z
    obtain ⟨i, rfl⟩ := huu
    set T := (Y.block u).symm ⟨tri i, htri u i⟩
    have hw : ((Y.tet u).vertexGram *ᵥ (Y.tet u).faceCoord T.1) i = 0 :=
      (Y.block_eq_two_thirds u T i).1 (by simp [T, tri])
    set T' : (Y.tet (D.partner (u, i)).1).body :=
      ⟨Y.across u i T.1, Y.across_mem u i T.1 T.2 hw⟩
    refine htrans (ih false T) ?_
    rw [Y.glue_across T T' hw rfl false]
    exact hblock _ _ c T' Z

/-- Every point has a chart. -/
theorem exists_chart_space (x : D.Punctured a) :
    ∃ (C : Type) (_ : MetricSpace C), Nonempty (Metric.Glued.Chart Y.glue x C) := by
  rcases Y.exists_chart x with ⟨-, c, -⟩ | ⟨θ, hf, -, -, -, c, -⟩
  · exact ⟨_, inferInstance, ⟨c⟩⟩
  · exact ⟨_, inferInstance, ⟨c⟩⟩

/-- The distance glued from the tetrahedra is a metric of the space without the cusps. -/
theorem exists_metricSpace : ∃ m : MetricSpace (D.Punctured a),
    m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      ∀ y z, m.dist y z = Metric.Glued.gluedDist Y.glue y z :=
  Metric.Glued.exists_metricSpace Y.finite_glue_preimage Y.exists_glue_eq Y.exists_chain
    Y.exists_chart_space Y.continuous_glue fun _ h => Y.isOpen_of_preimage h

/-- **The metric of the model.** -/
@[instance_reducible]
def metric : MetricSpace (D.Punctured a) :=
  Y.exists_metricSpace.choose

/-- The metric gives the topology. -/
theorem metric_topology :
    Y.metric.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype :=
  Y.exists_metricSpace.choose_spec.1

/-- The metric is the glued distance. -/
theorem metric_dist (y z : D.Punctured a) :
    Y.metric.dist y z = Metric.Glued.gluedDist Y.glue y z :=
  Y.exists_metricSpace.choose_spec.2 y z

/-- The pieces map without increasing distances. -/
theorem metric_dist_glue_le (p : Fin g × Bool) (X Z : Y.Piece p) :
    Y.metric.dist (Y.glue p X) (Y.glue p Z) ≤ dist X Z := by
  rw [Y.metric_dist]
  exact Metric.Glued.gluedDist_le_dist p X Z

/-- **The model is complete.** -/
theorem completeSpace_metric : @CompleteSpace _ Y.metric.toUniformSpace := by
  obtain ⟨F, hF, hF'⟩ := Y.exists_exhaustion
  exact Metric.Glued.completeSpace_of_isCompact_sublevel Y.metric Y.metric_topology Y.metric_dist
    Y.exists_chain Y.exists_glue_eq Y.continuous_glue F hF hF'

/-- **Each piece is locally isometric.** -/
theorem exists_dist_glue_eq (p : Fin g × Bool) (X : Y.Piece p) :
    ∃ r > 0, ∀ X' ∈ ball X r, ∀ X'' ∈ ball X r,
      Y.metric.dist (Y.glue p X') (Y.glue p X'') = dist X' X'' := by
  obtain ⟨C, _, ⟨c⟩⟩ := Y.exists_chart_space (Y.glue p X)
  have hr := c.radius_pos
  refine ⟨c.radius / 4, by linarith, fun X' hX' X'' hX'' => ?_⟩
  rw [mem_ball] at hX' hX''
  have h : ∀ Z : Y.Piece p, dist Z X < c.radius / 4 →
      Y.glue p Z ∈ Metric.Glued.near Y.glue (Y.glue p X) c.radius ∧
      dist (c.toFun (Y.glue p Z)) (c.toFun (Y.glue p X)) < c.radius / 4 := fun Z hZ =>
    ⟨⟨p, X, Z, rfl, by linarith, rfl⟩, by
      rw [c.dist_eq p X rfl Z X (by linarith) (by simpa using hr)]; exact hZ⟩
  rw [Y.metric_dist, Metric.Glued.dist_chart_eq c (Y.finite_glue_preimage _) (h X' hX').1
    (h X' hX').2 (h X'' hX'').1 (h X'' hX'').2,
    c.dist_eq p X rfl X' X'' (by linarith) (by linarith)]

/-- **The model is a cone manifold.** -/
theorem isConeManifold_metric :
    @Hyperbolic.IsConeManifold _ Y.metric {y | (y : D.Space) ∈ D.link}
      (Hyperbolic.deformedLinkVolume.angle D.link a) := by
  let _ : MetricSpace (D.Punctured a) := Y.metric
  have hball : ∀ {C : Type} [MetricSpace C] (x : D.Punctured a)
      (c : Metric.Glued.Chart Y.glue x C),
      (∀ y ∈ ball x (c.radius / 4), y ∈ Metric.Glued.near Y.glue x c.radius) ∧
      (∀ y ∈ ball x (c.radius / 4), ∀ z ∈ ball x (c.radius / 4),
        dist (c.toFun y) (c.toFun z) = dist y z) ∧
      c.toFun '' ball x (c.radius / 4) = ball (c.toFun x) (c.radius / 4) := by
    intro C _ x c
    have hd : ∀ y : D.Punctured a, dist y x = Metric.Glued.gluedDist Y.glue x y := fun y => by
      rw [dist_comm]; exact Y.metric_dist x y
    have hnear : ∀ y ∈ ball x (c.radius / 4), y ∈ Metric.Glued.near Y.glue x c.radius ∧
        dist (c.toFun y) (c.toFun x) < c.radius / 4 := fun y hy =>
      Metric.Glued.mem_near_of_gluedDist_lt c Y.exists_glue_eq (Y.exists_chain x y)
        (by rw [← hd]; exact hy)
    refine ⟨fun y hy => (hnear y hy).1, fun y hy z hz => ?_, ?_⟩
    · rw [show dist y z = Metric.Glued.gluedDist Y.glue y z from Y.metric_dist y z]
      exact (Metric.Glued.dist_chart_eq c (Y.finite_glue_preimage x) (hnear y hy).1 (hnear y hy).2
        (hnear z hz).1 (hnear z hz).2).symm
    · have h := Metric.Glued.image_ball_chart c (Y.finite_glue_preimage x) Y.exists_glue_eq
        (Y.exists_chain x) (ρ := c.radius / 4) le_rfl
      have hset : ball x (c.radius / 4) =
          {y | Metric.Glued.gluedDist Y.glue x y < c.radius / 4} := by
        ext y
        rw [mem_ball, hd, mem_ofPred_eq]
      rw [hset]
      exact h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases Y.exists_chart x with ⟨-, c, -⟩ | ⟨θ, hf, -, hmem, -, -⟩
    · exact ⟨c.radius / 4, by linarith [c.radius_pos], c.toFun, (hball x c).2⟩
    · exact absurd hmem hx
  · rcases Y.exists_chart x with ⟨hmem, -⟩ | ⟨θ, hf, hθ, -, hangle, c, haxis⟩
    · exact absurd hx hmem
    rw [hangle]
    obtain ⟨h1, h2, h3⟩ := hball x c
    refine ⟨hf.out, c.radius / 4, by linarith [c.radius_pos], fun y => (c.toFun y).coords,
      fun y hy => haxis y (h1 y hy), h2, ?_⟩
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      show dist (c.toFun x) (c.toFun y) < c.radius / 4
      rw [dist_comm, ← mem_ball]
      exact h3 ▸ mem_image_of_mem _ hy
    · intro hq
      have : Hyperbolic.ConeSpace.ofCoords (2 * θ) q ∈ c.toFun '' ball x (c.radius / 4) := by
        rw [h3, mem_ball, dist_comm]
        exact hq
      obtain ⟨y, hy, he⟩ := this
      exact ⟨y, hy, congrArg Hyperbolic.ConeSpace.coords he⟩

/-- The points of a piece off its faces and truncations. -/
def interior (v : Fin g) : Set Hyperbolic.UpperHalfSpace :=
  {X | ∀ i, 0 < (Y.tet v).faceCoord X i ∧ 0 < ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i}

/-- The interior is open. -/
theorem isOpen_interior (v : Fin g) : IsOpen (Y.interior v) := by
  have hu : ∀ i, Continuous fun X => (Y.tet v).faceCoord X i :=
    fun i => (continuous_apply i).comp (Y.tet v).continuous_faceCoord
  simp only [interior, ofPred_forall, ofPred_and]
  refine isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (hu i)).inter
    (isOpen_lt continuous_const ?_)
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hu k)

/-- An interior point as a point of its piece. -/
def ofInterior (p : Fin g × Bool) (X : ↥(Y.interior p.1)) : Y.Piece p :=
  ⟨X.1, fun i => ⟨(X.2 i).1.le, (X.2 i).2.le⟩⟩

/-- An interior point is glued to no other. -/
theorem eq_of_glue_eq {p q : Fin g × Bool} (W : ↥(Y.interior p.1)) {Z : Y.Piece q}
    (h : Y.glue p (Y.ofInterior p W) = Y.glue q Z) : p = q ∧ W.1 = Z.1 := by
  obtain ⟨v, b⟩ := p
  obtain ⟨w, c⟩ := q
  rcases Y.glue_eq_iff.1 h with ⟨h1, h2, h3⟩ | ⟨i, hi, -⟩
  · exact ⟨Prod.ext h1 (h3.resolve_right fun ⟨j, hj⟩ => (W.2 j).1.ne' hj), h2⟩
  · exact absurd hi (W.2 i).2.ne'

/-- **The boundary of a piece is null.** -/
theorem volume_interior (v : Fin g) :
    volume (Y.interior v) = hyperbolicMeasure (Y.tet v).toSet ∧
      volume (Y.tet v).body = hyperbolicMeasure (Y.tet v).toSet := by
  have hbody : volume (Y.tet v).body = hyperbolicMeasure (Y.tet v).toSet := by
    rw [← hyperbolicMeasure_preimage_toCoord (Y.tet v).isClosed_body.measurableSet,
      (Y.tet v).body_eq_image, toCoord.injective.preimage_image]
  refine ⟨?_, hbody⟩
  rw [← hbody]
  refine le_antisymm (measure_mono fun X hX i => ⟨(hX i).1.le, (hX i).2.le⟩) ?_
  set H : (Fin 4 → ℝ) → Set Hyperbolic.UpperHalfSpace :=
    fun N => {X | minkowskiPairing (Hyperbolic.UpperHalfSpace.sheetVector X) N = 0}
  have hnull : ∀ N : Fin 4 → ℝ, N ≠ 0 → volume (H N) = 0 := fun N hN => by
    have hc : Continuous fun X => minkowskiPairing (Hyperbolic.UpperHalfSpace.sheetVector X) N := by
      have := Hyperbolic.UpperHalfSpace.continuous_sheetVector
      simp only [minkowskiPairing]
      fun_prop
    rw [← hyperbolicMeasure_preimage_toCoord (isClosed_eq hc continuous_const).measurableSet]
    refine (congrArg hyperbolicMeasure ?_).trans (hyperbolicMeasure_hyperplane hN)
    ext P
    simp [Hyperbolic.UpperHalfSpace.sheetVector]
  have hsub : (Y.tet v).body ⊆
      Y.interior v ∪ ⋃ i, (H ((Y.tet v).unitNormal i) ∪ H ((Y.tet v).dualVertex i)) := by
    intro X hX
    by_cases h : X ∈ Y.interior v
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := not_forall.1 h
      refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
      rcases (hX i).1.eq_or_lt with h' | h'
      · exact Or.inl h'.symm
      · rcases (hX i).2.eq_or_lt with h'' | h''
        · exact Or.inr ((((Y.tet v).vertexGram_mulVec_faceCoord X i).symm.trans h''.symm))
        · exact absurd ⟨h', h''⟩ hi
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [measure_iUnion_null fun i => measure_union_null (hnull _ fun h => ?_) (hnull _ fun h => ?_),
    add_zero]
  · have := (Y.tet v).minkowskiPairing_dualVertex_unitNormal i i
    simp [h, minkowskiPairing] at this
  · have := (Y.tet v).minkowskiPairing_dualVertex_self_neg i
    simp [h, minkowskiPairing] at this

/-- Near an interior point the piece is the space. -/
theorem exists_ball_interior (p : Fin g × Bool) (X : ↥(Y.interior p.1)) :
    ∃ r > 0, (∀ Z Z' : ↥(Y.interior p.1), dist Z X < r → dist Z' X < r →
        Y.metric.dist (Y.glue p (Y.ofInterior p Z)) (Y.glue p (Y.ofInterior p Z')) = dist Z Z') ∧
      ∀ Z : ↥(Y.interior p.1),
        Y.metric.dist (Y.glue p (Y.ofInterior p Z)) (Y.glue p (Y.ofInterior p X)) < r →
          dist Z X < r := by
  obtain ⟨C, _, ⟨c⟩⟩ := Y.exists_chart_space (Y.glue p (Y.ofInterior p X))
  have hr := c.radius_pos
  refine ⟨c.radius / 4, by linarith, fun Z Z' hZ hZ' => ?_, fun Z hZ => ?_⟩
  · have h : ∀ W : Y.Piece p, dist W (Y.ofInterior p X) < c.radius / 4 →
        Y.glue p W ∈ Metric.Glued.near Y.glue (Y.glue p (Y.ofInterior p X)) c.radius ∧
        dist (c.toFun (Y.glue p W)) (c.toFun (Y.glue p (Y.ofInterior p X))) < c.radius / 4 :=
      fun W hW => ⟨⟨p, Y.ofInterior p X, W, rfl, by linarith, rfl⟩, by
        rw [c.dist_eq p (Y.ofInterior p X) rfl W _ (by linarith) (by simpa using hr)]; exact hW⟩
    rw [Y.metric_dist, Metric.Glued.dist_chart_eq c (Y.finite_glue_preimage _)
      (h (Y.ofInterior p Z) hZ).1 (h (Y.ofInterior p Z) hZ).2
      (h (Y.ofInterior p Z') hZ').1 (h (Y.ofInterior p Z') hZ').2,
      c.dist_eq p (Y.ofInterior p X) rfl (Y.ofInterior p Z) (Y.ofInterior p Z')
        (show dist Z X < _ by linarith) (show dist Z' X < _ by linarith)]
    rfl
  · have hd : Metric.Glued.gluedDist Y.glue (Y.glue p (Y.ofInterior p X))
        (Y.glue p (Y.ofInterior p Z)) < c.radius / 4 := by
      rw [← Y.metric_dist]
      exact (@dist_comm _ Y.metric.toPseudoMetricSpace _ _).trans_lt hZ
    obtain ⟨hn, hn'⟩ := Metric.Glued.mem_near_of_gluedDist_lt c Y.exists_glue_eq
      (Y.exists_chain _ _) hd
    obtain ⟨p₀, hp₀, hdist⟩ := c.mem_near p _ hn
    obtain rfl : p₀ = Y.ofInterior p X :=
      Subtype.ext (Y.eq_of_glue_eq (q := p) X hp₀.symm).2.symm
    refine lt_of_eq_of_lt ?_ hn'
    exact (c.dist_eq p (Y.ofInterior p X) rfl (Y.ofInterior p Z) (Y.ofInterior p X) hdist
      (by simpa using hr)).symm

/-- The volume of the interior of a piece in the model. -/
theorem hausdorffVolumeOn_glue_interior (p : Fin g × Bool) :
    @Hyperbolic.hausdorffVolumeOn 3 _ (@MetricSpace.toEMetricSpace _ Y.metric)
        (range fun X => Y.glue p (Y.ofInterior p X)) =
      hyperbolicMeasure (Y.tet p.1).toSet := by
  let _ : MetricSpace (D.Punctured a) := Y.metric
  let _ : MeasurableSpace (D.Punctured a) :=
    @borel _ Y.metric.toUniformSpace.toTopologicalSpace
  have : @BorelSpace (D.Punctured a) Y.metric.toUniformSpace.toTopologicalSpace _ :=
    @BorelSpace.mk _ Y.metric.toUniformSpace.toTopologicalSpace _ rfl
  set f : ↥(Y.interior p.1) → D.Punctured a := fun X => Y.glue p (Y.ofInterior p X)
  show (μHE[3] : Measure (D.Punctured a)) (range f) = _
  rw [← (Y.volume_interior p.1).1, ← Hyperbolic.UpperHalfSpace.hausdorffVolume_three_subtype]
  have h1 := (isometry_subtype_coe : Isometry (Subtype.val : range f → D.Punctured a))
    |>.euclideanHausdorffMeasure_image (d := 3) univ
  rw [image_univ, Subtype.range_coe] at h1
  rw [h1, ← Hyperbolic.hausdorffVolume_eq]
  refine (Hyperbolic.hausdorffVolume_eq_of_locally_isometric 3 (rangeFactorization f)
    (F := univ) (fun X => ?_) MeasurableSet.univ (fun X _ Z _ h => Subtype.ext
      (Y.eq_of_glue_eq X (congrArg Subtype.val h)).2)
    (by rw [image_univ]; exact rangeFactorization_surjective.range_eq)).trans
    (Hyperbolic.hausdorffVolume_eq 3 _).symm
  obtain ⟨r, hr, hiso, hback⟩ := Y.exists_ball_interior p X
  refine ⟨r, hr, fun Z hZ Z' hZ' => hiso Z Z' hZ hZ', ?_⟩
  have hXX : dist X X < r := by simpa using hr
  ext ⟨w, Z, rfl⟩
  constructor
  · rintro ⟨Z', hZ', he⟩
    rw [← he]
    exact (hiso Z' X hZ' hXX).trans_lt hZ'
  · exact fun hZ => ⟨Z, hback Z hZ, rfl⟩

/-- **The volume of the model** is twice the sum of the volumes of the tetrahedra. -/
theorem metricVolume_metric :
    @Hyperbolic.deformedVolume.metricVolume _ Y.metric =
      ENNReal.ofReal (∑ v, 2 * (Y.tet v).volume) := by
  let _ : MetricSpace (D.Punctured a) := Y.metric
  let _ : MeasurableSpace (D.Punctured a) :=
    @borel _ Y.metric.toUniformSpace.toTopologicalSpace
  have : @BorelSpace (D.Punctured a) Y.metric.toUniformSpace.toTopologicalSpace _ :=
    @BorelSpace.mk _ Y.metric.toUniformSpace.toTopologicalSpace _ rfl
  show (μHE[3] : Measure (D.Punctured a)) univ = _
  have htotal : ENNReal.ofReal (∑ v, 2 * (Y.tet v).volume) =
      ∑ p : Fin g × Bool, hyperbolicMeasure (Y.tet p.1).toSet := by
    rw [Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg
      fun v _ => (mul_nonneg zero_le_two ENNReal.toReal_nonneg : 0 ≤ 2 * (Y.tet v).volume)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_bool, ENNReal.ofReal_mul zero_le_two,
      UpperHalfSpace.TruncatedTetrahedron.volume,
      ENNReal.ofReal_toReal (Y.tet v).hyperbolicMeasure_toSet_lt_top.ne, ENNReal.ofReal_ofNat,
      two_mul]
  rw [htotal]
  refine le_antisymm ?_ ?_
  · have huniv : (univ : Set (D.Punctured a)) = ⋃ p, range (Y.glue p) :=
      (eq_univ_of_forall fun x => mem_iUnion.2 (Y.exists_glue_eq x)).symm
    rw [huniv]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have hlip : LipschitzOnWith 1 (Y.glue p) univ :=
      (LipschitzWith.of_dist_le_mul fun X Z => by
        rw [NNReal.coe_one, one_mul]; exact Y.metric_dist_glue_le p X Z).lipschitzOnWith
    have h := Hyperbolic.hausdorffVolumeOn_image_le 3 hlip
    rw [image_univ, ENNReal.coe_one, one_pow, one_mul, Hyperbolic.hausdorffVolumeOn_univ,
      Hyperbolic.UpperHalfSpace.hausdorffVolume_three_subtype, (Y.volume_interior p.1).2] at h
    exact h
  · set φ := fun (p : Fin g × Bool) (X : ↥(Y.interior p.1)) =>
      Y.glue p (Y.ofInterior p X) with hφ
    have hopen : ∀ p, IsOpen[instTopologicalSpaceSubtype] (range (φ p)) := fun p => by
      refine Y.isOpen_of_preimage fun q => ?_
      have hpre : Y.glue q ⁻¹' range (φ p) =
          {Z | q = p ∧ Z.1 ∈ Y.interior p.1} := by
        ext Z
        constructor
        · rintro ⟨X, hX⟩
          obtain ⟨h1, h2⟩ := Y.eq_of_glue_eq X hX
          exact ⟨h1.symm, (show X.1 = Z.1 from h2) ▸ X.2⟩
        · rintro ⟨rfl, hZ⟩
          exact ⟨⟨Z.1, hZ⟩, rfl⟩
      rw [hpre]
      by_cases hqp : q = p
      · subst hqp
        simp only [true_and]
        exact (Y.isOpen_interior q.1).preimage continuous_subtype_val
      · simp [hqp]
    have hdisj : Pairwise (Function.onFun Disjoint fun p => range (φ p)) := fun p q hpq => by
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨X, rfl⟩ ⟨Z, hZ⟩
      exact hpq (Y.eq_of_glue_eq X hZ.symm).1
    have hmeas : ∀ p, (μHE[3] : Measure (D.Punctured a)) (range (φ p)) =
        hyperbolicMeasure (Y.tet p.1).toSet := fun p => Y.hausdorffVolumeOn_glue_interior p
    rw [← Finset.sum_congr rfl fun p _ => hmeas p,
      ← measure_biUnion_finset (fun p _ q _ h => hdisj h) fun p _ =>
        @IsOpen.measurableSet _ (range (φ p)) Y.metric.toUniformSpace.toTopologicalSpace _ _
          (show @IsOpen _ Y.metric.toUniformSpace.toTopologicalSpace (range (φ p)) from
            Y.metric_topology.symm ▸ hopen p)]
    exact measure_mono (subset_univ _)

end FundamentalShadowLink.BlockModel
