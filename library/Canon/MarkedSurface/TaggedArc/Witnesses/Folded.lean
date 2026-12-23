/-
The closed disc with one marked point on its circle and one at its centre, cut by a radius.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscArcs
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscFaces
import Canon.MarkedSurface.TaggedArc.Witnesses.SquareGeometry
import Canon.Surface.IdealTriangulation.Witnesses.FoldedDisc

/-!
# A self-folded triangle

The closed disc with the marked points `(-1, 0)` and `(0, 0)` is cut by the radius between them
into one self-folded triangle: the radius is the inner side and the boundary circle, a segment
with both ends at `(-1, 0)`, is the loop around it.
-/

open Set Metric Manifold Module Surface
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface.FoldedModel

open SquareModel

open Classical in
/-- The point `(-1, 0)` and the centre. -/
def marked : Finset Disc := {point 0 0 (by norm_num), west}

open Classical in
/-- The two marked points are those of `Surface.FoldedDisc`. -/
theorem coe_marked : (marked : Set Disc) = Surface.FoldedDisc.marks := by
  ext y
  rw [Finset.mem_coe, marked, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) <;> simp [Surface.FoldedDisc.marks, west]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl (ext_coords h0 h1)
    · exact Or.inr (ext_coords h0 h1)

/-- The coordinates of the marked points. -/
theorem mem_marked_iff' {y : Disc} : y ∈ marked ↔
    (y.val 0 = 0 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0) := by
  rw [← Finset.mem_coe, coe_marked]; rfl

/-- The sides of the folded triangle: the circle, the radius, the radius. -/
def side : Fin 1 → Fin 3 → Fin 1 ⊕ Fin 1 := fun _ => ![Sum.inr 0, Sum.inl 0, Sum.inl 0]

/-- The sides agree exactly when they do in `Surface.FoldedDisc`. -/
theorem side_eq_side_iff (k l : Fin 3) :
    side 0 k = side 0 l ↔ Surface.FoldedDisc.side () k = Surface.FoldedDisc.side () l := by
  revert k l; decide

/-- The disc without its marked points as one self-folded triangle. -/
def triangulation :
    Surface.IdealTriangulation {y : Disc // y ∉ marked} (Fin 1) (Fin 1 ⊕ Fin 1) :=
  IdealTriangulation.ofClosed (marked : Set Disc) side (by decide)
    (by unfold SideLeTwo; decide) (fun _ => Surface.FoldedDisc.toDisc)
    (fun _ => Surface.FoldedDisc.continuous_toDisc)
    (fun y hy => ⟨0, Surface.FoldedDisc.exists_toDisc_eq (coe_marked ▸ hy)⟩)
    (fun _ x => coe_marked ▸ Surface.FoldedDisc.toDisc_mem_marks_iff x)
    (fun p q => by
      obtain ⟨f, x⟩ := p
      obtain ⟨g, y⟩ := q
      obtain rfl : f = 0 := Subsingleton.elim _ _
      obtain rfl : g = 0 := Subsingleton.elim _ _
      refine (Surface.FoldedDisc.toDisc_eq_iff ⟨(), x⟩ ⟨(), y⟩).trans (or_congr ?_ ?_)
      · simp
      · constructor
        · rintro ⟨k, l, hne, hs, h⟩
          exact ⟨k, l, fun e => hne (by simp_all), (side_eq_side_iff k l).2 hs, h⟩
        · rintro ⟨k, l, hne, hs, h⟩
          exact ⟨k, l, fun e => hne (by simp_all), (side_eq_side_iff k l).1 hs, h⟩)

/-- The face map of the folded triangle. -/
theorem triangulation_faceMap (f : Fin 1) (x : idealTriangle) :
    (triangulation.faceMap f x).1 = Surface.FoldedDisc.toDisc (toSimplex x) :=
  rfl

/-- The boundary edge is the circle. -/
theorem triangulation_isBoundaryEdge_iff (e : Fin 1 ⊕ Fin 1) :
    triangulation.IsBoundaryEdge e ↔ e.isRight := by
  have key : ∀ e : Fin 1 ⊕ Fin 1, (∃! p : Fin 1 × Fin 3, side p.1 p.2 = e) ↔ e.isRight = true := by
    unfold ExistsUnique
    decide
  exact key e

/-- The folded triangle is positively oriented. -/
theorem positive (f : Fin 1) : IsPositiveFaceMap (ClosedBall.orientation 2)
    fun x => (triangulation.faceMap f x).1 := by
  refine DiscModel.isPositiveFaceMap_of_val Surface.FoldedDisc.planeMap (fun p hp => ?_)
    fun p hp _ => ?_
  · have hne : 1 - p 1 ≠ 0 := by
      have h0 := hp 0
      have h1 := hp 1
      simp [planeToTriangle] at h0 h1
      linarith
    refine ⟨(Surface.FoldedDisc.contDiffAt_planeMap hne).of_le (by simp), ?_⟩
    have h := Surface.FoldedDisc.det_fderiv_planeMap_pos hne
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have h' : b.det (⇑(fderiv ℝ Surface.FoldedDisc.planeMap p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ b) =
        LinearMap.det (fderiv ℝ Surface.FoldedDisc.planeMap p :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [b.det_comp, b.det_self, mul_one]
    rw [← h']
    simpa [b, Function.comp_def] using h
  · rw [triangulation_faceMap, Surface.FoldedDisc.planeMap_eq]
    rfl

/-- The parametrised radius from `(-1, 0)` to the centre. -/
def radiusPath (t : unitInterval) : Disc :=
  point ((t : ℝ) - 1) 0 (by nlinarith [t.2.1, t.2.2])

/-- The radius. -/
def radius : Set Disc := range radiusPath

/-- The points of the radius. -/
theorem mem_radius_iff (y : Disc) : y ∈ radius ↔ y.val 1 = 0 ∧ y.val 0 ≤ 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, by simp [radiusPath]; linarith [t.2.2]⟩
  · rintro ⟨h1, h0⟩
    have hs := sq_add_sq_le y
    refine ⟨⟨y.val 0 + 1, by nlinarith, by linarith⟩, ext_coords ?_ ?_⟩
    · simp [radiusPath]
    · simp [radiusPath, h1]

/-- The parametrised radius is continuous. -/
theorem continuous_radiusPath : Continuous radiusPath := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The radius represents an arc exactly if it cuts out no unpunctured monogon or
digon. -/
theorem isSimpleArcCurve_radius_iff : IsSimpleArcCurve (𝓡∂ 2) marked radius ↔
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked radius := by
  refine and_iff_right ⟨radiusPath, continuous_radiusPath, rfl, ?_, ?_, fun s t h => Or.inl ?_,
    fun t n0 n1 => ?_⟩
  · rw [mem_marked_iff']; simp [radiusPath]
  · rw [mem_marked_iff']; simp [radiusPath]
  · have := congrArg (fun y : Disc => y.val 0) h
    simp [radiusPath] at this
    exact Subtype.ext this
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    rw [mem_marked_iff', mem_boundary_iff]
    simp only [radiusPath, point_val_zero, point_val_one]
    refine ⟨?_, fun h => by nlinarith⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith

/-- The open disc slit along the radius, in the plane. -/
def slitDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ‖v‖ < 1 ∧ ¬ (v 1 = 0 ∧ v 0 ≤ 0)}

/-- The slit disc is connected. -/
theorem isPreconnected_slitDisc : IsPreconnected slitDisc := by
  have himg : slitDisc = (fun p : ℝ × ℝ => !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2]) ''
      (Ioo 0 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    ext v
    constructor
    · rintro ⟨hv, hs⟩
      let z : ℂ := ⟨v 0, v 1⟩
      have hz : ‖z‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
        rw [norm_sq_coords, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
      have hne : z ≠ 0 := fun h => hs
        ⟨by simpa [z] using congrArg Complex.im h, le_of_eq (by simpa [z] using congrArg Complex.re h)⟩
      have hlt : Complex.arg z < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) fun h => by
        rw [Complex.arg_eq_pi_iff] at h
        exact hs ⟨h.2, h.1.le⟩
      refine ⟨(‖z‖, Complex.arg z),
        ⟨⟨norm_pos_iff.2 hne, hz ▸ hv⟩, Complex.neg_pi_lt_arg z, hlt⟩, ?_⟩
      refine PiLp.ext fun i => ?_
      fin_cases i
      · simp [Complex.norm_mul_cos_arg, z]
      · simp [Complex.norm_mul_sin_arg, z]
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, hθ0, hθ1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [norm_sq_coords]
        simp
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        nlinarith
      · simp
        intro h
        rcases h with h | h
        · linarith
        · obtain rfl : θ = 0 := by
            rwa [Real.sin_eq_zero_iff_of_lt_of_lt hθ0 hθ1] at h
          rw [Real.cos_zero]
          linarith
  rw [himg]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ?_
  refine (Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i => ?_)).continuousOn
  fin_cases i <;> simp <;> fun_prop

/-- Every point of the open disc is in the closure of the slit disc. -/
theorem ball_subset_closure_slitDisc : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ closure slitDisc := by
  intro v hv
  by_cases h : v 1 = 0
  · refine mem_closure_of_tendsto (f := fun s : ℝ => v + s • EuclideanSpace.single (1 : Fin 2) 1)
      (b := 𝓝[≠] (0 : ℝ)) ?_ ?_
    · have hc : Continuous fun s : ℝ => v + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hc : Continuous fun s : ℝ => v + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        fun_prop
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
          v + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ ball 0 1 :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa using hv)))
      filter_upwards [h1, self_mem_nhdsWithin] with s hs hne
      exact ⟨mem_ball_zero_iff.1 hs, fun hc => hne (by simpa [h] using hc.1)⟩
  · exact subset_closure ⟨mem_ball_zero_iff.1 hv, fun hc => h hc.1⟩

/-- The radius cuts out no unpunctured monogon or digon. -/
theorem not_cutsOut_radius : ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked radius := by
  classical
  rintro ⟨e, hc, hinj, hsub, hsup, hM⟩
  have hB := DiscModel.injOn_ball hinj
  have hopen := DiscModel.isOpen_planeRead_image hc hB
  have hK : IsClosed (ClosedBall.val '' range e) :=
    ((isCompact_range hc).image ClosedBall.continuous_val).isClosed
  have hfR : DiscModel.planeRead e '' ball 0 1 ⊆ ClosedBall.val '' range e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨e ⟨w, ball_subset_closedBall hw⟩, mem_range_self _,
      (DiscModel.planeRead_coe e ⟨w, ball_subset_closedBall hw⟩).symm⟩
  have hball : DiscModel.planeRead e '' ball 0 1 ⊆ ball 0 1 := by
    have h1 : DiscModel.planeRead e '' ball 0 1 ⊆ closedBall 0 1 := fun w hw => by
      obtain ⟨y, -, rfl⟩ := hfR hw
      exact mem_closedBall_zero_iff.2 y.norm_val_le
    exact (interior_maximal h1 hopen).trans (interior_closedBall _ one_ne_zero).le
  obtain ⟨v, hv, hvS⟩ : ∃ v ∈ DiscModel.planeRead e '' ball 0 1, v ∈ slitDisc := by
    obtain ⟨v, hv⟩ : (DiscModel.planeRead e '' ball 0 1).Nonempty :=
      ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩
    obtain ⟨w, hw, hwS⟩ := mem_closure_iff.1 (ball_subset_closure_slitDisc (hball hv)) _ hopen hv
    exact ⟨w, hw, hwS⟩
  have hin : ∀ u ∈ slitDisc, u ∈ ClosedBall.val '' range e →
      u ∈ DiscModel.planeRead e '' ball 0 1 := by
    rintro _ ⟨hu1, hu2⟩ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => ?_),
      DiscModel.planeRead_coe e z⟩
    rcases hsup ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩ with hd | hb
    · exact hu2 ((mem_radius_iff _).1 hd)
    · rw [ClosedBall.boundary_eq] at hb
      exact hu1.ne hb
  have hside : slitDisc ⊆ ClosedBall.val '' range e := by
    intro w hw
    by_contra hwK
    obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_slitDisc _ (ClosedBall.val '' range e)ᶜ hopen
      hK.isOpen_compl (fun u hu => (em _).imp (hin u hu) id) ⟨v, hvS, hv⟩ ⟨w, hw, hwK⟩
    exact hu2 (hfR hu1)
  have hfull : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ClosedBall.val '' range e :=
    ball_subset_closure_slitDisc.trans (hK.closure_subset_iff.2 hside)
  -- the middle of the radius has one preimage, on the circle, and is inner
  let q : Disc := point (-1 / 2) 0 (by norm_num)
  obtain ⟨z, hz, hzq⟩ := hsub ((mem_radius_iff q).2 ⟨rfl, by norm_num [q]⟩)
  have huniq : ∀ a b, e a ∉ marked → e a = e b → a = b := fun a b h hab => by
    rcases hinj a b hab with h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' h
  let V : Set (EuclideanSpace ℝ (Fin 2)) := ball q.val (1 / 4)
  have hV : ∀ u ∈ V, u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ∀ y : Disc, y.val = u → y ∉ marked := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hq : ‖q.val‖ = 1 / 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by
      rw [norm_sq_coords]; simp [q]; norm_num)
    refine ⟨mem_ball_zero_iff.2 ?_, fun y hy hm => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' u q.val]
    · have h0 : |u 0 - q.val 0| ≤ ‖u - q.val‖ := by
        simpa using PiLp.norm_apply_le (u - q.val) 0
      rw [abs_le] at h0
      rcases mem_marked_iff'.1 hm with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hy] at h <;>
        simp [h, show q.val 0 = -1 / 2 from rfl] at h0 <;> linarith
  have hex : ∀ u ∈ V, ∃ w, (e w).val = u := fun u hu => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hfull (hV u hu).1
    exact ⟨w, hw⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun u =>
    if h : ∃ w, (e w).val = u then (h.choose : ℂ) else 0
  have hg : ∀ u ∈ V, ∀ w, (e w).val = u → g u = w := by
    intro u hu w hw
    have h : ∃ w, (e w).val = u := ⟨w, hw⟩
    simp only [g, dif_pos h]
    exact congrArg Subtype.val (huniq _ w ((hV u hu).2 _ h.choose_spec)
      (ClosedBall.ext (h.choose_spec.trans hw.symm)))
  have hgc : ContinuousOn g V := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨(fun w => (e w).val) '' (Subtype.val ⁻¹' t),
      ((ht.preimage continuous_subtype_val).isCompact.image
        (ClosedBall.continuous_val.comp hc)).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨hu, huV⟩
      obtain ⟨w, hw⟩ := hex u huV
      rw [mem_preimage, hg u huV w hw] at hu
      exact ⟨⟨w, hu, hw⟩, huV⟩
    · rintro ⟨⟨w, hw, rfl⟩, huV⟩
      refine ⟨?_, huV⟩
      rw [mem_preimage, hg _ huV w rfl]
      exact hw
  have hginj : InjOn g V := by
    intro a ha b hb hab
    obtain ⟨w, hw⟩ := hex a ha
    obtain ⟨w', hw'⟩ := hex b hb
    rw [hg a ha w hw, hg b hb w' hw'] at hab
    rw [← hw, ← hw', Subtype.ext hab]
  have himg : IsOpen (g '' V) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp)
      Complex.finrank_real_complex isOpen_ball hgc hginj
  have hsubB : g '' V ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw⟩ := hex u hu
    rw [hg u hu w hw]
    exact w.2
  have hqV : q.val ∈ V := mem_ball_self (by norm_num)
  have hzball := interior_maximal hsubB himg ⟨q.val, hqV, hg _ hqV z (by rw [hzq])⟩
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hzball
  exact hzball.ne (mem_sphere_zero_iff_norm.1 hz)

/-- The radius represents an arc. -/
theorem isSimpleArcCurve_radius : IsSimpleArcCurve (𝓡∂ 2) marked radius :=
  isSimpleArcCurve_radius_iff.2 not_cutsOut_radius

/-- The arc of the radius, labelled. -/
def arcs (_ : Fin 1) : Arc (𝓡∂ 2) marked := Arc.mk radius isSimpleArcCurve_radius

/-- The edge of the radius in the disc. -/
theorem image_edgeSet : Subtype.val '' triangulation.edgeSet (Sum.inl 0) =
    radiusPath '' {t | t ≠ 0 ∧ t ≠ 1} := by
  ext y
  constructor
  · rintro ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    rw [triangulation_faceMap]
    have hnot : Surface.FoldedDisc.toDisc (toSimplex x) ∉ marked := by
      rw [← triangulation_faceMap f x]; exact (triangulation.faceMap f x).2
    obtain ⟨a0, a1, a2, as, -⟩ := idealTriangle_facts x
    have hk' : k = 1 ∨ k = 2 := by
      have hk : side f k = Sum.inl 0 := hk
      fin_cases k <;> simp [side] at hk ⊢
    have hY : Surface.FoldedDisc.foldY x.1 = 0 ∧ Surface.FoldedDisc.foldX x.1 ≤ 0 := by
      have key : Real.sin (Surface.FoldedDisc.ang x.1) = 0 ∧
          Real.cos (Surface.FoldedDisc.ang x.1) = -1 ∨ x.1 0 + x.1 1 = 0 := by
        by_cases hs : x.1 0 + x.1 1 = 0
        · exact Or.inr hs
        left
        rcases hk' with rfl | rfl
        · have hx0 : x.1 0 = 0 := hx
          have h1 : x.1 1 ≠ 0 := by simpa [hx0] using hs
          simp [Surface.FoldedDisc.ang, hx0, h1]
          norm_num
        · have hx1 : x.1 1 = 0 := hx
          simp [Surface.FoldedDisc.ang, hx1]
      rcases key with ⟨hs, hc⟩ | h
      · simp [Surface.FoldedDisc.foldY, Surface.FoldedDisc.foldX, hs, hc]
        linarith
      · simp [Surface.FoldedDisc.foldY, Surface.FoldedDisc.foldX, h]
    obtain ⟨t, ht⟩ := (mem_radius_iff _).2
      (show (Surface.FoldedDisc.toDisc (toSimplex x)).val 1 = 0 ∧
        (Surface.FoldedDisc.toDisc (toSimplex x)).val 0 ≤ 0 from hY)
    refine ⟨t, ⟨?_, ?_⟩, ht⟩ <;> rintro rfl <;> refine hnot (ht ▸ ?_) <;>
      rw [mem_marked_iff'] <;> simp [radiusPath]
  · rintro ⟨t, ⟨n0, n1⟩, rfl⟩
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    let x : idealTriangle := ⟨![1 - (t : ℝ), 0, t], mem_idealTriangle_iff.2
      ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
        fin_cases j <;> simp <;> first | linarith | exact n0 | exact n1⟩⟩
    refine ⟨_, ⟨0, 2, x, rfl, rfl, rfl⟩, ?_⟩
    rw [triangulation_faceMap]
    refine ext_coords ?_ ?_
    · show Surface.FoldedDisc.foldX x.1 = _
      simp [Surface.FoldedDisc.foldX, Surface.FoldedDisc.ang, x, radiusPath]
    · show Surface.FoldedDisc.foldY x.1 = _
      simp [Surface.FoldedDisc.foldY, Surface.FoldedDisc.ang, x, radiusPath]

/-- The closure of the edge of the radius is the radius. -/
theorem closure_edgeSet : closure (Subtype.val '' triangulation.edgeSet (Sum.inl 0)) = radius := by
  rw [image_edgeSet]
  refine subset_antisymm (closure_minimal (image_subset_range _ _)
    (isCompact_range continuous_radiusPath).isClosed) ?_
  rintro _ ⟨t, rfl⟩
  refine image_closure_subset_closure_image continuous_radiusPath ⟨t, ?_, rfl⟩
  have hpre : {s : unitInterval | s ≠ 0 ∧ s ≠ 1} = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 := by
    ext s
    exact ⟨fun h => ⟨lt_of_le_of_ne s.2.1 fun e => h.1 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => h.2 (Subtype.ext e)⟩,
      fun h => ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩⟩
  rw [hpre, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, Set.inter_eq_right.2 Ioo_subset_Icc_self,
    closure_Ioo zero_ne_one]
  exact t.2

/-- The folded disc, as a realisation. -/
def realisation : Realisation (ClosedBall.orientation 2) arcs where
  faceCount := 1
  segmentCount := 1
  triangulation := triangulation
  isBoundaryEdge_iff := triangulation_isBoundaryEdge_iff
  isRepresentative i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [closure_edgeSet]
    exact ⟨isSimpleArcCurve_radius, rfl⟩
  positive := positive

end MarkedSurface.FoldedModel
