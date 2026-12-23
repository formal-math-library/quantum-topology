/-
The annulus with one marked point on each boundary circle, cut by two arcs into two triangles.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Lemmas.Surface.PositiveFaceMap
import Canon.Lemmas.Skein.PlaneDiscs
import Canon.Skein.Muller.Witnesses.AnnulusTriangles

/-!
# The annulus cut by two parallel arcs

The annulus with the marks `lowMark` and `highMark` of `Skein.AnnulusTriangles` is cut by two arcs
between the marks into two triangles, each of which has both arcs as sides, in the same cyclic
order.  So the two arcs are twice adjacent in the same sense.
-/

open Set Metric Manifold Module Surface Surface.CutExamples Skein.AnnulusTriangles Filter
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace MarkedSurface.AnnulusModel

open Classical in
/-- The two marked points, one on each boundary circle. -/
def marked : Finset Annulus := {lowMark, highMark}

/-- The marked points as a set. -/
theorem coe_marked : (marked : Set Annulus) = {lowMark, highMark} := by
  classical simp [marked]

/-- The sides of the two triangles: the arcs `0`, `1` and the two boundary circles. -/
def side : Fin 2 → Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![![Sum.inr 0, Sum.inl 0, Sum.inl 1], ![Sum.inl 1, Sum.inr 1, Sum.inl 0]]

/-- The labels agree with those of `Skein.AnnulusTriangles.side`. -/
theorem side_eq_iff : ∀ f k g l, side f k = side g l ↔
    Skein.AnnulusTriangles.side f k = Skein.AnnulusTriangles.side g l := by
  unfold side Skein.AnnulusTriangles.side
  decide

/-- Two points are glued for the one labelling exactly when they are for the other. -/
theorem sideGlued_iff (p q : (_ : Fin 2) × idealTriangle) :
    SideGlued side p q ↔ SideGlued Skein.AnnulusTriangles.side p q := by
  simp only [SideGlued, side_eq_iff]

/-- The annulus cut into two ideal triangles. -/
def triangulation :
    Surface.IdealTriangulation {y : Annulus // y ∉ marked} (Fin 2) (Fin 2 ⊕ Fin 2) :=
  IdealTriangulation.ofClosed (marked : Set Annulus) side (by decide)
    (by unfold SideLeTwo; decide) closedFace continuous_closedFace
    (fun _ _ => exists_closedFace_eq _)
    (fun f x => by rw [coe_marked]; exact closedFace_mem_marks_iff f x)
    (fun p q => (closedFace_eq_iff p q).trans (or_congr_right (sideGlued_iff p q).symm))

/-- The face maps of the cut annulus. -/
theorem triangulation_faceMap (f : Fin 2) (x : idealTriangle) :
    (triangulation.faceMap f x).1 = point (squarePoint f x.1) :=
  rfl

/-- The boundary edges are the two circles. -/
theorem triangulation_isBoundaryEdge_iff (e : Fin 2 ⊕ Fin 2) :
    triangulation.IsBoundaryEdge e ↔ e.isRight := by
  have key : ∀ e : Fin 2 ⊕ Fin 2, (∃! p : Fin 2 × Fin 3, side p.1 p.2 = e) ↔ e.isRight = true := by
    unfold ExistsUnique
    decide
  exact key e

/-- Both triangles are positively oriented. -/
theorem positive (f : Fin 2) : IsPositiveFaceMap Skein.AnnulusTriangles.orientation
    fun x => (triangulation.faceMap f x).1 := by
  refine isPositiveFaceMap_of_preservesAt _ fun p hp hpos => ?_
  have hval : ∀ q : EuclideanSpace ℝ (Fin 2), planeToTriangle q ∈ idealTriangle →
      planePoint f q ∈ strip := fun q hq => (squarePoint_mem hq.1).2
  let g : EuclideanSpace ℝ (Fin 2) → Annulus := fun q => point (planePoint f q)
  have hopen : planeToTriangle ⁻¹' idealTriangle ∈ 𝓝 p := by
    have hc : Continuous planeToTriangle := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [planeToTriangle] <;> fun_prop
    filter_upwards [Filter.eventually_all.2 fun i =>
      ((continuous_apply i).comp hc).continuousAt.eventually (lt_mem_nhds (hpos i))] with q hq
    exact planeToTriangle_mem_of_pos hq
  have hsm : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ g q := by
    filter_upwards [eventually_mem_nhds_iff.2 hopen] with q hq
    exact ((contMDiffOn_point.comp (contDiff_planePoint f).contMDiff.contMDiffOn hval) q
      (mem_of_mem_nhds hq)).contMDiffAt hq
  have hd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) g p := hsm.self_of_nhds.mdifferentiableAt (by simp)
  refine ⟨g, hd, hsm.mono fun q hq => hq.continuousAt, ?_,
    Eventually.of_forall fun q hq => (triangulation_faceMap f ⟨_, hq⟩).symm⟩
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_roundMap (q := planePoint f p)
    (by linarith [(hval p hp).2])
  have hev : toPlane ∘ g =ᶠ[𝓝 p] roundMap ∘ planePoint f :=
    Filter.mem_of_superset hopen fun q hq => toPlane_point (hval q hq)
  have hcomp := (hD.comp p ((contDiff_planePoint f).differentiable (by simp) p).hasFDerivAt)
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_toPlane (g p)) ?_
    ((contMDiff_toPlane (g p)).mdifferentiableAt (by simp)) hd
  refine ((PlaneDiscs.euclidean_preservesAt_iff (roundMap ∘ planePoint f) p).2
    ?_).congr_of_eventuallyEq hev.symm
  rw [hcomp.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos ?_ ?_
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    rw [Module.Basis.det_apply, Matrix.det_fin_two] at hdet
    simpa [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply] using hdet
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      (fderiv_planePoint f p _).1, (fderiv_planePoint f p _).2]
    fin_cases f <;> simp

/-! ### The two arcs -/

/-- The arc `i` in the strip, parametrised by its height. -/
def armPoint (i : Fin 2) (t : unitInterval) : EuclideanSpace ℝ (Fin 2) :=
  !₂[![1 - (t : ℝ), 0] i, (t : ℝ)]

/-- The arc `i`, parametrised by its height. -/
def path (i : Fin 2) (t : unitInterval) : Annulus := point (armPoint i t)

/-- The curve of the arc `i`. -/
def chord (i : Fin 2) : Set Annulus := range (path i)

/-- A point of the arc lies over the strip. -/
theorem armPoint_mem (i : Fin 2) (t : unitInterval) : armPoint i t ∈ strip := by
  simp [armPoint, strip, t.2.1, t.2.2]

/-- The height of a point under the strip. -/
theorem annulusHeight_point {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    annulusHeight (point q) = q 1 := by
  rw [point, annulusHeight_equiv, projIcc_of_mem zero_le_one hq]

/-- The height along an arc is the parameter. -/
theorem annulusHeight_path (i : Fin 2) (t : unitInterval) : annulusHeight (path i t) = t :=
  (annulusHeight_point (armPoint_mem i t)).trans (by simp [armPoint])

/-- The arcs are continuous. -/
theorem continuous_path (i : Fin 2) : Continuous (path i) := by
  refine contMDiffOn_point.continuousOn.comp_continuous ?_ (armPoint_mem i)
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- A point of the circle is unchanged by a full turn. -/
theorem point_one_left (v : ℝ) : point !₂[1, v] = point !₂[0, v] := by
  simp [point]

/-- Both arcs start at the lower mark. -/
theorem path_zero (i : Fin 2) : path i 0 = lowMark := by
  fin_cases i <;> simp [path, armPoint, lowMark, point_one_left]

/-- Both arcs end at the upper mark. -/
theorem path_one (i : Fin 2) : path i 1 = highMark := by
  fin_cases i <;> simp [path, armPoint, highMark]

/-- The height of the marks. -/
theorem annulusHeight_marks : annulusHeight lowMark = 0 ∧ annulusHeight highMark = 1 :=
  ⟨(annulusHeight_point (by simp [strip])).trans (by simp),
    (annulusHeight_point (by simp [strip])).trans (by simp)⟩

/-- The height of a marked point is `0` or `1`. -/
theorem annulusHeight_of_mem_marked {y : Annulus} (h : y ∈ marked) :
    annulusHeight y = 0 ∨ annulusHeight y = 1 := by
  rw [← Finset.mem_coe, coe_marked] at h
  rcases h with rfl | rfl
  exacts [Or.inl annulusHeight_marks.1, Or.inr annulusHeight_marks.2]

/-- The arc `i` represents an arc exactly if it cuts out no unpunctured monogon or digon. -/
theorem isSimpleArcCurve_chord_iff (i : Fin 2) : IsSimpleArcCurve (𝓡∂ 2) marked (chord i) ↔
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (chord i) := by
  refine and_iff_right ⟨path i, continuous_path i, rfl, ?_, ?_, fun s t h => Or.inl (Subtype.ext ?_),
    fun t h0 h1 => ?_⟩
  · rw [path_zero, ← Finset.mem_coe, coe_marked]; exact Or.inl rfl
  · rw [path_one, ← Finset.mem_coe, coe_marked]; exact Or.inr rfl
  · rw [← annulusHeight_path i s, h, annulusHeight_path]
  · have ne : ¬ (annulusHeight (path i t) = 0 ∨ annulusHeight (path i t) = 1) := by
      rw [annulusHeight_path]
      exact not_or.2 ⟨fun h => h0 (Subtype.ext h), fun h => h1 (Subtype.ext h)⟩
    exact ⟨fun h => ne (annulusHeight_of_mem_marked h),
      fun h => ne (annulusHeight_eq_of_mem_boundary h)⟩

/-- The point of angle `θ` on the circle of the disc. -/
def circlePoint (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (θ * Complex.I), by simp⟩

/-- A half circle joining a preimage of the lower mark to one of the upper mark crosses the arc
`i` at height `1/2`, if the circle goes into the arc and the boundary. -/
theorem exists_half {e : closedBall (0 : ℂ) 1 → Annulus} (hc : Continuous e) (i : Fin 2) {a : ℝ}
    (hends : (e (circlePoint a) = lowMark ∧ e (circlePoint (a + π)) = highMark) ∨
      (e (circlePoint a) = highMark ∧ e (circlePoint (a + π)) = lowMark))
    (hsub : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ chord i ∪ (𝓡∂ 2).boundary Annulus) :
    ∃ θ ∈ Ioo a (a + π), e (circlePoint θ) = path i ⟨1 / 2, by norm_num, by norm_num⟩ := by
  have hf : ContinuousOn (fun θ => annulusHeight (e (circlePoint θ))) (Icc a (a + π)) :=
    (continuous_annulusHeight.comp (hc.comp
      (Continuous.subtype_mk (by fun_prop) _))).continuousOn
  have hmem : (1 / 2 : ℝ) ∈ (fun θ => annulusHeight (e (circlePoint θ))) '' Icc a (a + π) := by
    have hle : a ≤ a + π := by linarith [Real.pi_pos]
    have h := intermediate_value_uIcc (a := a) (b := a + π) (by rwa [uIcc_of_le hle])
    rw [uIcc_of_le hle] at h
    refine h ?_
    obtain ⟨hl, hh⟩ := annulusHeight_marks
    rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, hl, hh, mem_uIcc] <;> norm_num
  obtain ⟨θ, hθ, hhalf : annulusHeight (e (circlePoint θ)) = 1 / 2⟩ := hmem
  obtain ⟨hl, hh⟩ := annulusHeight_marks
  refine ⟨θ, ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩, ?_⟩
  · rintro rfl
    rcases hends with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at hhalf <;> linarith
  · rintro rfl
    rcases hends with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rw [e1] at hhalf <;> linarith
  · rcases hsub ⟨circlePoint θ, by simp [circlePoint], rfl⟩ with ⟨t, ht⟩ | hb
    · rw [← ht, annulusHeight_path] at hhalf
      rw [← ht]
      exact congrArg _ (Subtype.ext hhalf)
    · rcases annulusHeight_eq_of_mem_boundary hb with h | h <;> rw [h] at hhalf <;> linarith

/-- The arc `i` cuts out no unpunctured monogon or digon: both halves of the circle of such a
disc would have to run along the arc. -/
theorem not_cutsOut_chord (i : Fin 2) :
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (chord i) := by
  rintro ⟨e, hc, hinj, hC, hsub, hM⟩
  have hm : ∀ y ∈ ({lowMark, highMark} : Set Annulus), ∀ z, e z = y →
      z = circlePoint 0 ∨ z = circlePoint π := fun y hy z hz => by
    have hz' : e z ∈ marked := by rwa [hz, ← Finset.mem_coe, coe_marked]
    rcases (hM z hz').1 with h | h
    · exact Or.inl (Subtype.ext (by simpa [circlePoint] using h))
    · exact Or.inr (Subtype.ext (by simpa [circlePoint] using h))
  obtain ⟨zl, -, hzl⟩ := hC (show lowMark ∈ chord i from ⟨0, path_zero i⟩)
  obtain ⟨zh, -, hzh⟩ := hC (show highMark ∈ chord i from ⟨1, path_one i⟩)
  have hne : zl ≠ zh := fun h => lowMark_ne_highMark (by rw [← hzl, h, hzh])
  have hends : (e (circlePoint 0) = lowMark ∧ e (circlePoint π) = highMark) ∨
      (e (circlePoint 0) = highMark ∧ e (circlePoint π) = lowMark) := by
    rcases hm _ (Or.inl rfl) zl hzl with rfl | rfl <;>
      rcases hm _ (Or.inr rfl) zh hzh with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨hzl, hzh⟩
    · exact Or.inr ⟨hzh, hzl⟩
    · exact absurd rfl hne
  have htwo : circlePoint (π + π) = circlePoint 0 := Subtype.ext (by
    simp only [circlePoint]
    rw [show ((π + π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
    simp)
  obtain ⟨θ, hθ, eθ⟩ := exists_half hc i (a := 0) (by rwa [zero_add]) hsub
  obtain ⟨φ, hφ, eφ⟩ := exists_half hc i (a := π) (by rw [htwo]; tauto) hsub
  have hy : e (circlePoint θ) ∉ marked := fun h => by
    have := annulusHeight_of_mem_marked h
    rw [eθ, annulusHeight_path] at this
    norm_num at this
  rcases hinj _ _ (eθ.trans eφ.symm) with h | ⟨h, -⟩
  · have him := congrArg Complex.im (congrArg Subtype.val h)
    simp only [circlePoint, Complex.exp_ofReal_mul_I_im] at him
    have h1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have h2 : 0 < Real.sin (φ - π) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    rw [Real.sin_sub_pi] at h2
    linarith
  · exact hy h

/-- The arc `i` is the curve of an arc. -/
theorem isSimpleArcCurve_chord (i : Fin 2) : IsSimpleArcCurve (𝓡∂ 2) marked (chord i) :=
  (isSimpleArcCurve_chord_iff i).2 (not_cutsOut_chord i)

/-- The two arcs. -/
def arcs (i : Fin 2) : Arc (𝓡∂ 2) marked := Arc.mk (chord i) (isSimpleArcCurve_chord i)

/-- The edge of the arc `i` is the arc without its ends. -/
theorem image_edgeSet (i : Fin 2) :
    Subtype.val '' triangulation.edgeSet (Sum.inl i) = path i '' {t | t ≠ 0 ∧ t ≠ 1} := by
  ext y
  constructor
  · rintro ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
    rw [triangulation_faceMap]
    have mk : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≠ 0 → t ≠ 1 →
        point (squarePoint f x.1) = point !₂[![1 - t, 0] i, t] →
        point (squarePoint f x.1) ∈ path i '' {t | t ≠ 0 ∧ t ≠ 1} := fun t h0 h1 n0 n1 h =>
      ⟨⟨t, h0, h1⟩, ⟨fun e => n0 (congrArg Subtype.val e), fun e => n1 (congrArg Subtype.val e)⟩,
        h.symm⟩
    have hk' : side f k = Sum.inl i := hk
    fin_cases f <;> fin_cases k <;> simp [side] at hk' <;> subst hk' <;> simp at hx
    · refine mk ((x : Fin 3 → ℝ) 2) a2 (by linarith) (fun h => b1.ne (by linarith)) b2.ne ?_
      simp [squarePoint]
      congr 2
      simp
      linarith
    · refine mk ((x : Fin 3 → ℝ) 2) a2 (by linarith) (fun h => b0.ne (by linarith)) b2.ne ?_
      simp [squarePoint, hx]
    · refine mk ((x : Fin 3 → ℝ) 1) a1 (by linarith) (fun h => b0.ne (by linarith)) b1.ne ?_
      simp [squarePoint, hx, point_one_left]
    · refine mk ((x : Fin 3 → ℝ) 2) a2 (by linarith) (fun h => b0.ne (by linarith)) b2.ne ?_
      simp [squarePoint, hx]
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    fin_cases i
    · let x : idealTriangle := ⟨![0, 1 - (t : ℝ), t], mem_idealTriangle_iff.2
        ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
          fin_cases j <;> simp <;> first | linarith | exact h0 | exact h1⟩⟩
      refine ⟨_, ⟨0, 1, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap]
      simp [x, squarePoint, path, armPoint]
    · let x : idealTriangle := ⟨![1 - (t : ℝ), 0, t], mem_idealTriangle_iff.2
        ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
          fin_cases j <;> simp <;> first | linarith | exact h0 | exact h1⟩⟩
      refine ⟨_, ⟨0, 2, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap]
      simp [x, squarePoint, path, armPoint]

/-- The closure of an edge is the arc with its two ends. -/
theorem closure_edgeSet (i : Fin 2) :
    closure (Subtype.val '' triangulation.edgeSet (Sum.inl i)) = chord i := by
  rw [image_edgeSet]
  refine subset_antisymm
    (closure_minimal (image_subset_range _ _) (isCompact_range (continuous_path i)).isClosed) ?_
  rintro _ ⟨t, rfl⟩
  refine image_closure_subset_closure_image (continuous_path i) ⟨t, ?_, rfl⟩
  have hpre : {s : unitInterval | s ≠ 0 ∧ s ≠ 1} = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 := by
    ext s
    exact ⟨fun h => ⟨lt_of_le_of_ne s.2.1 fun e => h.1 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => h.2 (Subtype.ext e)⟩,
      fun h => ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩⟩
  rw [hpre, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, Set.inter_eq_right.2 Ioo_subset_Icc_self,
    closure_Ioo zero_ne_one]
  exact t.2

/-- The annulus cut by its two arcs, as a realisation. -/
def realisation : Realisation Skein.AnnulusTriangles.orientation arcs where
  faceCount := 2
  segmentCount := 2
  triangulation := triangulation
  isBoundaryEdge_iff := triangulation_isBoundaryEdge_iff
  isRepresentative i := by
    rw [closure_edgeSet]
    exact ⟨isSimpleArcCurve_chord i, rfl⟩
  positive := positive

end MarkedSurface.AnnulusModel
