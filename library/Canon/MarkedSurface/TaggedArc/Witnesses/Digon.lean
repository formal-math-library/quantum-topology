/-
The disc with two marked points on its circle and one inside, cut by an arc and a loop around it.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscArcs
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscFaces
import Canon.MarkedSurface.TaggedArc.Witnesses.DigonGeometry

/-!
# The once-punctured digon cut with a self-folded triangle

The closed disc with the marked points `(-1, 0)`, `(1, 0)` and the puncture `(-1/4, 0)` is cut by
the segment from `(-1, 0)` to the puncture and the circle through `(-1, 0)` around it into a
self-folded triangle and a triangle whose other two sides are the boundary segments.
-/

open Set Metric Manifold Module Surface Real
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface.DigonModel

open SquareModel

/-- The puncture. -/
def centre : Disc := point (-1 / 4) 0 (by norm_num)

open Classical in
/-- The puncture and the two points of the circle. -/
def marked : Finset Disc := {centre, west, east}

open Classical in
/-- The coordinates of the marked points. -/
theorem mem_marked_iff' {y : Disc} : y ∈ marked ↔
    (y.val 0 = -1 / 4 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0) ∨
      (y.val 0 = 1 ∧ y.val 1 = 0) := by
  simp only [marked, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [centre, west, east]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl (ext_coords h0 h1)
    · exact Or.inr (Or.inl (ext_coords h0 h1))
    · exact Or.inr (Or.inr (ext_coords h0 h1))

/-- The inner map meets the marked points exactly at the vertices. -/
theorem inner_mem_marked_iff (x : stdSimplex ℝ (Fin 3)) :
    inner x ∈ marked ↔ ∃ i, x.1 i = 1 := by
  rw [← FoldedDisc.fold_eq_mark_iff x.2, mem_marked_iff']
  have hle := FoldedDisc.sq_add_sq_le x.2
  simp only [inner, point_val_zero, point_val_one]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exfalso; nlinarith
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1] <;> norm_num

/-- The outer map meets the marked points exactly at the vertices. -/
theorem outer_mem_marked_iff (x : stdSimplex ℝ (Fin 3)) :
    outer x ∈ marked ↔ ∃ i, x.1 i = 1 := by
  rw [mem_marked_iff']
  obtain ⟨hs0, hs1⟩ := radiusAt_mem x.2
  have hs := FoldedDisc.sum_three x.2
  have x0 := x.2.1 0
  have x1 := x.2.1 1
  have x2 := x.2.1 2
  simp only [outer, point_val_zero, point_val_one]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hi : x.1 ∈ idealTriangle := mem_idealTriangle_iff.2 ⟨x.2.1, hs, hne⟩
    have hc := one_add_cos_pos (turn_mem ⟨x.1, hi⟩)
    have hc' := cos_le_one (π * turn x.1)
    simp only at hc
    rcases h with ⟨h0, h1⟩ | ⟨h0, -⟩ | ⟨h0, h1⟩
    · have q := out_sq x.1 (1 / 4)
      rw [h0, h1] at q
      have := mul_nonneg (mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ radiusAt x.1))
        (by linarith : (0 : ℝ) ≤ radiusAt x.1 - 3 / 4)
      nlinarith
    · unfold outX at h0
      exact absurd (by linarith) (mul_pos hc (by linarith : 0 < radiusAt x.1)).ne'
    · unfold outX at h0
      have hs' : radiusAt x.1 = 1 := by nlinarith
      have hcos : cos (π * turn x.1) = 1 := by nlinarith
      have ht : turn x.1 = 0 := by
        obtain ⟨l, r⟩ := turn_mem ⟨x.1, hi⟩
        simp only at l r
        obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hcos
        have hπ := pi_pos
        have h2 : (2 * n : ℝ) = turn x.1 := mul_left_cancel₀ hπ.ne' (by linarith)
        have h3 : ((-1 : ℤ) : ℝ) < 2 * n ∧ (2 * n : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; rw [h2]; exact ⟨l, r⟩
        have h4 : -1 < 2 * n ∧ 2 * n < 1 := by exact_mod_cast h3
        obtain rfl : n = 0 := by omega
        simpa using h2.symm
      unfold radiusAt near at hs'
      unfold turn at ht
      by_cases hd : x.1 0 * x.1 2 + x.1 1 = 0
      · rcases turn_of_denom_eq_zero x.2 hd with e | e <;> unfold turn at e <;> linarith
      · have hp : x.1 0 * x.1 2 = 0 := by
          have : x.1 0 * x.1 2 / (x.1 0 * x.1 2 + x.1 1) = 0 := by linarith
          exact (div_eq_zero_iff.1 this).resolve_right hd
        rw [show x.1 2 = x.1 0 by linarith, mul_self_eq_zero] at hp
        exact hne 1 (by linarith)
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi
    · rw [outX, outY, turn, show x.1 2 = 0 by linarith, hi]
      simp
    · refine Or.inr (Or.inr ?_)
      rw [outX, outY, radiusAt, near, turn, show x.1 0 = 0 by linarith,
        show x.1 2 = 0 by linarith]
      norm_num
    · rw [outX, outY, turn, show x.1 0 = 0 by linarith, hi]
      simp

/-- The sides: the loop around the arc and the arc twice; the lower segment, the upper segment
and the loop. -/
def side : Fin 2 → Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![![Sum.inl 1, Sum.inl 0, Sum.inl 0], ![Sum.inr 0, Sum.inr 1, Sum.inl 1]]

/-- The maps of the two triangles. -/
def face : Fin 2 → stdSimplex ℝ (Fin 3) → Disc := ![inner, outer]

/-- The maps identify exactly the glued points. -/
theorem face_eq_iff (p q : (_ : Fin 2) × idealTriangle) :
    face p.1 (toSimplex p.2) = face q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  have aux : ∀ (f g : Fin 2) (k l : Fin 3), (f, k) ≠ (g, l) → side f k = side g l →
      (f = 0 ∧ g = 0 ∧ k = 1 ∧ l = 2) ∨ (f = 0 ∧ g = 0 ∧ k = 2 ∧ l = 1) ∨
      (f = 0 ∧ g = 1 ∧ k = 0 ∧ l = 2) ∨ (f = 1 ∧ g = 0 ∧ k = 2 ∧ l = 0) := by
    unfold side; decide
  constructor
  · intro h
    fin_cases f <;> fin_cases g
    · change inner _ = inner _ at h
      rw [inner_eq_iff] at h
      rcases (FoldedDisc.toDisc_eq_iff ⟨(), x⟩ ⟨(), y⟩).1 h with e | ⟨k, l, hne, hs, r⟩
      · simp_all
      · right
        have : ∀ k l : Fin 3, k ≠ l → FoldedDisc.side () k = FoldedDisc.side () l →
            side 0 k = side 0 l := by unfold side FoldedDisc.side; decide
        exact ⟨k, l, fun e => hne (by simp_all), this k l (fun e => hne (by simp_all)) hs, r⟩
    · obtain ⟨e2, e1, e3, e4⟩ := (inner_eq_outer_iff x y).1 h
      exact Or.inr ⟨0, 2, by simp, rfl, e2, e1, e3, e4⟩
    · obtain ⟨e2, e1, e3, e4⟩ := (inner_eq_outer_iff y x).1 h.symm
      exact Or.inr ⟨2, 0, by simp, rfl, e1, e2, e4.symm, e3.symm⟩
    · obtain rfl : x = y := outer_injOn h
      exact Or.inl rfl
  · rintro (h | ⟨k, l, hne, hs, h1, h2, h3, h4⟩)
    · rw [h]
    · rcases aux f g k l hne hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact (inner_eq_iff _ _).2 ((FoldedDisc.toDisc_eq_iff ⟨(), x⟩ ⟨(), y⟩).2
          (Or.inr ⟨1, 2, by simp, rfl, h1, h2, h3, h4⟩))
      · exact (inner_eq_iff _ _).2 ((FoldedDisc.toDisc_eq_iff ⟨(), x⟩ ⟨(), y⟩).2
          (Or.inr ⟨2, 1, by simp, rfl, h1, h2, h3, h4⟩))
      · exact (inner_eq_outer_iff x y).2 ⟨h1, h2, h3, h4⟩
      · exact ((inner_eq_outer_iff y x).2 ⟨h2, h1, h4.symm, h3.symm⟩).symm

/-- The digon without its marked points as two ideal triangles. -/
def triangulation :
    Surface.IdealTriangulation {y : Disc // y ∉ marked} (Fin 2) (Fin 2 ⊕ Fin 2) :=
  IdealTriangulation.ofClosed (marked : Set Disc) side (by unfold side; decide)
    (by unfold SideLeTwo side; decide) face
    (fun f => by fin_cases f; exacts [continuous_inner, continuous_outer])
    (fun y hy => by
      rcases le_or_gt ((y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2) (9 / 16) with h | h
      · obtain ⟨x, hx⟩ := exists_inner_eq h fun h' =>
          hy (Finset.mem_coe.2 (mem_marked_iff'.2 (Or.inl h')))
        exact ⟨0, x, hx⟩
      · obtain ⟨x, hx⟩ := exists_outer_eq h
        exact ⟨1, x, hx⟩)
    (fun f x => by fin_cases f; exacts [inner_mem_marked_iff x, outer_mem_marked_iff x])
    face_eq_iff

/-- The face maps. -/
theorem triangulation_faceMap (f : Fin 2) (x : idealTriangle) :
    (triangulation.faceMap f x).1 = face f (toSimplex x) :=
  rfl

/-- The boundary edges are the two segments. -/
theorem triangulation_isBoundaryEdge_iff (e : Fin 2 ⊕ Fin 2) :
    triangulation.IsBoundaryEdge e ↔ e.isRight := by
  have key : ∀ e : Fin 2 ⊕ Fin 2,
      (∃! p : Fin 2 × Fin 3, side p.1 p.2 = e) ↔ e.isRight = true := by
    unfold ExistsUnique side
    decide
  exact key e

/-! ### Orientation -/

/-- The outer map read in the plane. -/
def outPlane (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[outX (planeToTriangle p), outY (planeToTriangle p)]

/-- The inner map read in the plane. -/
def inPlane (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (3 / 4 : ℝ) • FoldedDisc.planeMap p + !₂[-(1 / 4 : ℝ), 0]

/-- The inner map has positive Jacobian. -/
theorem det_inPlane_pos {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0) :
    ContDiffAt ℝ 1 inPlane p ∧
      0 < LinearMap.det (fderiv ℝ inPlane p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd : DifferentiableAt ℝ FoldedDisc.planeMap p :=
    (FoldedDisc.contDiffAt_planeMap h).differentiableAt (by simp)
  refine ⟨(((FoldedDisc.contDiffAt_planeMap h).of_le (by simp)).const_smul _).add
    contDiffAt_const, ?_⟩
  have hf : fderiv ℝ inPlane p = (3 / 4 : ℝ) • fderiv ℝ FoldedDisc.planeMap p :=
    ((hd.hasFDerivAt.const_smul (3 / 4 : ℝ)).add_const _).fderiv
  rw [hf, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  refine mul_pos (by positivity) ?_
  have hp := FoldedDisc.det_fderiv_planeMap_pos h
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h' : b.det (⇑(fderiv ℝ FoldedDisc.planeMap p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ b) =
      LinearMap.det (fderiv ℝ FoldedDisc.planeMap p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [b.det_comp, b.det_self, mul_one]
  rw [← h']
  simpa [b, Function.comp_def] using hp

/-- The radius of the circle of a point decreases towards the inner side. -/
theorem exists_hasFDerivAt_radiusAt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, 0 < planeToTriangle p i) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => radiusAt (planeToTriangle q)) D p ∧
      0 < 2 * D (EuclideanSpace.single 0 1) - D (EuclideanSpace.single 1 1) := by
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  simp [planeToTriangle] at p0 p1 p2
  set a := 1 - p 0 - p 1 with ha
  have pa : 0 < a := by linarith
  have hden : 0 < a * p 1 + p 0 := by positivity
  have h0 := DiscTriangle.hasFDerivAt_coord p 0
  have h1 := DiscTriangle.hasFDerivAt_coord p 1
  have hA := (h0.const_sub 1).sub h1
  have hN := hA.mul h1
  have hinv := (hasDerivAt_inv hden.ne').comp_hasFDerivAt p (hN.add h0)
  have hd := ((hN.mul hinv).const_mul (1 / 4)).const_sub 1
  refine ⟨_, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_), ?_⟩
  · simp [radiusAt, near, planeToTriangle, div_eq_mul_inv]
    ring
  · simp [← ha]
    field_simp
    nlinarith

/-- The outer map has positive Jacobian. -/
theorem det_outPlane_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : ∀ i, 0 < planeToTriangle p i) :
    ContDiffAt ℝ 1 outPlane p ∧
      0 < LinearMap.det (fderiv ℝ outPlane p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨DS, hS, hSpos⟩ := exists_hasFDerivAt_radiusAt hp
  have hden : planeToTriangle p 0 * planeToTriangle p 2 + planeToTriangle p 1 ≠ 0 := by
    have := hp 0; have := hp 1; have := hp 2; positivity
  have hco : ∀ i, ContDiffAt ℝ 1 (fun q => planeToTriangle q i) p := fun i => by
    fin_cases i <;> simp [planeToTriangle] <;> fun_prop
  have hu : ContDiffAt ℝ 1 (fun q => π * turn (planeToTriangle q)) p :=
    contDiffAt_const.mul ((hco 2).sub (hco 0))
  have hs : ContDiffAt ℝ 1 (fun q => radiusAt (planeToTriangle q)) p :=
    contDiffAt_const.sub ((((hco 0).mul (hco 2)).div (((hco 0).mul (hco 2)).add (hco 1))
      hden).div_const 4)
  have hC : ContDiffAt ℝ 1 outPlane p := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact ((contDiffAt_const.add (contDiff_cos.contDiffAt.comp p hu)).mul hs).sub
        contDiffAt_const
    · exact (contDiff_sin.contDiffAt.comp p hu).mul hs
  refine ⟨hC, ?_⟩
  have hU : ∃ DU : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => π * turn (planeToTriangle q)) DU p ∧
        DU (EuclideanSpace.single 0 1) = π ∧ DU (EuclideanSpace.single 1 1) = 2 * π := by
    have h0 := DiscTriangle.hasFDerivAt_coord p 0
    have h1 := DiscTriangle.hasFDerivAt_coord p 1
    refine ⟨_, ((h1.sub ((h0.const_sub 1).sub h1)).const_mul π).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => ?_), ?_, ?_⟩
    · simp [turn, planeToTriangle]
    · simp
    · simp; ring
  obtain ⟨DU, hUd, hU0, hU1⟩ := hU
  have hX := ((hUd.cos.const_add 1).mul hS).sub_const 1
  have hY := hUd.sin.mul hS
  have hcoord : ∀ (i : Fin 2) (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      HasFDerivAt (fun q => outPlane q i) D p → ∀ v, fderiv ℝ outPlane p v i = D v :=
    fun i D hD v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
      ((((DiscTriangle.hasFDerivAt_coord (outPlane p) i).comp p
        (hC.differentiableAt one_ne_zero).hasFDerivAt)).unique hD)
  have e0 := hcoord 0 _ (hX.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => by simp [outPlane, outX]))
  have e1 := hcoord 1 _ (hY.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => by simp [outPlane, outY]))
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h' : b.det (⇑(fderiv ℝ outPlane p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ b) =
      LinearMap.det (fderiv ℝ outPlane p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [b.det_comp, b.det_self, mul_one]
  rw [← h', Module.Basis.det_apply, Matrix.det_fin_two]
  simp [b, Module.Basis.toMatrix_apply, e0, e1, hU0, hU1]
  set c := cos (π * turn (planeToTriangle p))
  set n := sin (π * turn (planeToTriangle p))
  set s := radiusAt (planeToTriangle p)
  set d0 := DS (EuclideanSpace.single 0 1)
  set d1 := DS (EuclideanSpace.single 1 1)
  have hsq : n ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hi : planeToTriangle p ∈ idealTriangle := DiscModel.mem_idealTriangle_of_pos hp
  have hc : 0 < 1 + c := one_add_cos_pos (turn_mem ⟨_, hi⟩)
  have hs0 : 0 < s := by linarith [(radiusAt_mem hi.1).1]
  have hmain := mul_pos (mul_pos (mul_pos pi_pos hs0) hc) hSpos
  have key : π * s * (1 + c) * (2 * d0 - d1) =
      π * s * ((1 + c) * (2 * d0 - d1) * c + n ^ 2 * (2 * d0 - d1)) := by
    linear_combination (-(π * s * (2 * d0 - d1))) * hsq
  nlinarith [hmain, key]

/-- Both triangles are positively oriented. -/
theorem positive (f : Fin 2) : IsPositiveFaceMap (ClosedBall.orientation 2)
    fun x => (triangulation.faceMap f x).1 := by
  fin_cases f
  · refine DiscModel.isPositiveFaceMap_of_val inPlane
      (fun p hp => det_inPlane_pos ?_) fun p hp _ => ?_
    · have h0 := hp 0
      have h1 := hp 1
      simp [planeToTriangle] at h0 h1
      linarith
    · rw [triangulation_faceMap]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [face, inner, inPlane, FoldedDisc.planeMap_eq, toSimplex] <;> ring
  · refine DiscModel.isPositiveFaceMap_of_val outPlane (fun p hp => det_outPlane_pos hp)
      fun p hp _ => ?_
    rw [triangulation_faceMap]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [face, outer, outPlane, toSimplex]

/-! ### The arc and the loop -/

/-- The segment from `(-1, 0)` to the puncture. -/
def spokePath (t : unitInterval) : Disc :=
  point (-1 + 3 / 4 * t) 0 (by nlinarith [t.2.1, t.2.2])

/-- The circle through `(-1, 0)` around the puncture. -/
def loopPath (t : unitInterval) : Disc :=
  point (3 / 4 * cos (π * (2 * t - 1)) - 1 / 4) (3 / 4 * sin (π * (2 * t - 1))) (by
    nlinarith [Real.sin_sq_add_cos_sq (π * (2 * (t : ℝ) - 1)),
      neg_one_le_cos (π * (2 * (t : ℝ) - 1))])

/-- The segment is continuous. -/
theorem continuous_spokePath : Continuous spokePath := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The circle is continuous. -/
theorem continuous_loopPath : Continuous loopPath := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The points of the segment. -/
theorem mem_range_spokePath (y : Disc) :
    y ∈ range spokePath ↔ y.val 1 = 0 ∧ y.val 0 ≤ -1 / 4 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [spokePath]
    linarith [t.2.2]
  · rintro ⟨h1, h0⟩
    have hs := sq_add_sq_le y
    refine ⟨⟨4 / 3 * (y.val 0 + 1), by nlinarith, by linarith⟩, ext_coords ?_ ?_⟩
    · simp [spokePath]; ring
    · simp [spokePath, h1]

/-- The points of the circle. -/
theorem mem_range_loopPath (y : Disc) :
    y ∈ range loopPath ↔ (y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2 = 9 / 16 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [loopPath]
    linear_combination (9 / 16 : ℝ) * Real.sin_sq_add_cos_sq (π * (2 * (t : ℝ) - 1))
  · intro h
    let z : ℂ := ⟨4 / 3 * (y.val 0 + 1 / 4), 4 / 3 * y.val 1⟩
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      simp only [z]
      nlinarith
    have hz0 : z ≠ 0 := fun e => by simp [e] at hn
    have hc := Complex.cos_arg hz0
    have hsn := Complex.sin_arg z
    rw [hn, div_one] at hc hsn
    have hmem := Complex.arg_mem_Ioc z
    have hπ := pi_pos
    refine ⟨⟨(Complex.arg z / π + 1) / 2, ?_, ?_⟩, ext_coords ?_ ?_⟩
    · have : -1 ≤ Complex.arg z / π := by rw [le_div_iff₀ hπ]; linarith [hmem.1]
      linarith
    · have : Complex.arg z / π ≤ 1 := div_le_one_of_le₀ hmem.2 hπ.le
      linarith
    all_goals
      simp only [loopPath, point_val_zero, point_val_one]
      rw [show 2 * ((Complex.arg z / π + 1) / 2) - 1 = Complex.arg z / π by ring,
        mul_div_cancel₀ _ pi_ne_zero]
    · rw [hc]; simp only [z]; ring
    · rw [hsn]; simp only [z]; ring

/-- Between its ends the circle avoids `(-1, 0)`. -/
theorem loopPath_inner {t : unitInterval} (n0 : t ≠ 0) (n1 : t ≠ 1) :
    0 < 1 + cos (π * (2 * (t : ℝ) - 1)) ∧ (2 * (t : ℝ) - 1) ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
  have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
  have hu : (2 * (t : ℝ) - 1) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact ⟨one_add_cos_pos hu, hu⟩

/-- The segment represents an arc exactly if it cuts out no unpunctured monogon or
digon. -/
theorem isSimpleArcCurve_spoke_iff : IsSimpleArcCurve (𝓡∂ 2) marked (range spokePath) ↔
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range spokePath) := by
  refine and_iff_right ⟨spokePath, continuous_spokePath, rfl, ?_, ?_, fun s t h => Or.inl ?_,
    fun t n0 n1 => ?_⟩
  · rw [mem_marked_iff']; simp [spokePath]
  · rw [mem_marked_iff']; simp [spokePath]; norm_num
  · have := congrArg (fun y : Disc => y.val 0) h
    simp [spokePath] at this
    exact Subtype.ext this
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    rw [mem_marked_iff', mem_boundary_iff]
    simp only [spokePath, point_val_zero, point_val_one]
    refine ⟨?_, fun h => by nlinarith⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> linarith

/-- The circle represents an arc exactly if it cuts out no unpunctured monogon or
digon. -/
theorem isSimpleArcCurve_loop_iff : IsSimpleArcCurve (𝓡∂ 2) marked (range loopPath) ↔
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range loopPath) := by
  refine and_iff_right ⟨loopPath, continuous_loopPath, rfl, ?_, ?_, fun s t h => ?_,
    fun t n0 n1 => ?_⟩
  · rw [mem_marked_iff']; simp [loopPath]; norm_num
  · rw [mem_marked_iff']; simp [loopPath]; norm_num
  · have hc := congrArg (fun y : Disc => y.val 0) h
    have hs := congrArg (fun y : Disc => y.val 1) h
    simp [loopPath] at hc hs
    have hπ := pi_pos
    have hmem : ∀ r : unitInterval, π * (2 * (r : ℝ) - 1) ∈ Icc (-π) π := fun r => by
      constructor <;> nlinarith [r.2.1, r.2.2]
    by_cases ht : t = 0 ∨ t = 1
    · by_cases hs' : s = 0 ∨ s = 1
      · rcases hs' with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
      · push Not at hs'
        rcases ht with rfl | rfl <;> norm_num at hc <;> linarith [(loopPath_inner hs'.1 hs'.2).1]
    · push Not at ht
      obtain ⟨-, l, r⟩ := loopPath_inner ht.1 ht.2
      have := eq_of_cos_sin (hmem s) ⟨by nlinarith, by nlinarith⟩ hc hs
      exact Or.inl (Subtype.ext (by linarith [mul_left_cancel₀ pi_ne_zero this]))
  · obtain ⟨hc, l, r⟩ := loopPath_inner n0 n1
    have hsq := Real.sin_sq_add_cos_sq (π * (2 * (t : ℝ) - 1))
    rw [mem_marked_iff', mem_boundary_iff]
    simp only [loopPath, point_val_zero, point_val_one]
    refine ⟨?_, fun h => by nlinarith⟩
    rintro (⟨h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> nlinarith [cos_le_one (π * (2 * (t : ℝ) - 1))]

/-- The open disc slit along the segment. -/
def slit : Set (EuclideanSpace ℝ (Fin 2)) := {v | ‖v‖ < 1 ∧ ¬ (v 1 = 0 ∧ v 0 ≤ -1 / 4)}

/-- The slit disc is connected. -/
theorem isPreconnected_slit : IsPreconnected slit := by
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ∈ slit := ⟨by simp, by norm_num⟩
  have h : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) slit := ?_
  · exact (h.isPathConnected hne).isConnected.isPreconnected
  intro v ⟨hv, hn⟩ a b ha hb hab
  rw [smul_zero, zero_add]
  refine ⟨?_, fun ⟨h1, h0⟩ => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    nlinarith [norm_nonneg v]
  · simp at h1 h0
    rcases h1 with rfl | h1
    · linarith
    · refine hn ⟨h1, ?_⟩
      rcases le_total 0 (v 0) with hv0 | hv0
      · linarith [mul_nonneg hb hv0]
      · linarith [mul_nonneg (sub_nonneg.2 (by linarith : b ≤ 1)) (neg_nonneg.2 hv0)]

/-- The part of the open disc outside the circle. -/
def outside : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ‖v‖ < 1 ∧ 9 / 16 < (v 0 + 1 / 4) ^ 2 + v 1 ^ 2}

/-- The part outside the circle is connected. -/
theorem isPreconnected_outside : IsPreconnected outside := by
  have himg : outside = (fun q : ℝ × ℝ => !₂[(1 + cos (π * q.2)) * q.1 - 1,
      sin (π * q.2) * q.1]) '' (Ioo (3 / 4) 1 ×ˢ Ioo (-1) 1) := by
    ext v
    constructor
    · rintro ⟨hv, hout⟩
      obtain ⟨s, ⟨hs0, hs1⟩, u, hu, e0, e1⟩ := exists_polar (y := ClosedBall.mk v hv.le) hout
      have hvv : (ClosedBall.mk v hv.le).val = v := rfl
      rw [hvv] at e0 e1
      refine ⟨(s, u), ⟨⟨hs0, lt_of_le_of_ne hs1 fun e => ?_⟩, hu⟩, PiLp.ext fun i => ?_⟩
      · have e : s = 1 := e
        have h := norm_sq_coords v
        rw [e0, e1, e] at h
        nlinarith [Real.sin_sq_add_cos_sq (π * u), norm_nonneg v]
      · fin_cases i
        · simpa using e0.symm
        · simpa using e1.symm
    · rintro ⟨⟨s, u⟩, ⟨⟨hs0, hs1⟩, hu⟩, rfl⟩
      have hc := one_add_cos_pos hu
      have hsq := Real.sin_sq_add_cos_sq (π * u)
      have h1 := mul_pos (mul_pos hc (by linarith : 0 < s)) (by linarith : 0 < 1 - s)
      have h2 := mul_pos (mul_pos hc (by linarith : 0 < s)) (by linarith : 0 < s - 3 / 4)
      refine ⟨?_, ?_⟩
      · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [norm_sq_coords]
        simp
        nlinarith
      · simp
        nlinarith
  rw [himg]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ?_
  refine (Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i => ?_)).continuousOn
  fin_cases i <;> simp <;> fun_prop

/-- A set which every point of it leaves along a line has empty interior. -/
theorem interior_image_eq_empty {A : Set Disc} {K : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hA : ClosedBall.val '' A ⊆ K)
    (hK : ∀ u ∈ K, ∀ᶠ r in 𝓝[≠] (0 : ℝ), u + r • v ∉ K) :
    interior (ClosedBall.val '' A) = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  have hc : Continuous fun r : ℝ => u + r • v := by fun_prop
  have h1 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), u + r • v ∈ interior (ClosedBall.val '' A) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using hu)))
  obtain ⟨r, hr, hr'⟩ := (h1.and (hK u (hA (interior_subset hu)))).exists
  exact hr' (hA (interior_subset hr))

/-- The puncture is marked. -/
theorem centre_mem : centre ∈ marked := mem_marked_iff'.2 (Or.inl ⟨rfl, rfl⟩)

/-- The second point of the circle is marked. -/
theorem east_mem : east ∈ marked := mem_marked_iff'.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The segment cuts out no monogon or digon without marked points. -/
theorem not_cutsOut_spoke : ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range spokePath) := by
  refine DiscModel.not_cutsOut_of_cover marked (κ := Unit) (fun _ => slit) ?_ (fun _ => ?_)
    (fun _ => isPreconnected_slit) ?_ fun _ => ⟨east, east_mem, ?_, ?_⟩
  · refine interior_image_eq_empty (v := EuclideanSpace.single 1 1) (K := {u | u 1 = 0})
      ?_ fun u hu => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ((mem_range_spokePath y).1 hy).1
    · filter_upwards [self_mem_nhdsWithin] with r hr h
      simp [show u 1 = 0 from hu] at h
      exact hr h
  · rintro u ⟨hu, hn⟩
    refine ⟨mem_ball_zero_iff.2 hu, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hn ((mem_range_spokePath y).1 hy)
  · rintro u ⟨hu, hn⟩
    refine mem_iUnion.2 ⟨(), mem_ball_zero_iff.1 hu, fun h => hn ?_⟩
    exact ⟨ClosedBall.mk u (mem_ball_zero_iff.1 hu).le, (mem_range_spokePath _).2 h, rfl⟩
  · rw [mem_range_spokePath]
    simp [east]
    norm_num
  · refine mem_closure_of_tendsto (f := fun r : ℝ => r • east.val) (b := 𝓝[<] (1 : ℝ)) ?_ ?_
    · have hc : Continuous fun r : ℝ => r • east.val := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      refine ⟨?_, fun h => ?_⟩
      · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [norm_sq_coords]
        simp [east]
        exact abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
      · simp [east] at h
        linarith [hr.1]

/-- The circle cuts out no monogon or digon without marked points. -/
theorem not_cutsOut_loop : ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range loopPath) := by
  let U : Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun b =>
    cond b (ball centre.val (3 / 4)) outside
  have hdist : ∀ u, u ∈ ball centre.val (3 / 4) ↔ (u 0 + 1 / 4) ^ 2 + u 1 ^ 2 < 9 / 16 := by
    intro u
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_sq_coords]
    simp [centre]
    norm_num
  refine DiscModel.not_cutsOut_of_cover marked U ?_ ?_ ?_ ?_ ?_
  · refine interior_image_eq_empty (v := EuclideanSpace.single 1 1)
      (K := {u | (u 0 + 1 / 4) ^ 2 + u 1 ^ 2 = 9 / 16}) ?_ fun u hu => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (mem_range_loopPath y).1 hy
    · have hne : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ -(2 * u 1) := by
        by_cases h : u 1 = 0
        · filter_upwards [self_mem_nhdsWithin] with r hr
          simpa [h] using hr
        · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (eventually_ne_nhds fun e => h (by linarith))
      filter_upwards [self_mem_nhdsWithin, hne] with r hr hr' h
      simp at h
      have hu' : (u 0 + 1 / 4) ^ 2 + u 1 ^ 2 = 9 / 16 := hu
      have : r * (r + 2 * u 1) = 0 := by
        linear_combination h - hu'
      rcases mul_eq_zero.1 this with e | e
      · exact hr e
      · exact hr' (by linarith)
  · intro b u hu
    cases b
    · refine ⟨mem_ball_zero_iff.2 hu.1, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hu.2.ne' ((mem_range_loopPath y).1 hy)
    · have h := (hdist u).1 hu
      refine ⟨mem_ball_zero_iff.2 ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_), ?_⟩
      · rw [norm_sq_coords]
        nlinarith
      · rintro ⟨y, hy, rfl⟩
        exact h.ne ((mem_range_loopPath y).1 hy)
  · intro b
    cases b
    · exact isPreconnected_outside
    · exact (convex_ball _ _).isPreconnected
  · rintro u ⟨hu, hn⟩
    rcases lt_trichotomy ((u 0 + 1 / 4) ^ 2 + u 1 ^ 2) (9 / 16) with h | h | h
    · exact mem_iUnion.2 ⟨true, (hdist u).2 h⟩
    · exact absurd ⟨ClosedBall.mk u (mem_ball_zero_iff.1 hu).le, (mem_range_loopPath _).2 h, rfl⟩ hn
    · exact mem_iUnion.2 ⟨false, mem_ball_zero_iff.1 hu, h⟩
  · intro b
    cases b
    · refine ⟨east, east_mem, ?_, ?_⟩
      · rw [mem_range_loopPath]; simp [east]; norm_num
      refine mem_closure_of_tendsto (f := fun r : ℝ => r • east.val) (b := 𝓝[<] (1 : ℝ)) ?_ ?_
      · have hc : Continuous fun r : ℝ => r • east.val := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
        refine ⟨?_, ?_⟩
        · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
          rw [norm_sq_coords]
          simp [east]
          exact abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
        · simp [east]
          nlinarith [hr.1]
    · refine ⟨centre, centre_mem, ?_, subset_closure (mem_ball_self (by norm_num))⟩
      rw [mem_range_loopPath]
      simp [centre]
      norm_num

/-- The two arcs: the segment and the loop around it. -/
def arcs : Fin 2 → Arc (𝓡∂ 2) marked :=
  ![Arc.mk (range spokePath) (isSimpleArcCurve_spoke_iff.2 not_cutsOut_spoke),
    Arc.mk (range loopPath) (isSimpleArcCurve_loop_iff.2 not_cutsOut_loop)]

/-- The paths of the two arcs. -/
def paths : Fin 2 → unitInterval → Disc := ![spokePath, loopPath]

/-- The paths are continuous. -/
theorem continuous_paths (i : Fin 2) : Continuous (paths i) := by
  fin_cases i
  exacts [continuous_spokePath, continuous_loopPath]

/-- An edge is its path without the ends. -/
theorem image_edgeSet (i : Fin 2) : Subtype.val '' triangulation.edgeSet (Sum.inl i) =
    paths i '' {t | t ≠ 0 ∧ t ≠ 1} := by
  have hne : ∀ r : ℝ, ∀ hr : r ∈ Icc (0 : ℝ) 1, r ≠ 0 → r ≠ 1 →
      (⟨r, hr⟩ : unitInterval) ≠ 0 ∧ (⟨r, hr⟩ : unitInterval) ≠ 1 := fun r hr h0 h1 =>
    ⟨fun h => h0 (congrArg Subtype.val h), fun h => h1 (congrArg Subtype.val h)⟩
  ext y
  constructor
  · rintro ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    rw [triangulation_faceMap]
    obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
    have hk : side f k = Sum.inl i := hk
    have cases' : ∀ (f : Fin 2) (k : Fin 3) (i : Fin 2), side f k = Sum.inl i →
        (f = 0 ∧ k = 0 ∧ i = 1) ∨ (f = 0 ∧ k ≠ 0 ∧ i = 0) ∨ (f = 1 ∧ k = 2 ∧ i = 1) := by
      unfold side; decide
    have spoke : ∀ x : idealTriangle, x.1 0 = 0 ∨ x.1 1 = 0 → x.1 2 ≠ 0 →
        inner (toSimplex x) ∈ spokePath '' {t | t ≠ 0 ∧ t ≠ 1} := by
      intro x h hz
      obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
      refine ⟨⟨x.1 2, a2, b2.le⟩, hne _ _ hz b2.ne, ext_coords ?_ ?_⟩
      all_goals
        rcases h with h | h
        all_goals
          simp [spokePath, inner, toSimplex, FoldedDisc.foldX, FoldedDisc.foldY]
      · rw [FoldedDisc.ang_of_zero_eq_zero h (by intro e; linarith), h]
        simp; linarith
      · rw [FoldedDisc.ang_of_one_eq_zero h, h]
        simp; linarith
      · rw [FoldedDisc.ang_of_zero_eq_zero h (by intro e; linarith)]
        simp
      · rw [FoldedDisc.ang_of_one_eq_zero h]
        simp
    have loop : ∀ x : idealTriangle, x.1 2 = 0 →
        inner (toSimplex x) ∈ loopPath '' {t | t ≠ 0 ∧ t ≠ 1} := by
      intro x h
      obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
      have hr : x.1 0 + x.1 1 = 1 := by linarith
      refine ⟨⟨x.1 1, a1, b1.le⟩, hne _ _ (by intro e; linarith) b1.ne, ext_coords ?_ ?_⟩ <;>
        simp [loopPath, inner, toSimplex, FoldedDisc.foldX, FoldedDisc.foldY, FoldedDisc.ang, hr]
    rcases cases' f k i hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hk0, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact loop x (by simpa using hx)
    · have h : x.1 0 = 0 ∨ x.1 1 = 0 := by fin_cases k <;> simp_all
      refine spoke x h fun hz => ?_
      rcases h with h | h <;> linarith
    · change outer (toSimplex x) ∈ loopPath '' _
      have h1 : x.1 1 = 0 := by simpa using hx
      let x' : idealTriangle := ⟨![x.1 0, x.1 2, 0], mem_idealTriangle_iff.2
        ⟨fun j => by fin_cases j <;> simp <;> assumption, by simp; linarith,
          fun j => by fin_cases j <;> simp <;> intro e <;> linarith⟩⟩
      rw [← (inner_eq_outer_iff x' x).2 ⟨rfl, h1, rfl, rfl⟩]
      exact loop x' rfl
  · rintro ⟨t, ⟨n0, n1⟩, rfl⟩
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    fin_cases i
    · let x : idealTriangle := ⟨![1 - (t : ℝ), 0, t], mem_idealTriangle_iff.2
        ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
          fin_cases j <;> simp <;> first | linarith | exact n0 | exact n1⟩⟩
      refine ⟨_, ⟨0, 2, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap]
      refine ext_coords ?_ ?_ <;>
        simp [paths, face, inner, spokePath, toSimplex, x, FoldedDisc.foldX, FoldedDisc.foldY,
          FoldedDisc.ang]
      ring
    · let x : idealTriangle := ⟨![1 - (t : ℝ), t, 0], mem_idealTriangle_iff.2
        ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
          fin_cases j <;> simp <;> first | linarith | exact n0 | exact n1⟩⟩
      refine ⟨_, ⟨0, 0, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap]
      refine ext_coords ?_ ?_ <;>
        simp [paths, face, inner, loopPath, toSimplex, x, FoldedDisc.foldX, FoldedDisc.foldY,
          FoldedDisc.ang]

/-- The closure of an edge is the range of its path. -/
theorem closure_edgeSet (i : Fin 2) :
    closure (Subtype.val '' triangulation.edgeSet (Sum.inl i)) = range (paths i) := by
  rw [image_edgeSet]
  refine subset_antisymm (closure_minimal (image_subset_range _ _)
    (isCompact_range (continuous_paths i)).isClosed) ?_
  rintro _ ⟨t, rfl⟩
  refine image_closure_subset_closure_image (continuous_paths i) ⟨t, ?_, rfl⟩
  have hpre : {s : unitInterval | s ≠ 0 ∧ s ≠ 1} = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 := by
    ext s
    exact ⟨fun h => ⟨lt_of_le_of_ne s.2.1 fun e => h.1 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => h.2 (Subtype.ext e)⟩,
      fun h => ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩⟩
  rw [hpre, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, Set.inter_eq_right.2 Ioo_subset_Icc_self,
    closure_Ioo zero_ne_one]
  exact t.2

/-- The cut digon, as a realisation. -/
def realisation : Realisation (ClosedBall.orientation 2) arcs where
  faceCount := 2
  segmentCount := 2
  triangulation := triangulation
  isBoundaryEdge_iff := triangulation_isBoundaryEdge_iff
  isRepresentative i := by
    rw [closure_edgeSet]
    fin_cases i <;> exact ⟨_, rfl⟩
  positive := positive

/-- The disc inside the circle. -/
def innerDisc (z : closedBall (0 : ℂ) 1) : Disc :=
  point (3 / 4 * (z : ℂ).re - 1 / 4) (3 / 4 * (z : ℂ).im) (by
    have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h' := Complex.normSq_apply (z : ℂ)
    rw [← Complex.sq_norm] at h'
    nlinarith [norm_nonneg (z : ℂ), (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1])

/-- The disc inside the circle is embedded, has the circle for its rim and holds the segment. -/
theorem innerDisc_spec : Topology.IsEmbedding innerDisc ∧
    innerDisc '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = range loopPath ∧
    range spokePath ⊆ range innerDisc ∧
      (range innerDisc ∩ ↑marked) \ range loopPath = {centre} := by
  have hmem : ∀ y : Disc, y ∈ range innerDisc ↔
      (y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2 ≤ 9 / 16 := by
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have h' := Complex.normSq_apply (z : ℂ)
      rw [← Complex.sq_norm] at h'
      simp [innerDisc]
      nlinarith [norm_nonneg (z : ℂ)]
    · intro h
      refine ⟨⟨⟨4 / 3 * (y.val 0 + 1 / 4), 4 / 3 * y.val 1⟩, mem_closedBall_zero_iff.2 ?_⟩,
        ext_coords ?_ ?_⟩
      · rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
        simp only
        nlinarith
      · simp [innerDisc]; ring
      · simp [innerDisc]; ring
  refine ⟨(Topology.IsClosedEmbedding.isEmbedding ?_), ?_, ?_, ?_⟩
  · refine Continuous.isClosedEmbedding ?_ fun z w h => ?_
    · refine Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i <;> simp <;> fun_prop
    · have h0 := congrArg (fun y : Disc => y.val 0) h
      have h1 := congrArg (fun y : Disc => y.val 1) h
      simp [innerDisc] at h0 h1
      exact Subtype.ext (Complex.ext h0 h1)
  · ext y
    rw [mem_range_loopPath]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have h' := Complex.normSq_apply (z : ℂ)
      rw [← Complex.sq_norm, h] at h'
      simp [innerDisc]
      linarith
    · intro h
      obtain ⟨z, rfl⟩ := (hmem y).2 h.le
      refine ⟨z, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      have h' := Complex.normSq_apply (z : ℂ)
      rw [← Complex.sq_norm] at h'
      simp [innerDisc] at h
      nlinarith [norm_nonneg (z : ℂ)]
  · intro y hy
    obtain ⟨h1, h0⟩ := (mem_range_spokePath y).1 hy
    rw [hmem]
    nlinarith [sq_add_sq_le y]
  · ext y
    rw [mem_sdiff, mem_inter_iff, hmem, Finset.mem_coe, mem_marked_iff', mem_range_loopPath,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨h, ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩⟩, hn⟩
      · exact ext_coords h0 h1
      · exact absurd (by rw [h0, h1]; norm_num) hn
      · rw [h0, h1] at h; norm_num at h
    · rintro rfl
      simp [centre]
      norm_num

end MarkedSurface.DigonModel
