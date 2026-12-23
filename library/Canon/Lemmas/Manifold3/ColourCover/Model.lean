/-
Four octants glued along two sides make a half-space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Four octants glued along two sides

Reflecting the octant in its first two sides, in all four ways, covers the half-space of the third
coordinate.  The point of the octant and the signs can be read back from the image, up to the
signs of the coordinates that are zero.

## Main definitions

* `Manifold3.ColourPattern.mirror`, `Manifold3.ColourPattern.fold`,
  `Manifold3.ColourPattern.signs`.

## Main results

* `Manifold3.ColourPattern.exists_coord_eq_zero_of_not_interior`: the sides of the octant have no
  neighbourhood in it that is open in space.
-/

noncomputable section

open Set Topology

namespace Manifold3.ColourPattern

/-- The sign of a copy: `-1` for `true`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- A sign squares to one. -/
@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- A sign has absolute value one. -/
@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- The first two coordinates, the shaded side first. -/
def sideCoord (b : Bool) : Fin 3 := if b then 0 else 1

/-- The coordinates of the half-space that come from the two sides. -/
def halfCoord (b : Bool) : Fin 3 := if b then 1 else 2

/-- The reflected copy of a point of the octant. -/
def mirror (P : EuclideanQuadrant 3) (c : Bool → Bool) : EuclideanHalfSpace 3 :=
  ⟨!₂[P.1 2, sgn (c true) * P.1 0, sgn (c false) * P.1 1], P.2 2⟩

/-- The point of the octant below a point of the half-space. -/
def fold (z : EuclideanHalfSpace 3) : EuclideanQuadrant 3 :=
  ⟨!₂[|z.1 1|, |z.1 2|, z.1 0], fun i => by
    fin_cases i
    · exact abs_nonneg _
    · exact abs_nonneg _
    · exact z.2⟩

/-- The signs of a point of the half-space. -/
def signs (z : EuclideanHalfSpace 3) (b : Bool) : Bool := decide (z.1 (halfCoord b) < 0)

/-- A side coordinate of a mirrored point. -/
theorem mirror_halfCoord (P : EuclideanQuadrant 3) (c : Bool → Bool) (b : Bool) :
    (mirror P c).1 (halfCoord b) = sgn (c b) * P.1 (sideCoord b) := by
  cases b <;> simp [mirror, halfCoord, sideCoord]

/-- Reflection is continuous. -/
theorem continuous_mirror (c : Bool → Bool) :
    Continuous fun P : EuclideanQuadrant 3 => mirror P c := by
  unfold mirror
  fun_prop

/-- Folding is continuous. -/
theorem continuous_fold : Continuous fold := by
  unfold fold
  fun_prop

/-- Folding undoes reflection. -/
@[simp] theorem fold_mirror (P : EuclideanQuadrant 3) (c : Bool → Bool) :
    fold (mirror P c) = P := by
  apply EuclideanQuadrant.ext
  ext i
  fin_cases i <;> simp [fold, mirror, abs_of_nonneg (P.2 _)]

/-- A side coordinate of a folded point. -/
theorem fold_sideCoord (z : EuclideanHalfSpace 3) (b : Bool) :
    (fold z).1 (sideCoord b) = |z.1 (halfCoord b)| := by
  cases b <;> simp [fold, halfCoord, sideCoord]

/-- Reflecting with signs that agree gives back the point. -/
theorem mirror_fold {z : EuclideanHalfSpace 3} {c : Bool → Bool}
    (h : ∀ b, 0 ≤ sgn (c b) * z.1 (halfCoord b)) : mirror (fold z) c = z := by
  have key : ∀ b, sgn (c b) * |z.1 (halfCoord b)| = z.1 (halfCoord b) := fun b => by
    have hb := h b
    cases hc : c b
    · simp only [hc, sgn, Bool.false_eq_true, if_false, one_mul] at hb ⊢
      exact abs_of_nonneg hb
    · simp only [hc, sgn, if_true, neg_mul, one_mul] at hb ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [mirror, fold]
  · simpa [mirror, fold, halfCoord] using key true
  · simpa [mirror, fold, halfCoord] using key false

/-- The signs of a point agree with it. -/
theorem sgn_signs_mul_nonneg (z : EuclideanHalfSpace 3) (b : Bool) :
    0 ≤ sgn (signs z b) * z.1 (halfCoord b) := by
  by_cases h : z.1 (halfCoord b) < 0
  · simp only [signs, h, decide_true, sgn, if_true, neg_mul, one_mul]
    linarith
  · simp only [signs, h, decide_false, sgn, Bool.false_eq_true, if_false, one_mul]
    exact not_lt.1 h

/-- The signs are read back where the side coordinate is not zero. -/
theorem signs_eq_of_nonneg {z : EuclideanHalfSpace 3} {c : Bool → Bool} {b : Bool}
    (h : 0 ≤ sgn (c b) * z.1 (halfCoord b)) (h0 : z.1 (halfCoord b) ≠ 0) : signs z b = c b := by
  cases hc : c b <;> simp only [hc, sgn, if_true, Bool.false_eq_true, if_false, one_mul,
    neg_mul, Left.nonneg_neg_iff] at h
  · simpa [signs] using h
  · simpa [signs] using lt_of_le_of_ne h h0

/-- A point of the octant on a side has no neighbourhood in it that is open in space. -/
theorem coord_ne_zero_of_mem_open {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hUQ : U ⊆ {v | ∀ i, 0 ≤ v i}) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ U) (i : Fin 3) :
    v i ≠ 0 := fun h0 => by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU v hv
  have hmem : v - EuclideanSpace.single i (r / 2) ∈ Metric.ball v r := by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have h := hUQ (hsub hmem) i
  simp [h0] at h
  linarith

/-- **The sides of the octant.**  A chart to the octant sends a point that has a chart to space
off all three sides. -/
theorem exists_coord_eq_zero_of_not_interior {N : Type*} [TopologicalSpace N]
    (φ : OpenPartialHomeomorph N (EuclideanQuadrant 3))
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) {y : N} (hφ : y ∈ φ.source)
    (he : y ∈ e.source) (i : Fin 3) : (φ y).1 i ≠ 0 := by
  set U := e.target ∩ e.symm ⁻¹' φ.source
  have hU : IsOpen U := e.isOpen_inter_preimage_symm φ.open_source
  have hf : ContinuousOn (fun u => (φ (e.symm u)).1) U :=
    continuous_subtype_val.comp_continuousOn
      (φ.continuousOn.comp (e.continuousOn_symm.mono inter_subset_left) fun u hu => hu.2)
  have hi : InjOn (fun u => (φ (e.symm u)).1) U := fun a ha b hb hab =>
    e.symm.injOn ha.1 hb.1 (φ.injOn ha.2 hb.2 (Subtype.ext hab))
  refine coord_ne_zero_of_mem_open (Brouwer.isOpen_image_of_injOn hU hf hi) ?_ ?_ i
  · rintro _ ⟨u, -, rfl⟩
    exact (φ (e.symm u)).2
  · exact ⟨e y, ⟨e.map_source he, by rwa [mem_preimage, e.left_inv he]⟩,
      congrArg (fun z => (φ z).1) (e.left_inv he)⟩

/-- A chart to the octant sends a point off all three sides to a point with a chart to space. -/
theorem exists_chart_of_coord_ne_zero {N : Type*} [TopologicalSpace N]
    (φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)) {y : N} (hy : y ∈ φ.source)
    (h : ∀ i, (φ y).1 i ≠ 0) :
    ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), y ∈ e.source := by
  let O : Set (EuclideanQuadrant 3) := {P | ∀ i, P.1 i ≠ 0}
  let O' : Set (EuclideanSpace ℝ (Fin 3)) := {v | ∀ i, 0 < v i}
  have hO' : IsOpen O' := by
    simp only [O', ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (PiLp.continuous_apply 2 _ i)
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  classical
  let j : OpenPartialHomeomorph (EuclideanQuadrant 3) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := Subtype.val
      invFun := fun v => if hv : ∀ i, 0 ≤ v i then ⟨v, hv⟩ else 0
      source := O
      target := O'
      map_source' := fun P hP i => lt_of_le_of_ne (P.2 i) (Ne.symm (hP i))
      map_target' := fun v hv i => by
        simp only [dif_pos fun k => (hv k).le]
        exact (hv i).ne'
      left_inv' := fun P _ => by simp [P.2]
      right_inv' := fun v hv => by simp [dif_pos fun k => (hv k).le]
      open_source := hO
      open_target := hO'
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun v hv => ?_)
        simp [dif_pos fun k => (hv k).le] }
  exact ⟨φ.trans j, ⟨hy, fun i => h i⟩⟩

end Manifold3.ColourPattern

end
