/-
The closed half-plane as an oriented surface with boundary, and its boundary line.
-/
import Canon.Geometry.Manifold.Bordism.Cobordism

/-!
# The closed half-plane and its boundary line

The closed half-plane `ℝ × [0, ∞)`, with the orientation in which the frame `(∂/∂x, ∂/∂t)` is
positive, is the simplest oriented manifold with boundary in which the place of the outward
vector in a frame matters: its boundary is the line `t = 0`, the outward vector at a point of
the line is `-∂/∂t`, and `(-∂/∂t, ∂/∂x)` is a positive frame while `(∂/∂x, -∂/∂t)` is a
negative one.  So the line is oriented by `∂/∂x` when the outward vector is put first, and by
`-∂/∂x` when it is put last.

## Main declarations

* `TangentOrientation.HalfPlane.orientation`: the orientation of the half-plane.
* `TangentOrientation.HalfPlane.incl`: the inclusion of the boundary line.
* `TangentOrientation.HalfPlane.orientation_eq_iff_of_outward_first`,
  `TangentOrientation.HalfPlane.orientation_eq_iff_of_outward_last`,
  `TangentOrientation.HalfPlane.orientation_eq_iff_of_inward_first`: the orientation of the
  line read from a frame of the half-plane with the outward vector first, with the outward
  vector last, and with an inward vector first.
-/

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace TangentOrientation.HalfPlane

/-- The model line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The closed half-plane `ℝ × [0, ∞)`. -/
abbrev Plane : Type := Line × EuclideanHalfSpace 1

/-- The model vector space of the half-plane. -/
abbrev Vec : Type := Line × Line

/-- The two coordinates of a vector of the half-plane: along the boundary line, and across
it. -/
def coords : Vec ≃ₗ[ℝ] (Fin (1 + 1) → ℝ) where
  toFun p := ![p.1 0, p.2 0]
  invFun f := (EuclideanSpace.single 0 (f 0), EuclideanSpace.single 0 (f 1))
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' a p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      simp
    · ext i
      fin_cases i
      simp
  right_inv f := by
    ext i
    fin_cases i <;> simp

/-- The frame `(∂/∂x, ∂/∂t)` of the half-plane. -/
def frame : Basis (Fin (1 + 1)) ℝ Vec := Basis.ofEquivFun coords

/-- The two coordinates of a vector `p` in the frame `frame` are the numbers `p.1 0` and `p.2 0`. -/
theorem frame_repr (p : Vec) (i : Fin (1 + 1)) : frame.repr p i = ![p.1 0, p.2 0] i :=
  rfl

/-- The determinant of two vectors of the half-plane in the frame `(∂/∂x, ∂/∂t)`. -/
theorem frame_det (c : Fin (1 + 1) → Vec) :
    frame.det c = (c 0).1 0 * (c 1).2 0 - (c 0).2 0 * (c 1).1 0 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, frame_repr]
  simp
  ring

/-- The unit vector `∂/∂x` of the line. -/
def lineFrame : Basis (Fin 1) ℝ Line := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

/-- The determinant of a vector of the line in the frame `∂/∂x` is its coordinate. -/
theorem lineFrame_det (e : Fin 1 → Line) : lineFrame.det e = e 0 0 := by
  rw [Basis.det_apply, Matrix.det_unique]
  simp [Basis.toMatrix_apply, lineFrame]

/-- The orientation of the line in which `∂/∂x` is positive. -/
def lineOrientation : Orientation ℝ Line (Fin 1) := lineFrame.orientation

/-- A constant vector field on the half-plane is continuous. -/
theorem continuous_const_section (c : Vec) :
    Continuous fun x : Plane => (⟨x, c⟩ : TangentBundle ((𝓡 1).prod (𝓡∂ 1)) Plane) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  apply (continuousAt_const (y := c)).congr
  filter_upwards with y
  exact (tangentCoordChange_self (I := (𝓡 1).prod (𝓡∂ 1)) (x := x) (z := y) (v := c)
    (by rw [extChartAt_source]; exact ⟨mem_univ _, mem_univ _⟩)).symm

/-- The orientation of the half-plane in which the frame `(∂/∂x, ∂/∂t)` is positive. -/
def orientation : TangentOrientation ((𝓡 1).prod (𝓡∂ 1)) Plane (1 + 1) where
  toFun _ := frame.orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun i x => ⟨x, frame i⟩,
      fun i => (continuous_const_section (frame i)).continuousOn, true,
      fun _ _ => ⟨frame, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩

/-- The inclusion of the boundary line `t = 0` into the half-plane. -/
def incl (y : Line) : Plane := (y, ⟨0, le_refl _⟩)

/-- The differential of the inclusion of the boundary line is the inclusion of the first
factor. -/
theorem mfderiv_incl (y v : Line) :
    (show Vec from mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y v) = (v, 0) := by
  have h : mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y =
      ContinuousLinearMap.inl ℝ Line Line :=
    mfderiv_prod_left
  rw [h]
  rfl

/-- A frame `e` of the line is positive for `∂/∂x` exactly when its coordinate is positive. -/
theorem lineOrientation_eq_iff (e : Basis (Fin 1) ℝ Line) :
    e.orientation = lineOrientation ↔ 0 < e 0 0 := by
  rw [lineOrientation, eq_comm, Basis.orientation_eq_iff_det_pos, lineFrame_det]

/-- A frame `e` of the line is positive for `-∂/∂x` exactly when its coordinate is negative. -/
theorem lineOrientation_eq_neg_iff (e : Basis (Fin 1) ℝ Line) :
    e.orientation = -lineOrientation ↔ e 0 0 < 0 := by
  have hne : e 0 0 ≠ 0 := by
    have h1 : lineFrame.det e ≠ 0 := (lineFrame.isUnit_det e).ne_zero
    rwa [lineFrame_det] at h1
  have h3 : e.orientation = -lineOrientation ↔ ¬ e.orientation = lineOrientation := by
    have := Module.Finite.of_basis e
    exact ⟨fun h1 h2 => Module.Ray.ne_neg_self _ (h2.symm.trans h1),
      (Orientation.eq_or_eq_neg _ _ (Module.finrank_eq_card_basis e).symm).resolve_left⟩
  rw [h3, lineOrientation_eq_iff e, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩

/-- A frame `c` of the model vector space is positive exactly when its determinant in the
frame `(∂/∂x, ∂/∂t)` is positive. -/
theorem frame_orientation_eq_iff (c : Basis (Fin (1 + 1)) ℝ Vec) :
    c.orientation = frame.orientation ↔
      0 < (c 0).1 0 * (c 1).2 0 - (c 0).2 0 * (c 1).1 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, frame_det]

/-- A frame `c` of the half-plane at the point `x` is positive exactly when its determinant in
the frame `(∂/∂x, ∂/∂t)` is positive. -/
theorem orientation_eq_iff (x : Plane)
    (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x)) :
    c.orientation = orientation.toFun x ↔
      0 < (show Vec from c 0).1 0 * (show Vec from c 1).2 0 -
        (show Vec from c 0).2 0 * (show Vec from c 1).1 0 :=
  frame_orientation_eq_iff c

/-- **Outward vector first.**  Let `c` be a frame of the half-plane at a point of the boundary
line whose first vector points outwards and whose second vector is the image of the frame `e`
of the line.  Then `c` is positive exactly when `e` is positive for `∂/∂x`. -/
theorem orientation_eq_iff_of_outward_first (y : Line)
    (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (incl y)))
    (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y))
    (hc : ∀ i : Fin 1, c i.succ = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y (e i))
    (hn : WithLp.ofLp (Prod.snd (c 0)) 0 < 0) :
    c.orientation = orientation.toFun (incl y) ↔ e.orientation = lineOrientation := by
  have h1 : (show Vec from c 1) = ((show Line from e 0), (0 : Line)) :=
    (hc 0).trans (mfderiv_incl y (e 0))
  have hn' : (show Vec from c 0).2 0 < 0 := hn
  refine (orientation_eq_iff (incl y) c).trans (Iff.trans ?_ (lineOrientation_eq_iff e).symm)
  rw [h1]
  simp only [PiLp.zero_apply, mul_zero, zero_sub, neg_pos]
  constructor
  · intro h
    by_contra h0
    have : 0 ≤ (show Vec from c 0).2 0 * (show Line from e 0) 0 :=
      mul_nonneg_of_nonpos_of_nonpos hn'.le (not_lt.1 h0)
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos hn' h

/-- **Outward vector last.**  Let `c` be a frame of the half-plane at a point of the boundary
line whose first vector is the image of the frame `e` of the line and whose last vector points
outwards.  Then `c` is positive exactly when `e` is positive for `-∂/∂x`. -/
theorem orientation_eq_iff_of_outward_last (y : Line)
    (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (incl y)))
    (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y))
    (hc : ∀ i : Fin 1, c i.castSucc = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y (e i))
    (hn : WithLp.ofLp (Prod.snd (c (Fin.last 1))) 0 < 0) :
    c.orientation = orientation.toFun (incl y) ↔ e.orientation = -lineOrientation := by
  have h1 : (show Vec from c 0) = ((show Line from e 0), (0 : Line)) :=
    (hc 0).trans (mfderiv_incl y (e 0))
  have hn' : (show Vec from c 1).2 0 < 0 := hn
  refine (orientation_eq_iff (incl y) c).trans (Iff.trans ?_ (lineOrientation_eq_neg_iff e).symm)
  rw [h1]
  simp only [PiLp.zero_apply, zero_mul, sub_zero]
  constructor
  · intro h
    by_contra h0
    have : (show Line from e 0) 0 * (show Vec from c 1).2 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h0) hn'.le
    linarith
  · intro h
    exact mul_pos_of_neg_of_neg h hn'

/-- The vector `frame 0` is the pair of the unit vector of the line and of its zero vector. -/
theorem frame_zero : frame 0 = ((EuclideanSpace.single 0 1 : Line), (0 : Line)) := by
  refine coords.injective ?_
  rw [frame, Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [coords]

/-- The vector `frame 1` is the pair of the zero vector of the line and of its unit vector. -/
theorem frame_one : frame 1 = ((0 : Line), (EuclideanSpace.single 0 1 : Line)) := by
  refine coords.injective ?_
  rw [frame, Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [coords]

/-- At every point of the boundary line there is a frame of the half-plane with the outward
vector `-∂/∂t` first and the image of the positive frame `∂/∂x` of the line after it. -/
theorem exists_outward_first (y : Line) :
    ∃ (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (incl y)))
      (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
      (∀ i : Fin 1, c i.succ = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y (e i)) ∧
        WithLp.ofLp (Prod.snd (c 0)) 0 < 0 ∧ e.orientation = lineOrientation := by
  refine ⟨(frame.reindex (Equiv.swap 0 1)).unitsSMul ![-1, 1], lineFrame, fun i => ?_, ?_, rfl⟩
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine Eq.trans ?_ (mfderiv_incl y (lineFrame 0)).symm
    show ((frame.reindex (Equiv.swap 0 1)).unitsSMul ![-1, 1]) 1 = _
    rw [Basis.unitsSMul_apply, Basis.reindex_apply]
    simp [frame_zero, lineFrame]
  · show (((frame.reindex (Equiv.swap 0 1)).unitsSMul ![-1, 1]) 0 : Vec).2 0 < 0
    rw [Basis.unitsSMul_apply, Basis.reindex_apply]
    simp [frame_one]

/-- At every point of the boundary line there is a frame of the half-plane with the image of
the positive frame `∂/∂x` of the line first and the outward vector `-∂/∂t` last. -/
theorem exists_outward_last (y : Line) :
    ∃ (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (incl y)))
      (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
      (∀ i : Fin 1, c i.castSucc = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y (e i)) ∧
        WithLp.ofLp (Prod.snd (c (Fin.last 1))) 0 < 0 ∧ e.orientation = lineOrientation := by
  refine ⟨frame.unitsSMul ![1, -1], lineFrame, fun i => ?_, ?_, rfl⟩
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine Eq.trans ?_ (mfderiv_incl y (lineFrame 0)).symm
    show (frame.unitsSMul ![1, -1]) 0 = _
    rw [Basis.unitsSMul_apply]
    simp [frame_zero, lineFrame]
  · show ((frame.unitsSMul ![1, -1]) 1 : Vec).2 0 < 0
    rw [Basis.unitsSMul_apply]
    simp [frame_one]

/-- **Inward vector first.**  Let `c` be a frame of the half-plane at a point of the boundary
line whose first vector points inwards and whose second vector is the image of the frame `e`
of the line.  Then `c` is positive exactly when `e` is positive for `-∂/∂x`. -/
theorem orientation_eq_iff_of_inward_first (y : Line)
    (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (incl y)))
    (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y))
    (hc : ∀ i : Fin 1, c i.succ = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y (e i))
    (hn : 0 < WithLp.ofLp (Prod.snd (c 0)) 0) :
    c.orientation = orientation.toFun (incl y) ↔ e.orientation = -lineOrientation := by
  have h1 : (show Vec from c 1) = ((show Line from e 0), (0 : Line)) :=
    (hc 0).trans (mfderiv_incl y (e 0))
  have hn' : 0 < (show Vec from c 0).2 0 := hn
  refine (orientation_eq_iff (incl y) c).trans (Iff.trans ?_ (lineOrientation_eq_neg_iff e).symm)
  rw [h1]
  simp only [PiLp.zero_apply, mul_zero, zero_sub, neg_pos]
  constructor
  · intro h
    by_contra h0
    have : 0 ≤ (show Vec from c 0).2 0 * (show Line from e 0) 0 :=
      mul_nonneg hn'.le (not_lt.1 h0)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hn' h

/-- At every point of the boundary line there is a frame of the half-plane with the inward
vector `∂/∂t` first and the image of the positive frame `∂/∂x` of the line after it. -/
theorem exists_inward_first (y : Line) :
    ∃ (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (incl y)))
      (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
      (∀ i : Fin 1, c i.succ = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) incl y (e i)) ∧
        0 < WithLp.ofLp (Prod.snd (c 0)) 0 ∧ e.orientation = lineOrientation := by
  refine ⟨frame.reindex (Equiv.swap 0 1), lineFrame, fun i => ?_, ?_, rfl⟩
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine Eq.trans ?_ (mfderiv_incl y (lineFrame 0)).symm
    show (frame.reindex (Equiv.swap 0 1)) 1 = _
    rw [Basis.reindex_apply]
    simp [frame_zero, lineFrame]
  · show 0 < ((frame.reindex (Equiv.swap 0 1)) 0 : Vec).2 0
    rw [Basis.reindex_apply]
    simp [frame_one]

/-- The two orientations of the line are different. -/
theorem lineOrientation_ne_neg : lineOrientation ≠ -lineOrientation :=
  Module.Ray.ne_neg_self _

end TangentOrientation.HalfPlane
