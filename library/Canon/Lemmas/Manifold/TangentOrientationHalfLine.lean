/-
The closed half-line as a directed edge with a vertex at its end point.
-/
import Canon.Geometry.Manifold.Bordism.Cobordism

/-!
# The closed half-line as a directed edge

The closed half-line `[0, ∞)` is an edge with one vertex, the point `0`.  It has two
directions: away from the vertex, in which `∂/∂t` is positive, and towards the vertex, in which
`-∂/∂t` is positive.  The outward vector at the vertex is `-∂/∂t`, so it is a positive frame
exactly when the edge is directed towards the vertex.

The half-line is taken as `ℝ⁰ × [0, ∞)`, the model of a 1-manifold with boundary whose
boundary is a 0-manifold.

## Main declarations

* `TangentOrientation.HalfLine.orientation`: the two directions of the half-line.
* `TangentOrientation.HalfLine.incl`: the inclusion of the vertex.
* `TangentOrientation.HalfLine.orientation_eq_iff_of_outward`: a frame at the vertex which
  points outwards is positive exactly for the direction towards the vertex.
-/

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace TangentOrientation.HalfLine

/-- The one-point space `ℝ⁰`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 0)

/-- The closed half-line `ℝ⁰ × [0, ∞)`. -/
abbrev Ray : Type := Point × EuclideanHalfSpace 1

/-- The model vector space of the half-line. -/
abbrev Vec : Type := Point × EuclideanSpace ℝ (Fin 1)

/-- The coordinate of a vector of the half-line. -/
def coords : Vec ≃ₗ[ℝ] (Fin (0 + 1) → ℝ) where
  toFun p := fun _ => p.2 0
  invFun f := (0, EuclideanSpace.single 0 (f 0))
  map_add' p q := by
    ext i
    simp
  map_smul' a p := by
    ext i
    simp
  left_inv p := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    ext i
    fin_cases i
    simp
  right_inv f := by
    ext i
    fin_cases i
    simp

/-- The frame `∂/∂t` of the half-line. -/
def frame : Basis (Fin (0 + 1)) ℝ Vec := Basis.ofEquivFun coords

/-- The determinant of a vector of the half-line in the frame `∂/∂t` is its coordinate. -/
theorem frame_det (c : Fin (0 + 1) → Vec) : frame.det c = (c 0).2 0 := by
  rw [Basis.det_apply]
  exact (Matrix.det_fin_one (frame.toMatrix c)).trans rfl

/-- A frame `c` of the model vector space is positive for `∂/∂t` exactly when its coordinate
is positive. -/
theorem frame_orientation_eq_iff (c : Basis (Fin (0 + 1)) ℝ Vec) :
    c.orientation = frame.orientation ↔ 0 < (c 0).2 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, frame_det]

/-- A frame `c` of the model vector space is positive for `-∂/∂t` exactly when its coordinate
is negative. -/
theorem frame_orientation_eq_neg_iff (c : Basis (Fin (0 + 1)) ℝ Vec) :
    c.orientation = -frame.orientation ↔ (c 0).2 0 < 0 := by
  have hne : (c 0).2 0 ≠ 0 := by
    have h1 : frame.det c ≠ 0 := (frame.isUnit_det c).ne_zero
    rwa [frame_det] at h1
  have h3 : c.orientation = -frame.orientation ↔ ¬ c.orientation = frame.orientation := by
    have := Module.Finite.of_basis c
    exact ⟨fun h1 h2 => Module.Ray.ne_neg_self _ (h2.symm.trans h1),
      (Orientation.eq_or_eq_neg _ _ (Module.finrank_eq_card_basis c).symm).resolve_left⟩
  rw [h3, frame_orientation_eq_iff c, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩

/-- A constant vector field on the half-line is continuous. -/
theorem continuous_const_section (c : Vec) :
    Continuous fun x : Ray => (⟨x, c⟩ : TangentBundle ((𝓡 0).prod (𝓡∂ 1)) Ray) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  apply (continuousAt_const (y := c)).congr
  filter_upwards with y
  exact (tangentCoordChange_self (I := (𝓡 0).prod (𝓡∂ 1)) (x := x) (z := y) (v := c)
    (by rw [extChartAt_source]; exact ⟨mem_univ _, mem_univ _⟩)).symm

/-- The two directions of the half-line, as orientations: for `towards = false` the edge is
directed away from the vertex `0` and `∂/∂t` is positive; for `towards = true` the edge is
directed towards the vertex and `-∂/∂t` is positive. -/
def orientation (towards : Bool) : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) Ray (0 + 1) where
  toFun _ := if towards then -frame.orientation else frame.orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun i x => ⟨x, frame i⟩,
      fun i => (continuous_const_section (frame i)).continuousOn, !towards,
      fun _ _ => ⟨frame, fun _ => ⟨rfl, rfl⟩, by
        cases towards
        · exact iff_of_true rfl rfl
        · exact iff_of_false (Module.Ray.ne_neg_self _) (by simp)⟩⟩

/-- The inclusion of the vertex `0` into the half-line. -/
def incl (y : Point) : Ray := (y, ⟨0, le_refl _⟩)

/-- A frame of the half-line at the vertex which points outwards is positive exactly when the
edge is directed towards the vertex. -/
theorem orientation_eq_iff_of_outward (towards : Bool) (y : Point)
    (c : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (incl y)))
    (hn : WithLp.ofLp (Prod.snd (c 0)) 0 < 0) :
    c.orientation = (orientation towards).toFun (incl y) ↔ towards = true := by
  have hn' : (show Vec from c 0).2 0 < 0 := hn
  have h1 : c.orientation = frame.orientation ↔ 0 < (show Vec from c 0).2 0 :=
    frame_orientation_eq_iff c
  have h2 : c.orientation = -frame.orientation ↔ (show Vec from c 0).2 0 < 0 :=
    frame_orientation_eq_neg_iff c
  cases towards
  · exact iff_of_false (fun h => absurd (h1.1 h) (not_lt.2 hn'.le)) (by simp)
  · exact iff_of_true (h2.2 hn') rfl

/-- There is a frame of the half-line at the vertex which points outwards. -/
theorem exists_outward (y : Point) :
    ∃ c : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (incl y)),
      WithLp.ofLp (Prod.snd (c 0)) 0 < 0 := by
  refine ⟨frame.unitsSMul fun _ => -1, ?_⟩
  show ((frame.unitsSMul fun _ => -1) 0 : Vec).2 0 < 0
  rw [Basis.unitsSMul_apply]
  have h : (frame 0 : Vec).2 0 = 1 := by
    have h1 : coords (frame 0) 0 = 1 := by
      rw [frame, Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
      simp
    exact h1
  simp [h]

end TangentOrientation.HalfLine
