/-
Points and curves of the closed disc with four marked points on its boundary circle.
-/
import Canon.Manifold.Models.ClosedBall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The geometry of the disc with four marked points

The closed disc with the points `(0, -1)`, `(1, 0)`, `(0, 1)`, `(-1, 0)` marked, its two
diameters, a loop and a chord at `south`, a quarter of the boundary circle and the twists which
fix the boundary circle.
-/

open Set Metric Manifold Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace MarkedSurface.SquareModel

/-- The closed disc. -/
abbrev Disc : Type := ClosedBall 2

/-- A point of the disc is determined by its two coordinates. -/
theorem ext_coords {x y : Disc} (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) : x = y := by
  refine ClosedBall.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> assumption

/-- The square of the norm by coordinates. -/
theorem norm_sq_coords (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- A vector whose coordinates have squares of sum at most one is in the unit disc. -/
theorem norm_le_of_coords {v : EuclideanSpace ℝ (Fin 2)} (h : v 0 ^ 2 + v 1 ^ 2 ≤ 1) : ‖v‖ ≤ 1 := by
  have := norm_sq_coords v
  nlinarith [norm_nonneg v]

/-- The point of the closed disc with the coordinates `a`, `b`. -/
def point (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) : Disc :=
  ClosedBall.mk !₂[a, b] (norm_le_of_coords (by simpa using h))

/-- The first coordinate of a point given by coordinates. -/
@[simp] theorem point_val_zero (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) : (point a b h).val 0 = a := rfl

/-- The second coordinate of a point given by coordinates. -/
@[simp] theorem point_val_one (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) : (point a b h).val 1 = b := rfl

/-- The point `(0, -1)`. -/
def south : Disc := point 0 (-1) (by norm_num)
/-- The point `(1, 0)`. -/
def east : Disc := point 1 0 (by norm_num)
/-- The point `(0, 1)`. -/
def north : Disc := point 0 1 (by norm_num)
/-- The point `(-1, 0)`. -/
def west : Disc := point (-1) 0 (by norm_num)

open Classical in
/-- The four marked points. -/
def marked : Finset Disc := {south, east, north, west}

open Classical in
/-- The coordinates of a marked point. -/
theorem mem_marked_iff {y : Disc} : y ∈ marked ↔
    (y.val 0 = 0 ∧ y.val 1 = -1) ∨ (y.val 0 = 1 ∧ y.val 1 = 0) ∨
      (y.val 0 = 0 ∧ y.val 1 = 1) ∨ (y.val 0 = -1 ∧ y.val 1 = 0) := by
  simp only [marked, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp [south, east, north, west]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl (ext_coords h0 h1)
    · exact Or.inr (Or.inl (ext_coords h0 h1))
    · exact Or.inr (Or.inr (Or.inl (ext_coords h0 h1)))
    · exact Or.inr (Or.inr (Or.inr (ext_coords h0 h1)))

/-- The squares of the coordinates of a point of the disc. -/
theorem sq_add_sq_le (y : Disc) : y.val 0 ^ 2 + y.val 1 ^ 2 ≤ 1 :=
  norm_sq_coords y.val ▸ pow_le_one₀ (norm_nonneg _) y.norm_val_le

/-- A point of the disc is on the boundary when its coordinates have squares of sum one. -/
theorem mem_boundary_iff (y : Disc) :
    y ∈ (𝓡∂ 2).boundary Disc ↔ y.val 0 ^ 2 + y.val 1 ^ 2 = 1 := by
  rw [ClosedBall.boundary_eq, mem_ofPred_eq, ← norm_sq_coords]
  have h0 := norm_nonneg y.val
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith

/-- The marked points are on the boundary circle. -/
theorem marked_subset_boundary {y : Disc} (hy : y ∈ marked) : y ∈ (𝓡∂ 2).boundary Disc := by
  rw [mem_boundary_iff]
  rcases mem_marked_iff.1 hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rw [h0, h1] <;> norm_num

open Classical in
/-- The four marked points are distinct. -/
theorem card_marked : marked.card = 4 := by
  have h : ∀ {x y : Disc} (i : Fin 2), x.val i ≠ y.val i → x ≠ y := fun i h e => h (by rw [e])
  have h01 : south ≠ east := h 0 (by simp [south, east])
  have h02 : south ≠ north := h 1 (by simp [south, north]; norm_num)
  have h03 : south ≠ west := h 0 (by simp [south, west])
  have h12 : east ≠ north := h 0 (by simp [east, north])
  have h13 : east ≠ west := h 0 (by simp [east, west]; norm_num)
  have h23 : north ≠ west := h 0 (by simp [north, west])
  simp [marked, h01, h02, h03, h12, h13, h23]

/-- The diameter along the axis `k`: the points whose other coordinate is `0`. -/
def diameter (k : Fin 2) : Set Disc := {y | y.val (1 - k) = 0}

/-- The parametrisation of a diameter. -/
def diameterPath : Fin 2 → unitInterval → Disc
  | 0, t => point (2 * t - 1) 0 (by nlinarith [t.2.1, t.2.2])
  | 1, t => point 0 (2 * t - 1) (by nlinarith [t.2.1, t.2.2])

/-- The coordinates of the parametrisation of a diameter. -/
theorem diameterPath_val (k : Fin 2) (t : unitInterval) :
    (diameterPath k t).val k = 2 * t - 1 ∧ (diameterPath k t).val (1 - k) = 0 := by
  fin_cases k <;> simp [diameterPath]

/-- The parametrisation of a diameter is continuous. -/
theorem continuous_diameterPath (k : Fin 2) : Continuous (diameterPath k) := by
  fin_cases k <;>
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;>
      first
      | exact continuous_const
      | exact (continuous_const.mul continuous_subtype_val).sub continuous_const

/-- A diameter is the image of its parametrisation. -/
theorem range_diameterPath (k : Fin 2) : range (diameterPath k) = diameter k := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩; exact (diameterPath_val k t).2
  · intro hy
    have h := sq_add_sq_le y
    fin_cases k
    · have hy' : y.val 1 = 0 := hy
      refine ⟨⟨(y.val 0 + 1) / 2, ?_, ?_⟩, ext_coords ?_ ?_⟩
      · nlinarith
      · nlinarith
      · simp [diameterPath]; ring
      · simp [diameterPath, hy']
    · have hy' : y.val 0 = 0 := hy
      refine ⟨⟨(y.val 1 + 1) / 2, ?_, ?_⟩, ext_coords ?_ ?_⟩
      · nlinarith
      · nlinarith
      · simp [diameterPath, hy']
      · simp [diameterPath]; ring

/-- The ends of a diameter. -/
theorem diameterPath_ends :
    diameterPath 0 0 = west ∧ diameterPath 0 1 = east ∧
      diameterPath 1 0 = south ∧ diameterPath 1 1 = north := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine ext_coords ?_ ?_ <;>
      simp [diameterPath, west, east, south, north] <;> norm_num

/-- The open set of the plane cut from the open disc by a sign of the coordinate across the
diameter along `k`. -/
def side (k : Fin 2) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ‖v‖ < 1 ∧ 0 < ε * v (1 - k)}

/-- A loop at `south` around the lower half of the disc. -/
def loopPath (t : unitInterval) : Disc :=
  point (Real.sin (2 * Real.pi * t) / 2) (-(1 + Real.cos (2 * Real.pi * t)) / 2) (by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ)),
      Real.cos_le_one (2 * Real.pi * (t : ℝ))])

/-- The loop is continuous. -/
theorem continuous_loopPath : Continuous loopPath := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The loop starts and ends at `south`. -/
theorem loopPath_ends : loopPath 0 = south ∧ loopPath 1 = south := by
  constructor <;> refine ext_coords ?_ ?_ <;> simp [loopPath, south] <;> norm_num

/-- The chord from `south` to `east`. -/
def chord : Set Disc := {y | y.val 0 - y.val 1 = 1}

/-- The parametrisation of the chord from `south` to `east`. -/
def chordPath (t : unitInterval) : Disc :=
  point t ((t : ℝ) - 1) (by nlinarith [t.2.1, t.2.2])

/-- The chord is the image of its parametrisation. -/
theorem range_chordPath : range chordPath = chord := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩; simp [chord, chordPath]
  · intro (hy : y.val 0 - y.val 1 = 1)
    have h := sq_add_sq_le y
    refine ⟨⟨y.val 0, by nlinarith, by nlinarith⟩, ext_coords ?_ ?_⟩ <;>
      simp [chordPath]
    linarith

/-- The angle of a twist of the disc which is trivial on the boundary circle. -/
def twistAngle (a : ℝ) (v : Disc) : ℝ := a * (1 - ‖v.val‖)

/-- The twist of the disc. -/
def twistMap (a : ℝ) (v : Disc) : Disc :=
  point (Real.cos (twistAngle a v) * v.val 0 - Real.sin (twistAngle a v) * v.val 1)
    (Real.sin (twistAngle a v) * v.val 0 + Real.cos (twistAngle a v) * v.val 1) (by
    nlinarith [Real.sin_sq_add_cos_sq (twistAngle a v), sq_add_sq_le v])

/-- A twist keeps the distance from the centre. -/
theorem norm_twistMap (a : ℝ) (v : Disc) : ‖(twistMap a v).val‖ = ‖v.val‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_coords, norm_sq_coords]
  simp only [twistMap, point_val_zero, point_val_one]
  nlinarith [Real.sin_sq_add_cos_sq (twistAngle a v)]

/-- Opposite twists cancel. -/
theorem twistMap_neg (a : ℝ) (v : Disc) : twistMap (-a) (twistMap a v) = v := by
  have h : twistAngle (-a) (twistMap a v) = -twistAngle a v := by
    simp [twistAngle, norm_twistMap]
  refine ext_coords ?_ ?_ <;>
    rw [twistMap] <;> simp only [point_val_zero, point_val_one] <;>
    rw [h, Real.cos_neg, Real.sin_neg] <;>
    simp only [twistMap, point_val_zero, point_val_one]
  · linear_combination v.val 0 * Real.sin_sq_add_cos_sq (twistAngle a v)
  · linear_combination v.val 1 * Real.sin_sq_add_cos_sq (twistAngle a v)

/-- The twist is jointly continuous in the amount and the point. -/
theorem continuous_twistMap : Continuous fun x : ℝ × Disc => twistMap x.1 x.2 := by
  have hv : Continuous fun x : ℝ × Disc => x.2.val :=
    ClosedBall.continuous_val.comp continuous_snd
  have hθ : Continuous fun x : ℝ × Disc => twistAngle x.1 x.2 := by
    unfold twistAngle; fun_prop
  have hi : ∀ i : Fin 2, Continuous fun x : ℝ × Disc => x.2.val i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp hv
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The twist as a homeomorphism of the disc. -/
def twist (a : ℝ) : Disc ≃ₜ Disc where
  toFun := twistMap a
  invFun := twistMap (-a)
  left_inv := twistMap_neg a
  right_inv v := by simpa using twistMap_neg (-a) v
  continuous_toFun :=
    continuous_twistMap.comp (f := fun v : Disc => (a, v)) (Continuous.prodMk_right a)
  continuous_invFun :=
    continuous_twistMap.comp (f := fun v : Disc => (-a, v)) (Continuous.prodMk_right (-a))

/-- The twist fixes the marked points. -/
theorem twist_marked (a : ℝ) (v : Disc) (hv : v ∈ marked) : twist a v = v := by
  have h : ‖v.val‖ = 1 := by
    have := marked_subset_boundary hv
    rwa [ClosedBall.boundary_eq] at this
  exact ext_coords (by simp [twist, twistMap, twistAngle, h])
    (by simp [twist, twistMap, twistAngle, h])

/-- The twisted diameter is another curve. -/
theorem twisted_ne : twist 1 '' diameter 1 ≠ diameter 1 := by
  intro h
  have h1 : twist 1 (point 0 2⁻¹ (by norm_num)) ∈ diameter 1 :=
    h ▸ mem_image_of_mem _ (show (point 0 2⁻¹ (by norm_num)).val 0 = 0 from rfl)
  have hn : ‖(point 0 2⁻¹ (by norm_num)).val‖ = 2⁻¹ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [norm_sq_coords]; simp
  simp [diameter, twist, twistMap, twistAngle, hn] at h1
  exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne' h1

/-- The quarter of the boundary circle from `south` to `east`. -/
def quarterPath (t : unitInterval) : Disc :=
  point (Real.sin (Real.pi / 2 * t)) (-Real.cos (Real.pi / 2 * t)) (by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * (t : ℝ))])

/-- The quarter of the boundary circle lies in the boundary. -/
theorem range_quarterPath_subset : range quarterPath ⊆ (𝓡∂ 2).boundary Disc := by
  rintro _ ⟨t, rfl⟩
  rw [mem_boundary_iff]
  simp [quarterPath]

end MarkedSurface.SquareModel
