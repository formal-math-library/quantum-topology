import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates for discs in the ball

Three-space as the plane times a line, with the standard band about the equator of the unit
sphere and its extension along rays outside the ball.
-/

noncomputable section

open Set Metric

namespace Canon.DiscInBall

/-- Euclidean three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point over `v` at height `z`. -/
def pt (v : Plane) (z : ℝ) : Space := planeProdLine (v, z)

/-- The horizontal part of a point. -/
def flat (x : Space) : Plane := (planeProdLine.symm x).1

/-- The height of a point. -/
def height (x : Space) : ℝ := (planeProdLine.symm x).2

/-- A point depends continuously on its horizontal part and its height. -/
theorem continuous_pt : Continuous fun q : Plane × ℝ => pt q.1 q.2 := planeProdLine.continuous

/-- A family of points with continuous horizontal part and height is continuous. -/
@[fun_prop]
theorem continuous_pt_comp {X : Type*} [TopologicalSpace X] {f : X → Plane} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => pt (f x) (g x) :=
  continuous_pt.comp (hf.prodMk hg)

/-- The horizontal part is continuous. -/
@[fun_prop]
theorem continuous_flat : Continuous flat := continuous_fst.comp planeProdLine.symm.continuous

/-- The height is continuous. -/
@[fun_prop]
theorem continuous_height : Continuous height := continuous_snd.comp planeProdLine.symm.continuous

/-- The horizontal part of the point over `v` at height `z` is `v`. -/
@[simp]
theorem flat_pt (v : Plane) (z : ℝ) : flat (pt v z) = v :=
  congrArg Prod.fst (planeProdLine.symm_apply_apply (v, z))

/-- The height of the point over `v` at height `z` is `z`. -/
@[simp]
theorem height_pt (v : Plane) (z : ℝ) : height (pt v z) = z :=
  congrArg Prod.snd (planeProdLine.symm_apply_apply (v, z))

/-- A point is determined by its horizontal part and its height. -/
@[simp]
theorem pt_flat_height (x : Space) : pt (flat x) (height x) = x := planeProdLine.apply_symm_apply x

/-- Two points agree exactly when their horizontal parts and their heights agree. -/
theorem pt_inj {v w : Plane} {y z : ℝ} : pt v y = pt w z ↔ v = w ∧ y = z :=
  planeProdLine.injective.eq_iff.trans Prod.mk_inj

/-- The Pythagorean theorem for the point over `v` at height `z`. -/
theorem norm_pt_sq (v : Plane) (z : ℝ) : ‖pt v z‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := by
  simp [pt, planeProdLine, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The Pythagorean theorem in terms of the horizontal part and the height. -/
theorem norm_sq_eq (x : Space) : ‖x‖ ^ 2 = ‖flat x‖ ^ 2 + height x ^ 2 := by
  conv_lhs => rw [← pt_flat_height x]
  exact norm_pt_sq _ _

/-- The points of the unit sphere, in coordinates. -/
theorem norm_pt_eq_one_iff {v : Plane} {z : ℝ} : ‖pt v z‖ = 1 ↔ ‖v‖ ^ 2 + z ^ 2 = 1 := by
  rw [← norm_pt_sq, sq_eq_one_iff]
  exact ⟨Or.inl, fun h => h.resolve_right fun h' => by linarith [norm_nonneg (pt v z)]⟩

/-- The horizontal part is no longer than the point. -/
theorem norm_flat_le (x : Space) : ‖flat x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_eq x, sq_nonneg (height x), norm_nonneg (flat x), norm_nonneg x]

/-- Scaling acts on both coordinates. -/
theorem smul_pt (r : ℝ) (v : Plane) (z : ℝ) : r • pt v z = pt (r • v) (r * z) := by
  ext i
  fin_cases i <;> simp [pt, planeProdLine]

/-- The standard band about the equator, extended along rays: for `‖q‖ = 1` the point of the unit
sphere at height `s` in the direction `q`. -/
def band (q : Plane) (s : ℝ) : Space := pt (√(1 - s ^ 2) • q) (s * ‖q‖)

/-- The band is continuous. -/
@[fun_prop]
theorem continuous_band : Continuous fun p : Plane × ℝ => band p.1 p.2 := by
  unfold band
  fun_prop

/-- The band preserves the length of its plane variable. -/
theorem norm_band {q : Plane} {s : ℝ} (hs : |s| ≤ 1) : ‖band q s‖ = ‖q‖ := by
  have h : 0 ≤ 1 - s ^ 2 := by nlinarith [abs_le.1 hs]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [band, norm_pt_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt h]
  ring

/-- The band commutes with scaling along rays. -/
theorem band_smul {r : ℝ} (hr : 0 ≤ r) (q : Plane) (s : ℝ) : band (r • q) s = r • band q s := by
  rw [band, band, smul_pt, norm_smul, Real.norm_of_nonneg hr, smul_smul, smul_smul, mul_comm r]
  ring_nf

/-- The horizontal part of a point of the band. -/
@[simp]
theorem flat_band (q : Plane) (s : ℝ) : flat (band q s) = √(1 - s ^ 2) • q := flat_pt _ _

/-- The height of a point of the band. -/
@[simp]
theorem height_band (q : Plane) (s : ℝ) : height (band q s) = s * ‖q‖ := height_pt _ _

/-- The middle of the band is the plane. -/
theorem band_zero_right (q : Plane) : band q 0 = pt q 0 := by simp [band]

/-- The band is injective away from the centre and the poles. -/
theorem band_injOn {q q' : Plane} {s s' : ℝ} (hs : |s| < 1) (hs' : |s'| ≤ 1) (hq : q ≠ 0)
    (h : band q s = band q' s') : q = q' ∧ s = s' := by
  have hn : ‖q‖ = ‖q'‖ := by rw [← norm_band hs.le, h, norm_band hs']
  obtain ⟨h1, h2⟩ := pt_inj.1 h
  rw [← hn] at h2
  have hs2 : s = s' := mul_right_cancel₀ (norm_ne_zero_iff.2 hq) h2
  subst hs2
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.1 hs]
  exact ⟨smul_right_injective Plane (Real.sqrt_pos.2 h0).ne' h1, rfl⟩

/-- The direction in the equator of a point off the axis. -/
def equator (x : Space) : Plane := (√(1 - height x ^ 2))⁻¹ • flat x

/-- A point of the unit sphere off the poles is in the band. -/
theorem band_equator {x : Space} (hx : ‖x‖ = 1) (hz : |height x| < 1) :
    ‖equator x‖ = 1 ∧ band (equator x) (height x) = x := by
  have h0 : 0 < 1 - height x ^ 2 := by nlinarith [abs_lt.1 hz]
  have hn : ‖equator x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [equator, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h0.le]
    have := norm_sq_eq x
    rw [hx] at this
    field_simp
    linarith
  refine ⟨hn, ?_⟩
  rw [band, hn, mul_one, equator, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul,
    pt_flat_height]

/-- The band recovers its equatorial direction and its height. -/
theorem equator_band {q : Plane} {s : ℝ} (hq : ‖q‖ = 1) (hs : |s| < 1) :
    equator (band q s) = q ∧ height (band q s) = s := by
  refine ⟨?_, by simp [hq]⟩
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.1 hs]
  rw [equator, flat_band, height_band, hq, mul_one, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul]

end Canon.DiscInBall
