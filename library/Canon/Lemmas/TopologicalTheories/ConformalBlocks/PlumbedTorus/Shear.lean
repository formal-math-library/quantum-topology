/-
The glueing of the sphere to the torus followed by a shear of the sphere away from the discs.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Band
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign

/-!
# Sheared collapses

A shear turns the sphere about its axis by an angle depending on the height, which is a whole
number of turns near the poles and near the equator, so that after it the collapse still glues the
sphere to the torus.  The middle shear turns by `0` outside `1/20 < p₂ < 1/5` and by `π` at `1/8`;
with it the collapse is not holomorphic off the discs.  The cap shear at a pole makes one full
turn inside the disc of radius `3/8` there: the collapse is holomorphic off that disc, and the
argument of the coordinate on the band is not pinned in that half of the band.

## Main definitions and results

* `FarTopology.PlumbedTorus.Shear`, `FarTopology.PlumbedTorus.midShear`,
  `FarTopology.PlumbedTorus.capShear`: the shears.
* `FarTopology.PlumbedTorus.shearedGlueing`: the glueing.
* `FarTopology.PlumbedTorus.Shear.collapse_mem_iff`: both collapses have the same discs.
* `FarTopology.PlumbedTorus.not_pinned_shear`: with a half turn the argument is not pinned.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks AlgebraicTopology
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)
open RoundSphere (Sign pos neg)

attribute [local instance] PoleSphere.chartedSpace RoundSphere.fact_finrank

/-- The angle of the middle shear at the height `x`. -/
def angle (x : ℝ) : ℝ :=
  π * (Real.smoothTransition (20 * x - 1) * Real.smoothTransition (4 - 20 * x))

/-- The angle of the middle shear is smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

/-- The angle vanishes outside `1/20 < x < 1/5`. -/
theorem angle_eq_zero {x : ℝ} (h : x ≤ 1 / 20 ∨ 1 / 5 ≤ x) : angle x = 0 := by
  rcases h with h | h
  · simp [angle, Real.smoothTransition.zero_of_nonpos (show 20 * x - 1 ≤ 0 by linarith)]
  · simp [angle, Real.smoothTransition.zero_of_nonpos (show 4 - 20 * x ≤ 0 by linarith)]

/-- The angle is `π` at `1/8`. -/
theorem angle_eighth : angle (1 / 8) = π := by
  rw [angle, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 20 * (1 / 8) - 1 by norm_num),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 - 20 * (1 / 8) by norm_num), mul_one,
    mul_one]

/-- The angle of the cap shear at the pole `σ`: from `0` where `σ x ≥ 9/10` it makes half a turn
up to `σ x = 43/50` and another one between `21/25` and `4/5`. -/
def capAngle (σ : Sign) (x : ℝ) : ℝ :=
  π * (Real.smoothTransition (25 * (9 / 10 - σ * x)) +
    Real.smoothTransition (25 * (21 / 25 - σ * x)))

/-- The angle of a cap shear is smooth. -/
theorem contDiff_capAngle (σ : Sign) : ContDiff ℝ ∞ (capAngle σ) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))))

/-- The cap shear makes whole turns outside `4/5 < σ x < 9/10`. -/
theorem cos_capAngle {σ : Sign} {x : ℝ} (h : σ * x ≤ 4 / 5 ∨ 9 / 10 ≤ σ * x) :
    Real.cos (capAngle σ x) = 1 := by
  rcases h with h | h
  · rw [capAngle, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), show π * (1 + 1) = 2 * π by ring,
      Real.cos_two_pi]
  · rw [capAngle, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, mul_zero, Real.cos_zero]

/-- The cap shear makes half a turn at `σ x = 17/20`. -/
theorem capAngle_eq_pi {σ : Sign} {x : ℝ} (h : σ * x = 17 / 20) : capAngle σ x = π := by
  rw [capAngle, h, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero, mul_one]

/-- The turn of three-space about the third axis by an angle depending on the height. -/
def rotateVec (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (f (p 2)) * p 0 - Real.sin (f (p 2)) * p 1,
    Real.sin (f (p 2)) * p 0 + Real.cos (f (p 2)) * p 1, p 2]

/-- A turn keeps the norm. -/
theorem norm_rotateVec (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ‖rotateVec f p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotateVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq (f (p 2))

/-- A turn by a smooth angle is smooth. -/
theorem contDiff_rotateVec {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rotateVec f) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((Real.contDiff_cos.comp (hf.comp (h 2))).mul (h 0)).sub
      ((Real.contDiff_sin.comp (hf.comp (h 2))).mul (h 1))
  · exact ((Real.contDiff_sin.comp (hf.comp (h 2))).mul (h 0)).add
      ((Real.contDiff_cos.comp (hf.comp (h 2))).mul (h 1))
  · exact h 2

/-- The turn of the sphere by an angle depending on the height. -/
def rotate (f : ℝ → ℝ) (p : PoleSphere.UnitSphere) : PoleSphere.UnitSphere :=
  ⟨rotateVec f p.1, mem_sphere_zero_iff_norm.2
    ((norm_rotateVec f p.1).trans (mem_sphere_zero_iff_norm.1 p.2))⟩

/-- A turn of the sphere by a smooth angle is smooth. -/
theorem contMDiff_rotate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (rotate f) :=
  ContMDiff.codRestrict_sphere ((contDiff_rotateVec hf).contMDiff.comp contMDiff_coe_sphere) _

/-- The turn by the opposite angle undoes a turn. -/
theorem rotate_rotate (f g : ℝ → ℝ) (h : ∀ x, g x = -f x) (p : PoleSphere.UnitSphere) :
    rotate g (rotate f p) = p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have := Real.sin_sq_add_cos_sq (f (p.1 2))
  fin_cases i <;> simp [rotate, rotateVec, h]
  · linear_combination p.1 0 * this
  · linear_combination p.1 1 * this

/-- A shear of the sphere about its axis: the angle at each height, a whole number of turns near
the poles and near the equator. -/
structure Shear where
  /-- The angle at a height. -/
  angle : ℝ → ℝ
  /-- The angle is smooth. -/
  contDiff_angle : ContDiff ℝ ∞ angle
  /-- Near the poles and near the equator it is a whole number of turns. -/
  cos_angle : ∀ x, 9 / 10 ≤ |x| ∨ |x| ≤ 1 / 25 → Real.cos (angle x) = 1

/-- The middle shear. -/
def midShear : Shear where
  angle := angle
  contDiff_angle := contDiff_angle
  cos_angle x h := by
    rw [angle_eq_zero, Real.cos_zero]
    rcases h with h | h
    · rcases le_abs.1 h with h | h
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    · exact Or.inl (by linarith [(abs_le.1 h).2])

/-- The shear which makes one full turn in the cap at the pole `σ`. -/
def capShear (σ : Sign) : Shear where
  angle := capAngle σ
  contDiff_angle := contDiff_capAngle σ
  cos_angle x h := by
    refine cos_capAngle ?_
    rcases h with h | h
    · rcases σ.2 with e | e <;> rw [e] <;> rcases le_abs.1 h with h | h <;>
        first | (right; linarith) | (left; linarith)
    · left
      obtain ⟨h, h'⟩ := abs_le.1 h
      rcases σ.2 with e | e <;> rw [e] <;> linarith

/-- The diffeomorphism of a shear. -/
def Shear.diffeo (S : Shear) :
    Diffeomorph (𝓡 2) (𝓡 2) PoleSphere.UnitSphere PoleSphere.UnitSphere ∞ where
  toFun := rotate S.angle
  invFun := rotate fun x => -S.angle x
  left_inv := rotate_rotate S.angle _ fun _ => rfl
  right_inv := rotate_rotate _ S.angle fun _ => (neg_neg _).symm
  contMDiff_toFun := contMDiff_rotate S.contDiff_angle
  contMDiff_invFun := contMDiff_rotate S.contDiff_angle.neg

/-- A shear keeps the height. -/
theorem Shear.diffeo_two (S : Shear) (p : PoleSphere.UnitSphere) : (S.diffeo p).1 2 = p.1 2 :=
  rfl

/-- A shear fixes the points at heights where it makes whole turns. -/
theorem Shear.eq_self (S : Shear) {p : PoleSphere.UnitSphere}
    (h : Real.cos (S.angle (p.1 2)) = 1) : S.diffeo p = p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  show rotateVec S.angle p.1 i = p.1 i
  have hs : Real.sin (S.angle (p.1 2)) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (S.angle (p.1 2))]
  fin_cases i <;> simp [rotateVec, h, hs]

/-- A shear fixes the points of height at least `9/10` in absolute value. -/
theorem Shear.eq_self_of_polar (S : Shear) {p : PoleSphere.UnitSphere} (h : 9 / 10 ≤ |p.1 2|) :
    S.diffeo p = p :=
  S.eq_self (S.cos_angle _ (Or.inl h))

/-- A shear fixes the north pole. -/
theorem Shear.apply_north (S : Shear) : S.diffeo north = north :=
  S.eq_self_of_polar (by norm_num [north])

/-- A shear fixes the south pole. -/
theorem Shear.apply_south (S : Shear) : S.diffeo south = south :=
  S.eq_self_of_polar (by norm_num [south])

/-- A shear preserves the orientation of the sphere. -/
theorem Shear.preservesAt (S : Shear) (p : PoleSphere.UnitSphere) :
    (Manifold.sphereOrientation 2).PreservesAt (Manifold.sphereOrientation 2) S.diffeo p := by
  have : PreconnectedSpace PoleSphere.UnitSphere := RoundSphere.preconnectedSpace_sphere
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph (Manifold.sphereOrientation 2)
    (Manifold.sphereOrientation 2) S.diffeo with h | h
  · exact h p
  · have he : S.diffeo =ᶠ[𝓝 north] id := by
      have hopen : IsOpen {x : PoleSphere.UnitSphere | (9 / 10 : ℝ) < x.1 2} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds (show (9 / 10 : ℝ) < north.1 2 by norm_num [north])] with x hx
        using S.eq_self_of_polar ((le_of_lt hx).trans (le_abs_self _))
    exact (((Manifold.Orientation.preservesAt_id _ north).congr_of_eventuallyEq he.symm).not_neg
      (h north)).elim

/-- In the coordinate at either pole a shear is a rotation. -/
theorem Shear.chart_diffeo (S : Shear) (σ : Sign) (p : PoleSphere.UnitSphere) :
    PoleSphere.chart σ (S.diffeo p) =
      Complex.exp (((σ * S.angle (p.1 2) : ℝ) : ℂ) * Complex.I) * PoleSphere.chart σ p := by
  rw [PoleSphere.chart_apply, PoleSphere.chart_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, S.diffeo_two, ← mul_div_assoc]
  congr 1
  show ((rotateVec S.angle p.1 0 : ℝ) : ℂ) + ((σ : ℝ) : ℂ) * (rotateVec S.angle p.1 1 : ℝ) *
    Complex.I = _
  rcases σ.2 with e | e <;> rw [e] <;>
    simp [rotateVec, Complex.ofReal_sin, Complex.ofReal_cos] <;>
    linear_combination -Complex.sin (S.angle (p.1 2) : ℂ) * (p.1 1 : ℂ) * Complex.I_sq

/-- A shear keeps the modulus of the coordinate at either pole. -/
theorem Shear.norm_chart_diffeo (S : Shear) (σ : Sign) (p : PoleSphere.UnitSphere) :
    ‖PoleSphere.chart σ (S.diffeo p)‖ = ‖PoleSphere.chart σ p‖ := by
  rw [S.chart_diffeo, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A shear keeps the domain of the coordinate at either pole. -/
theorem Shear.mem_source_iff (S : Shear) (σ : Sign) (p : PoleSphere.UnitSphere) :
    S.diffeo p ∈ (PoleSphere.chart σ).source ↔ p ∈ (PoleSphere.chart σ).source := by
  rw [PoleSphere.mem_chart_source, PoleSphere.mem_chart_source, S.diffeo_two]

/-- `|u|² (1 + σ p₂) = 1 - σ p₂` for the coordinate `u` at the pole `σ`. -/
theorem normSq_chart (σ : Sign) {p : PoleSphere.UnitSphere}
    (hp : p ∈ (PoleSphere.chart σ).source) :
    Complex.normSq (PoleSphere.chart σ p) * (1 + (σ : ℝ) * p.1 2) = 1 - (σ : ℝ) * p.1 2 := by
  rw [PoleSphere.mem_chart_source] at hp
  rw [PoleSphere.chart_apply, map_div₀, Complex.normSq_ofReal,
    show (σ : ℝ) * p.1 1 * Complex.I = (((σ : ℝ) * p.1 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.normSq_add_mul_I, div_mul_eq_mul_div, mul_div_mul_right _ _ hp, div_eq_iff hp]
  linear_combination RoundSphere.sum_sq p + (p.1 1 ^ 2 + p.1 2 ^ 2) * σ.mul_self

/-- Within radius `3/4` of the pole `σ` the height is at least `7/25` on that side. -/
theorem le_height {σ : Sign} {p : PoleSphere.UnitSphere}
    (hp : p ∈ (PoleSphere.chart σ).source) (h : ‖PoleSphere.chart σ p‖ ≤ 3 / 4) :
    7 / 25 ≤ (σ : ℝ) * p.1 2 := by
  have h1 : Complex.normSq (PoleSphere.chart σ p) ≤ 9 / 16 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (PoleSphere.chart σ p)]
  have h2 := normSq_chart σ hp
  have hp' : 0 < 1 + (σ : ℝ) * p.1 2 := by
    refine lt_of_le_of_ne ?_ (Ne.symm (PoleSphere.mem_chart_source.1 hp))
    have := RoundSphere.sum_sq p
    rcases σ.2 with e | e <;> rw [e] <;>
      nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  nlinarith

/-- Outside radius `3/8` about the pole `σ` the height is less than `4/5` on that side. -/
theorem height_lt {σ : Sign} {p : PoleSphere.UnitSphere}
    (h : p ∈ (PoleSphere.chart σ).source → 3 / 8 ≤ ‖PoleSphere.chart σ p‖) :
    (σ : ℝ) * p.1 2 < 4 / 5 := by
  by_cases hp : p ∈ (PoleSphere.chart σ).source
  · have h1 : 9 / 64 ≤ Complex.normSq (PoleSphere.chart σ p) := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [h hp]
    have h2 := normSq_chart σ hp
    nlinarith
  · have h0 := not_not.1 fun e => hp (PoleSphere.mem_chart_source.2 e)
    linarith

/-- The middle shear fixes the discs of radius `3/4` about the poles. -/
theorem midShear_eq_self_of_norm_le {σ : Sign} {p : PoleSphere.UnitSphere}
    (hp : p ∈ (PoleSphere.chart σ).source) (h : ‖PoleSphere.chart σ p‖ ≤ 3 / 4) :
    midShear.diffeo p = p := by
  have h3 := le_height hp h
  refine midShear.eq_self ?_
  show Real.cos (angle _) = 1
  rw [angle_eq_zero, Real.cos_zero]
  rcases σ.2 with e | e <;> rw [e] at h3
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

variable (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

variable (S : Shear)

/-- Off the seam the sheared collapse avoids the marked points. -/
theorem notMem_points_of_collapse {y : FlatTorus 2} (hy : y ∉ range seam) :
    S.diffeo (collapse y) ∉ (markedPoleSphere 0 ∅ r).points := fun h =>
  collapse_notMem_poles hy <| mem_poles.2 <| by
    rcases mem_poles.1 (((mem_points_markedPoleSphere 0 ∅ r).1 h).resolve_right
      (Finset.notMem_empty _)) with e | e
    · exact Or.inl (S.diffeo.injective (e.trans S.apply_north.symm))
    · exact Or.inr (S.diffeo.injective (e.trans S.apply_south.symm))

/-- The sheared collapse is continuous into the sphere with the poles pinched. -/
theorem continuous_pinch_shear :
    Continuous fun y => pinchMap north south (S.diffeo (collapse y)) := by
  refine continuous_comp_collapse (f := fun x => pinchMap north south (S.diffeo x))
    ((map_continuous (pinchMap north south)).comp S.diffeo.continuous) ?_
  rw [S.apply_north, S.apply_south]
  exact pinchMap_left_eq_right north south

/-- The glueing of the sphere at its poles to the torus with the sheared collapse. -/
def shearedGlueing : (markedPoleSphere 0 ∅ r).Glueing (northPoint 0 ∅ r) (southPoint 0 ∅ r)
    poleGlueingMap (markedTorusWith ∅ r') where
  isGlueingMap := (glueing r r').isGlueingMap
  seam := seam
  collapse y := S.diffeo (collapse y)
  injective_seam := injective_seam
  collapse_seam u := (congrArg S.diffeo (collapse_seam u)).trans S.apply_north
  bijOn_collapse := by
    refine BijOn.comp (g := S.diffeo) (t := ({north, south} : Set _)ᶜ) ?_
      bijOn_collapse_compl_range_seam
    refine ⟨fun x hx h => hx ?_, S.diffeo.injective.injOn,
      fun x hx => ⟨S.diffeo.symm x, fun h => hx ?_,
      S.diffeo.apply_symm_apply x⟩⟩
    · rcases h with e | e
      · exact Or.inl (S.diffeo.injective (e.trans S.apply_north.symm))
      · exact Or.inr (S.diffeo.injective (e.trans S.apply_south.symm))
    · rcases h with e | e
      · exact Or.inl
          ((S.diffeo.apply_symm_apply x).symm.trans ((congrArg S.diffeo e).trans S.apply_north))
      · exact Or.inr
          ((S.diffeo.apply_symm_apply x).symm.trans ((congrArg S.diffeo e).trans S.apply_south))
  contMDiffOn_collapse := S.diffeo.contMDiff.comp_contMDiffOn contMDiffOn_collapse_compl_range_seam
  preservesAt_collapse y hy := (S.preservesAt _).comp
    (preservesAt_collapse_of_notMem_range_seam hy) (S.diffeo.contMDiff.mdifferentiableAt (by simp))
    ((contMDiffAt_collapse fun e => hy (range_seam.symm.subset e)).mdifferentiableAt (by simp))
  exists_polar := by
    refine ⟨northChart, southChart, northFrame, southFrame, polarTorus, 1 / 3, by norm_num,
      contMDiff_northChart, northChart_zero, northFrame_apply, contMDiff_southChart,
      southChart_zero, southFrame_apply, poleGlueingMap_planeRay,
      fun θ => isLocalDiffeomorphAt_polarTorus (0, θ), fun θ => (seam_rayMap_planeRay θ).symm,
      fun ρ θ h0 h1 => ?_, fun ρ θ h1 h0 => ?_⟩
    · show S.diffeo (collapse (polarTorus (ρ, θ))) = northChart (polar ρ θ)
      rw [collapse_polarTorus_of_pos h0, ← northChart_polar]
      refine S.eq_self_of_polar (le_trans ?_ (le_abs_self _))
      have hs : (polar ρ θ) 0 ^ 2 + (polar ρ θ) 1 ^ 2 = ρ ^ 2 := by
        simp [polar]; linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
      show (9 / 10 : ℝ) ≤ 1 * (4 - (polar ρ θ) 0 ^ 2 - (polar ρ θ) 1 ^ 2) /
        ((polar ρ θ) 0 ^ 2 + (polar ρ θ) 1 ^ 2 + 4)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · show S.diffeo (collapse (polarTorus (ρ, θ))) = southChart (polar (-ρ) (-θ))
      rw [collapse_polarTorus_of_neg h0, ← southChart_polar]
      refine S.eq_self_of_polar (le_trans ?_ (neg_le_abs _))
      have hs : (polar (-ρ) (-θ)) 0 ^ 2 + (-(polar (-ρ) (-θ)) 1) ^ 2 = ρ ^ 2 := by
        simp [polar]; linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
      show (9 / 10 : ℝ) ≤ -(-1 * (4 - (polar (-ρ) (-θ)) 0 ^ 2 - (-(polar (-ρ) (-θ)) 1) ^ 2) /
        ((polar (-ρ) (-θ)) 0 ^ 2 + (-(polar (-ρ) (-θ)) 1) ^ 2 + 4))
      rw [neg_one_mul, neg_div, neg_neg, le_div_iff₀ (by positivity)]
      nlinarith
  continuous_pinch := continuous_pinch_shear S
  mem_points_iff y := ⟨fun h => (Finset.notMem_empty _ h).elim,
    fun h => (notMem_points_of_collapse r S h.1 h.2).elim⟩
  ray_eq y := (Finset.notMem_empty _ y.2).elim
  lagrangian_eq := by
    refine Eq.symm ?_
    have : Subsingleton (singularCohomologyB ℤ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 1) :=
      subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
    have h1 : ∀ L : Submodule ℤ (singularCohomologyB ℤ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 1),
        Submodule.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap north south)) L = ⊤ := fun L =>
      eq_top_iff.2 fun b _ => by
        rw [Submodule.mem_comap, Subsingleton.elim (singularCohomologyB.map ℤ ℤ 1 _ b) 0]
        exact Submodule.zero_mem _
    refine (congrArg (Submodule.map (singularCohomologyB.map ℤ ℤ 1
      (⟨fun y => pinchMap north south (S.diffeo (collapse y)), continuous_pinch_shear S⟩ :
        C(FlatTorus 2, Pinch north south)))) (h1 _)).trans ?_
    rw [Submodule.map_top]
    refine range_map_eq_span_windingClassOne _ pinchRetract (fun s => ?_) fun z => ?_
    · show pinchMap north south (S.diffeo (collapse (FlatTorus.proj !₂[0, s]))) =
        pinchMap north south (S.diffeo (collapse (FlatTorus.proj 0)))
      rw [collapse_proj, collapse_proj, sphPt_of_fst_eq_zero (by simp),
        sphPt_of_fst_eq_zero (by simp)]
    · show heightMap (S.diffeo (collapse (FlatTorus.proj z))) = _
      rw [← heightMap_collapse_proj z]
      rfl

variable {r} {S}

/-- Over `0 < t < 1` the collapse is the point of the sphere at `(t, s)`. -/
theorem collapse_proj_eq_sphPt {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ∈ Ioo (0 : ℝ) 1) :
    collapse (FlatTorus.proj z) = sphPt z := by
  rw [collapse_proj, Int.fract_eq_self.2 ⟨hz.1.le, hz.2⟩]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Discs and annuli about the poles are the same for both collapses. -/
theorem Shear.collapse_mem_iff {i : PointIndex (markedPoleSphere 0 ∅ r) 1} {U : Set ℂ}
    (hi : i = Sum.inl (northPoint 0 ∅ r) ∨ i = Sum.inl (southPoint 0 ∅ r))
    (hU : ∀ z z' : ℂ, ‖z‖ = ‖z'‖ → z ∈ U → z' ∈ U) {y : FlatTorus 2} :
    S.diffeo (collapse y) ∈ preimageAt r i U ↔ collapse y ∈ preimageAt r i U := by
  show S.diffeo (collapse y) ∈ (sphereCoord r i).source ∩ sphereCoord r i ⁻¹' U ↔
    collapse y ∈ (sphereCoord r i).source ∩ sphereCoord r i ⁻¹' U
  rcases hi with rfl | rfl <;> simp only [sphereCoord_north, sphereCoord_south] <;>
    refine and_congr (S.mem_source_iff _ _) ⟨hU _ _ ?_, hU _ _ ?_⟩ <;>
    simp [S.norm_chart_diffeo]

/-- A set of numbers which norms decide. -/
theorem mem_of_norm_eq {δ : ℝ} :
    (∀ z z' : ℂ, ‖z‖ = ‖z'‖ → z ∈ ball 0 δ → z' ∈ ball 0 δ) ∧
    (∀ z z' : ℂ, ‖z‖ = ‖z'‖ → z ∈ closedBall 0 δ → z' ∈ closedBall 0 δ) ∧
    ∀ {ρ : ℝ} (z z' : ℂ), ‖z‖ = ‖z'‖ → z ∈ ball 0 δ \ closedBall 0 ρ →
      z' ∈ ball 0 δ \ closedBall 0 ρ :=
  ⟨fun z z' e => by simp [e], fun z z' e => by simp [e], fun z z' e => by simp [e]⟩

/-- Within radius `3/4` of the poles the middle shear changes nothing. -/
theorem midShear_eq_self_of_mem {i : PointIndex (markedPoleSphere 0 ∅ r) 1} {U : Set ℂ}
    (hi : i = Sum.inl (northPoint 0 ∅ r) ∨ i = Sum.inl (southPoint 0 ∅ r))
    (hU : U ⊆ closedBall 0 (3 / 4)) {p : PoleSphere.UnitSphere} (h : p ∈ preimageAt r i U) :
    midShear.diffeo p = p := by
  obtain ⟨hs, hu⟩ := h
  have hn := mem_closedBall_zero_iff.1 (hU hu)
  rcases hi with rfl | rfl
  · change p ∈ (sphereCoord r _).source at hs
    change ‖sphereCoord r _ p‖ ≤ 3 / 4 at hn
    rw [sphereCoord_north] at hs hn
    exact midShear_eq_self_of_norm_le hs hn
  · change p ∈ (sphereCoord r _).source at hs
    change ‖sphereCoord r _ p‖ ≤ 3 / 4 at hn
    rw [sphereCoord_south] at hs hn
    exact midShear_eq_self_of_norm_le hs hn

variable (r) (S)

/-- Where the sheared collapse is holomorphic off discs, there `u` is the exponential of the
coordinate. -/
theorem chart_shear_collapse_eq_exp {a : ℝ} (ha₀ : 0 < a) (ha : a < 1)
    (hhol : ∀ y, S.diffeo (collapse y) ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 a) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 a) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure 0).Curve)
        (M' := (sphereCurve r).complexStructure.Curve) (fun q => S.diffeo (collapse q)) y)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ∈ Ioo (level a) (1 - level a)) :
    PoleSphere.chart pos (S.diffeo (collapse (FlatTorus.proj z))) =
      Complex.exp (cylinder 0 z) := by
  have hl := level_lt_half ha
  have hl0 := level_pos ha₀
  set F := fun η => PoleSphere.chart pos
    (S.diffeo (collapse (FlatTorus.proj ((cylinder 0).symm η)))) with hF
  have hdiff : DifferentiableOn ℂ F (strip (level a) (1 - level a)) := by
    intro η hη
    obtain ⟨h₁, h₂⟩ := symm_mem_Ioo (k := 0) hη
    set v := (cylinder 0).symm η
    have hf : FlatTorus.lift (FlatTorus.proj v) 0 = v 0 := by
      rw [lift_proj_apply, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    have hout : S.diffeo (collapse (FlatTorus.proj v)) ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 a) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 a) := by
      rintro (h | h)
      · replace h := (mem_preimage_north r).1
          ((S.collapse_mem_iff (Or.inl rfl) mem_of_norm_eq.2.1).1 h)
        rw [mem_closedBall_zero_iff, norm_chart_collapse, hf] at h
        exact not_lt.2 h ((lt_radius_iff (by linarith) (by linarith)).2 h₁)
      · obtain ⟨hne, h⟩ := (mem_preimage_south r).1
          ((S.collapse_mem_iff (Or.inr rfl) mem_of_norm_eq.2.1).1 h)
        rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, hf, inv_le_comm₀
          (radius_pos (by linarith) (by linarith)) ha₀] at h
        rw [← level_inv ha₀,
          ← radius_lt_iff (t := v 0) (by linarith) (by linarith [level_inv ha₀])] at h₂
        exact not_lt.2 h h₂
    let := chartedSpace 0
    have := PoleSphere.isManifold
    have hsrc : S.diffeo (collapse (FlatTorus.proj v)) ∈ (PoleSphere.chart pos).source :=
      (S.mem_source_iff pos _).2 (collapse_mem_source _)
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (PoleSphere.chart pos)
        (S.diffeo (collapse (FlatTorus.proj v))) :=
      ((contMDiffOn_of_mem_maximalAtlas (PoleSphere.mem_maximalAtlas pos)).contMDiffAt
        ((PoleSphere.chart pos).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    exact (differentiableAt_comp_cylinder (k := 0)
      (hc.comp (FlatTorus.proj v) (hhol _ hout))).differentiableWithinAt
  have hmid : cylinder 0 !₂[1 / 2, 0] = 0 := cylinder_mid
  have h0 : (0 : ℂ) ∈ strip (level a) (1 - level a) :=
    hmid ▸ cylinder_mem_strip (by constructor <;> simp <;> linarith)
  have hhalf : Real.cos (π * (1 / 2)) = 0 := by
    rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
  have h1 : radius (1 / 2) = 1 := by
    rw [radius, show π * (1 / 2) = π / 2 by ring]
    simp
  have hs : (cylinder 0).symm 0 = !₂[1 / 2, 0] := (cylinder 0).symm_apply_eq.2 hmid.symm
  have hnear : F =ᶠ[𝓝 0] Complex.exp := by
    have hev : ∀ᶠ v in 𝓝 (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)),
        PoleSphere.chart pos (S.diffeo (collapse (FlatTorus.proj v))) =
          Complex.exp (cylinder 0 v) := by
      have hc : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) => radius (v 0)) !₂[1 / 2, 0] :=
        ContinuousAt.div (by fun_prop) (by fun_prop)
          (one_add_cos_pos (t := (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0)
            (by norm_num) (by norm_num)).ne'
      have hrad : ∀ᶠ v in 𝓝 (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)),
          radius (v 0) ∈ Ioo (3 / 8) (8 / 3) :=
        hc.eventually_mem (Ioo_mem_nhds (show 3 / 8 < radius (1 / 2) by rw [h1]; norm_num)
          (show radius (1 / 2) < 8 / 3 by rw [h1]; norm_num))
      have hcos : ∀ᶠ v in 𝓝 (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)),
          |Real.cos (π * v 0)| < 1 / 25 :=
        (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
          (show |Real.cos (π * (1 / 2))| < 1 / 25 by rw [hhalf]; norm_num))
      have h01 : ∀ᶠ v in 𝓝 (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)), v 0 ∈ Ioo (0 : ℝ) 1 :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.eventually_mem
          (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hrad, hcos, h01] with v hv hv' hv''
      rw [collapse_proj_eq_sphPt hv'', S.eq_self (p := sphPt v) (S.cos_angle _ (Or.inr hv'.le)),
        exp_cylinder_eq hv''.1 hv''.2 hv.1.le hv.2.le]
    filter_upwards [(cylinder 0).symm.continuous.continuousAt.eventually (hs.symm ▸ hev)] with η hη
    rw [hF]
    exact hη.trans (by rw [Homeomorph.apply_symm_apply])
  have heq := (hdiff.analyticOnNhd (isOpen_strip _ _)).eqOn_of_preconnected_of_eventuallyEq
    (Complex.differentiable_exp.differentiableOn.analyticOnNhd (isOpen_strip _ _))
    (isPreconnected_strip _ _) h0 hnear (cylinder_mem_strip (k := 0) hz)
  simpa only [hF, Homeomorph.symm_apply_apply] using heq

/-- At `(1, 0, 0)` a shear changes nothing. -/
theorem Shear.collapse_midPoint : S.diffeo (collapse midPoint) = equatorPoint := by
  rw [PlumbedTorus.collapse_midPoint]
  refine S.eq_self (S.cos_angle _ (Or.inr ?_))
  show |Real.cos (π * (1 / 2))| ≤ 1 / 25
  rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
  norm_num

/-- Near the middle a shear changes nothing. -/
theorem Shear.eventually_collapse_eq :
    ∀ᶠ q in 𝓝 midPoint, S.diffeo (collapse q) = collapse q := by
  have hopen : IsOpen {x : PoleSphere.UnitSphere | |x.1 2| < 1 / 25} :=
    isOpen_lt (by fun_prop) continuous_const
  have hc : ContinuousAt collapse midPoint :=
    (contMDiffAt_collapse fun e => midPoint_notMem_range_seam
      (range_seam.symm.subset e)).continuousAt
  filter_upwards [hc.eventually_mem (hopen.mem_nhds (show |(collapse midPoint).1 2| < 1 / 25 by
    rw [PlumbedTorus.collapse_midPoint]
    show |Real.cos (π * (1 / 2))| < 1 / 25
    rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
    norm_num))] with q hq using S.eq_self (S.cos_angle _ (Or.inr (le_of_lt hq)))

/-- The band is the same for both collapses. -/
theorem Shear.band_eq (δ : ℝ) :
    (fun q => S.diffeo (collapse q)) ⁻¹' (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
      preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ)) =
    collapse ⁻¹' (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
      preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ)) :=
  Set.ext fun _ => or_congr (S.collapse_mem_iff (Or.inl rfl) mem_of_norm_eq.1)
    (S.collapse_mem_iff (Or.inr rfl) mem_of_norm_eq.1)

/-- On the side away from its pole and out of the disc of radius `3/8` at it a cap shear changes
nothing. -/
theorem capShear_eq_self {σ : Sign} {p : PoleSphere.UnitSphere} (h : σ * p.1 2 ≤ 4 / 5) :
    (capShear σ).diffeo p = p :=
  (capShear σ).eq_self (cos_capAngle (Or.inl h))

/-- The collapse with a cap shear is holomorphic off the discs of radius `3/8`. -/
theorem mdifferentiableAt_capShear (σ : Sign) {y : FlatTorus 2}
    (hy : (capShear σ).diffeo (collapse y) ∉
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure 0).Curve)
      (M' := (sphereCurve r).complexStructure.Curve)
      (fun q => (capShear σ).diffeo (collapse q)) y := by
  have hy₀ : collapse y ∉
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2)) := fun h =>
    hy (h.imp ((capShear σ).collapse_mem_iff (Or.inl rfl) mem_of_norm_eq.2.1).2
      ((capShear σ).collapse_mem_iff (Or.inr rfl) mem_of_norm_eq.2.1).2)
  have hlt : (σ : ℝ) * (collapse y).1 2 < 4 / 5 := height_lt fun hs => by
    by_contra hn
    have hle : ‖PoleSphere.chart σ (collapse y)‖ ≤ 3 / 4 / 2 := by linarith [not_le.1 hn]
    rcases σ.2 with e | e
    · have : σ = pos := Subtype.ext e
      subst this
      exact hy₀ (Or.inl ((mem_preimage_north r).2 (mem_closedBall_zero_iff.2 hle)))
    · have : σ = neg := Subtype.ext e
      subst this
      exact hy₀ (Or.inr ((mem_preimage_south r).2
        ⟨collapse_mem_neg_source.1 hs, mem_closedBall_zero_iff.2 hle⟩))
  have hopen : IsOpen {x : PoleSphere.UnitSphere | (σ : ℝ) * x.1 2 < 4 / 5} :=
    isOpen_lt (by fun_prop) continuous_const
  have hc : ContinuousAt collapse y := (mdifferentiableAt_collapse (k := 0) r hy₀).continuousAt
  refine (mdifferentiableAt_collapse r hy₀).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_mem (hopen.mem_nhds hlt)] with q hq using
    capShear_eq_self hq.le

/-- On the collars of the discs of radius `3/4` a cap shear changes nothing. -/
theorem capShear_collar (σ : Sign) {y : FlatTorus 2}
    (hy : collapse y ∈
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2))) :
    (capShear σ).diffeo (collapse y) = collapse y := by
  refine capShear_eq_self ?_
  rcases hy with h | h
  · obtain ⟨h1, h2⟩ := (mem_preimage_north r).1 h
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    have hlo := le_height (collapse_mem_source y) h1.le
    have hhi := height_lt (σ := pos) (p := collapse y) fun _ => by linarith
    simp only [pos, one_mul] at hlo hhi
    rcases σ.2 with e | e <;> rw [e] <;> linarith
  · obtain ⟨hne, h1, h2⟩ := (mem_preimage_south r).1 h
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    have hlo := le_height (collapse_mem_neg_source.2 hne) h1.le
    have hhi := height_lt (σ := neg) (p := collapse y) fun _ => by linarith
    simp only [neg, neg_one_mul] at hlo hhi
    rcases σ.2 with e | e <;> rw [e] <;> linarith

/-- With a half turn at some height the torus has no coordinate on the band with pinned argument:
off the discs the holomorphic collapse turns nothing, and inside them the argument is pinned. -/
theorem not_pinned_shear {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hS : S.angle x = π) {δ ρ : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1) {w : FlatTorus 2 → ℂ}
    (hhol : ∀ y, S.diffeo (collapse y) ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 ρ) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure 0).Curve)
        (M' := (sphereCurve r).complexStructure.Curve) (fun q => S.diffeo (collapse q)) y)
    (hw : (torusStructure 0).IsHolomorphicOn w ((fun q => S.diffeo (collapse q)) ⁻¹'
      (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ))))
    (hp : ∀ y, S.diffeo (collapse y) ∈
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (S.diffeo (collapse y)))
    (hpin : ∀ y ∉ range seam,
      (S.diffeo (collapse y) ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) →
        w y * conj ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (S.diffeo (collapse y))) ∈
          Complex.slitPlane) ∧
      (S.diffeo (collapse y) ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ) →
        w y * (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (S.diffeo (collapse y)) ∈
          Complex.slitPlane)) :
    False := by
  have hδ := hρ.trans hρδ
  have hl := level_lt_half hδ'
  have hl1 := level_pos hρ
  have hmono : level ρ < level δ := mul_lt_mul_of_pos_left
    (Real.arctan_lt_arctan_iff.2 hρδ) (div_pos two_pos Real.pi_pos)
  have hband : ∀ {z : EuclideanSpace ℝ (Fin 2)}, |z 0| < level δ →
      w (FlatTorus.proj z) = Complex.exp (cylinder 0 z) := by
    refine fun {z} hz => eq_exp_of_collar r hρ hρδ hδ' (fun y hy => hw y ?_) (fun v hv => ?_) hz
    · exact hy.imp (S.collapse_mem_iff (Or.inl rfl) mem_of_norm_eq.1).2
        (S.collapse_mem_iff (Or.inr rfl) mem_of_norm_eq.1).2
    · rw [hp _ ((S.collapse_mem_iff (Or.inl rfl) mem_of_norm_eq.2.2).2
        (collapse_mem_collar r hρ hρδ hδ' hv))]
      show sphereCoord r _ _ = _
      rw [sphereCoord_north]
      exact chart_shear_collapse_eq_exp r S hρ (by linarith) hhol ⟨hv.1, by linarith [hv.2]⟩
  have hreal : ∀ x : ℝ, Complex.exp (cylinder 0 !₂[x, 0]) = (Real.exp (potential x) : ℂ) := by
    intro x
    simp [cylinder_apply]
  have hneg : ∀ x : ℝ, 0 < x → (-(x : ℂ)) ∉ Complex.slitPlane := fun x hx h => by
    rw [Complex.mem_slitPlane_iff] at h
    simp at h
    linarith
  -- the half turn happens at `s`
  set s := Real.arccos x / π with hs
  have hs0 : 0 < s := div_pos (Real.arccos_pos.2 hx.2) Real.pi_pos
  have hs1 : s < 1 := (div_lt_one Real.pi_pos).2
    ((Real.arccos_le_pi x).lt_of_ne (mt Real.arccos_eq_pi.1 (not_le.2 hx.1)))
  have hcos : Real.cos (π * s) = x := by
    rw [hs, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hx.1.le hx.2.le]
  have hchart : PoleSphere.chart pos (S.diffeo (collapse (FlatTorus.proj !₂[s, 0]))) =
      -(radius s : ℂ) := by
    rw [collapse_proj_eq_sphPt (z := !₂[s, 0]) ⟨hs0, hs1⟩, S.chart_diffeo, chart_sphPt,
      show (sphPt !₂[s, 0]).1 2 = Real.cos (π * s) from rfl, hcos, hS]
    simp [pos, Complex.exp_pi_mul_I]
  have hlevel : s ∉ Ioo (level ρ) (1 - level ρ) := fun hmem => by
    have h := chart_shear_collapse_eq_exp r S hρ (by linarith) hhol (z := !₂[s, 0]) hmem
    rw [hchart, hreal] at h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at this
    linarith [Real.exp_pos (potential s), radius_pos hs0 hs1]
  rcases le_or_gt s (level ρ) with hle | hgt
  · set z : EuclideanSpace ℝ (Fin 2) := !₂[s, 0]
    have hz : z 0 = s := rfl
    have hf : FlatTorus.lift (FlatTorus.proj z) 0 = s := by
      rw [lift_proj_apply, hz, Int.fract_eq_self.2 ⟨hs0.le, hs1⟩]
    have hmem := (S.collapse_mem_iff (Or.inl rfl) mem_of_norm_eq.1).2
      ((mem_preimage_north r (U := ball 0 δ) (y := FlatTorus.proj z)).2 (by
        rw [mem_ball_zero_iff, norm_chart_collapse, hf, radius_lt_iff hs0.le hs1]
        linarith))
    have h : w (FlatTorus.proj z) * conj (sphereCoord r (Sum.inl (northPoint 0 ∅ r))
        (S.diffeo (collapse (FlatTorus.proj z)))) ∈ Complex.slitPlane :=
      (hpin _ fun h' => hs0.ne'
        (hf.symm.trans (range_seam.subset (h' : FlatTorus.proj z ∈ range seam)))).1 hmem
    rw [hband (abs_lt.2 ⟨by linarith, by linarith⟩), hreal, sphereCoord_north, hchart] at h
    refine hneg (Real.exp (potential s) * radius s)
      (mul_pos (Real.exp_pos _) (radius_pos hs0 hs1)) ?_
    convert h using 1
    simp
  · have hle : 1 - level ρ ≤ s := not_lt.1 fun h => hlevel ⟨hgt, h⟩
    set z : EuclideanSpace ℝ (Fin 2) := !₂[s - 1, 0]
    have hz : z 0 = s - 1 := rfl
    have hp' : FlatTorus.proj z = FlatTorus.proj !₂[s, 0] := by
      rw [FlatTorus.proj_eq_proj_iff]
      intro i
      fin_cases i
      exacts [⟨1, by simp [z]⟩, ⟨0, by simp [z]⟩]
    have hf : FlatTorus.lift (FlatTorus.proj z) 0 = s := by
      rw [hp', lift_proj_apply]
      exact Int.fract_eq_self.2 ⟨hs0.le, hs1⟩
    have hne : FlatTorus.lift (FlatTorus.proj z) 0 ≠ 0 := hf.symm ▸ hs0.ne'
    have hmem := (S.collapse_mem_iff (Or.inr rfl) mem_of_norm_eq.1).2
      ((mem_preimage_south r (U := ball 0 δ)).2 ⟨hne, by
        rw [mem_ball_zero_iff, norm_chart_neg_collapse hne, hf, inv_lt_comm₀
          (radius_pos hs0 hs1) hδ, lt_radius_iff hs0.le hs1, level_inv hδ]
        linarith⟩)
    have h : w (FlatTorus.proj z) * sphereCoord r (Sum.inl (southPoint 0 ∅ r))
        (S.diffeo (collapse (FlatTorus.proj z))) ∈ Complex.slitPlane :=
      (hpin _ fun h' => hne (range_seam.subset (h' : FlatTorus.proj z ∈ range seam))).2 hmem
    rw [hband (abs_lt.2 ⟨by linarith, by linarith⟩), hreal, sphereCoord_south,
      chart_neg_eq_inv ((S.mem_source_iff _ _).2 (collapse_mem_source _))
        ((S.mem_source_iff _ _).2 (collapse_mem_neg_source.2 hne)),
      hp', hchart] at h
    refine hneg (Real.exp (potential (s - 1)) / radius s)
      (div_pos (Real.exp_pos _) (radius_pos hs0 hs1)) ?_
    convert h using 1
    push_cast
    ring

end FarTopology.PlumbedTorus

end
