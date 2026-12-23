/-
The 3-sphere without two balls, with its boundary spheres glued.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Published5.SphereSum.UnknotBalls
import Canon.Surface.Torus

/-!
# The handle made of two balls of the 3-sphere

Punctured space is the product of the 2-sphere and a line.  Wrapped around the product of the
2-sphere and the circle, so that every ray runs less than twice around its circle, it shows that the
3-sphere with two balls cut out and their boundary spheres glued is this product.

* `Published5.SphereHandle.exists_isGluing`
-/

open Set Metric Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.SphereHandle

/-- The angle that belongs to the points of space at the distance `√u` from the origin: it grows
from `-π` to `3π`. -/
def angle (u : ℝ) : ℝ := 6 * Real.arctan ((2 * u - 1) / √3)

/-- The angle grows strictly. -/
theorem strictMono_angle : StrictMono angle := fun u u' h => by
  have h3 : (0 : ℝ) < √3 := by positivity
  have : (2 * u - 1) / √3 < (2 * u' - 1) / √3 := (div_lt_div_iff_of_pos_right h3).2 (by linarith)
  have := Real.arctan_strictMono this
  show 6 * _ < 6 * _
  linarith

/-- At the origin the angle is `-π`. -/
theorem angle_zero : angle 0 = -Real.pi := by
  rw [angle, show (2 * 0 - 1) / √3 = -(√3)⁻¹ by ring, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  ring

/-- On the unit sphere the angle is `π`. -/
theorem angle_one : angle 1 = Real.pi := by
  rw [angle, show (2 * 1 - 1) / √3 = (√3)⁻¹ by ring, Real.arctan_inv_sqrt_three]
  ring

/-- The angle stays below `3π`. -/
theorem angle_lt (u : ℝ) : angle u < 3 * Real.pi := by
  have := Real.arctan_lt_pi_div_two ((2 * u - 1) / √3)
  show 6 * _ < _
  linarith

/-- The map `u ↦ 1 / (1 - u)` adds a full turn. -/
theorem angle_inv_one_sub {u : ℝ} (h1 : u < 1) :
    angle (1 - u)⁻¹ = angle u + 2 * Real.pi := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hu : 1 - u ≠ 0 := by linarith
  have hx : (2 * u - 1) / √3 * √3 = 2 * u - 1 := div_mul_cancel₀ _ h3.ne'
  have h := Real.arctan_add (x := (2 * u - 1) / √3) (y := √3) (by linarith)
  rw [Real.arctan_sqrt_three, hx] at h
  have e : ((2 * u - 1) / √3 + √3) / (1 - (2 * u - 1)) = (2 * (1 - u)⁻¹ - 1) / √3 := by
    have hu' : 1 - (2 * u - 1) ≠ 0 := by linarith
    field_simp
    rw [pow_two, h3']
    ring
  rw [e] at h
  rw [angle, angle, ← h]
  ring

open Manifold.SphereCone in
/-- Punctured space as the product of the unit sphere and the line. -/
theorem isLocalDiffeomorphAt_polar (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun z => (radial v z, Real.log ‖z‖)) z := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have hne : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun q =>
    smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere q.1)
  refine ⟨{ toFun := fun z => (radial v z, Real.log ‖z‖)
            invFun := fun q => Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))
            source := {z | z ≠ 0}
            target := univ
            map_source' := fun _ _ => mem_univ _
            map_target' := fun q _ => hne q
            left_inv' := fun z hz => ?_
            right_inv' := fun q _ => ?_
            open_source := isOpen_ne
            open_target := isOpen_univ
            contMDiffOn_toFun := (contMDiffOn_radial (n := 2) v).prodMk fun z hz => ?_
            contMDiffOn_invFun := ?_ }, hz, fun _ _ => rfl⟩
  · rw [Real.exp_log (norm_pos_iff.2 hz), norm_smul_radial v hz]
  · refine Prod.ext (radial_smul v (Real.exp_pos _) q.1) ?_
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_exp]
  · exact ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z
      (contDiffAt_norm ℝ hz)).contMDiffAt.contMDiffWithinAt
  · refine ContMDiff.contMDiffOn ?_
    exact (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst)

/-- The angle as a function of the logarithm of the distance. -/
theorem isLocalDiffeomorph_angle_exp :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s => angle (Real.exp s ^ 2) := fun s => by
  have hc : ContDiff ℝ ∞ fun s => angle (Real.exp s ^ 2) := by
    unfold angle
    exact contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))
  obtain ⟨c, hc0, hd⟩ : ∃ c ≠ 0, HasDerivAt (fun s => angle (Real.exp s ^ 2)) c s := by
    have h1 := ((((Real.hasDerivAt_exp s).pow 2).const_mul 2).sub_const 1).div_const √3
    exact ⟨_, by positivity, h1.arctan.const_mul 6⟩
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Filter.Eventually.of_forall fun y => hc.contDiffAt) hd.hasFDerivAt
    ⟨fun a b h => mul_right_cancel₀ hc0 h, fun b => ⟨b / c, div_mul_cancel₀ b hc0⟩⟩

/-- A point of the unit sphere. -/
def pole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Punctured space wrapped around the product of the 2-sphere and the circle: the rays go to the
circles, and every ray runs less than twice around its circle. -/
def wrap (z : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (Manifold.SphereCone.radial pole z, Circle.exp (angle (‖z‖ ^ 2)))

/-- Off the origin, wrapping is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_wrap {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ wrap z := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun s => Circle.exp (angle (Real.exp s ^ 2))) (Real.log ‖z‖) :=
    IsLocalDiffeomorphAt.comp (𝓡 1) Circle (isLocalDiffeomorph_angle_exp (Real.log ‖z‖))
      (Manifold.isLocalDiffeomorph_circleExp _)
  have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (id : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)
      (Manifold.SphereCone.radial pole z) :=
    (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).isLocalDiffeomorph _
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp ((𝓡 2).prod (𝓡 1)) _ (isLocalDiffeomorphAt_polar pole hz)
      (h2.prodMap h1)) ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  refine Prod.ext rfl ?_
  show Circle.exp (angle (Real.exp (Real.log ‖y‖) ^ 2)) = _
  rw [Real.exp_log (norm_pos_iff.2 hy)]
  rfl

/-- Space shrunk onto its open unit ball. -/
def shrink (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  OpenPartialHomeomorph.univUnitBall x

/-- The point `x` is shrunk to `x / √(1 + ‖x‖²)`. -/
theorem shrink_apply (x : EuclideanSpace ℝ (Fin 3)) : shrink x = (√(1 + ‖x‖ ^ 2))⁻¹ • x :=
  OpenPartialHomeomorph.univUnitBall_apply x

/-- Shrinking is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrink : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ shrink := fun _ =>
  ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
     open_source := OpenPartialHomeomorph.univUnitBall.open_source
     open_target := OpenPartialHomeomorph.univUnitBall.open_target
     contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
     contMDiffOn_invFun :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }, trivial, fun _ _ => rfl⟩

/-- Shrinking is injective. -/
theorem injective_shrink : Injective shrink := fun x y h =>
  OpenPartialHomeomorph.univUnitBall.injOn (mem_univ x) (mem_univ y) h

/-- The square of the norm of a shrunk point. -/
theorem norm_shrink_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖shrink x‖ ^ 2 = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  have h : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
  rw [shrink_apply, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h]
  ring

/-- Every point of the open unit ball is a shrunk point. -/
theorem exists_shrink_eq {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ < 1) : ∃ x, shrink x = z :=
  ⟨OpenPartialHomeomorph.univUnitBall.symm z,
    OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hz)⟩

/-- Only the origin is shrunk to the origin. -/
theorem shrink_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) : shrink x ≠ 0 := by
  rw [shrink_apply]
  exact smul_ne_zero (by positivity) hx

/-- The origin stays where it is. -/
theorem shrink_zero : shrink 0 = 0 := by
  rw [shrink_apply, smul_zero]

/-- Shrinking preserves the orientation. -/
theorem preserves_shrink :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) shrink := by
  have h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      shrink 0 := by
    have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (√(1 + ‖x‖ ^ 2))⁻¹)
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 :=
      ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity).inv
        fun x => by positivity).differentiable (n := ∞) (by simp) 0).hasFDerivAt
    have hd : HasFDerivAt shrink (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
      rw [funext shrink_apply]
      refine (hc.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3)))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp
    have hi := Manifold.Orientation.preservesAt_iff_carriesOrientation.1
      ((Manifold.Orientation.euclidean 3).preservesAt_id (0 : EuclideanSpace ℝ (Fin 3)))
    refine Manifold.Orientation.preservesAt_iff_carriesOrientation.2 ?_
    rw [mfderiv_eq_fderiv, hd.fderiv, show shrink 0 = id 0 from shrink_zero]
    rwa [mfderiv_id] at hi
  exact fun x => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => isLocalDiffeomorph_shrink x) (mem_univ _) (mem_univ x)

/-- The inversion in the unit sphere as a multiple of the identity. -/
theorem inversion_eq (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.inversion 0 1 x = (1 / ‖x‖) ^ 2 • x := by
  simp [EuclideanGeometry.inversion]

open Manifold.SphereCone in
/-- The points of a ray have the same direction. -/
theorem radial_smul_of_ne {c : ℝ} (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    radial pole (c • x) = radial pole x := by
  conv_lhs => rw [← norm_smul_radial pole hx, smul_smul]
  exact radial_smul pole (by positivity) _

/-- The inversion keeps the directions. -/
theorem radial_inversion {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Manifold.SphereCone.radial pole (EuclideanGeometry.inversion 0 1 x) =
      Manifold.SphereCone.radial pole x := by
  have := norm_pos_iff.2 hx
  rw [inversion_eq, radial_smul_of_ne (by positivity) hx]

/-- Shrinking keeps the directions. -/
theorem radial_shrink {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Manifold.SphereCone.radial pole (shrink x) = Manifold.SphereCone.radial pole x := by
  rw [shrink_apply, radial_smul_of_ne (by positivity) hx]

/-- The inversion takes no other point to the origin. -/
theorem inversion_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    EuclideanGeometry.inversion 0 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hx

/-- The square of the norm of a point that is inverted and then shrunk. -/
theorem norm_shrink_inversion_sq {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    ‖shrink (EuclideanGeometry.inversion 0 1 a)‖ ^ 2 = 1 / (‖a‖ ^ 2 + 1) := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [norm_shrink_sq, inversion_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- A point that is first shrunk and then inverted has the square norm `1 / (1 - u)`, where `u` is
the square norm of the point that is first inverted and then shrunk. -/
theorem norm_inversion_shrink_sq {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    ‖EuclideanGeometry.inversion 0 1 (shrink a)‖ ^ 2 =
      (1 - ‖shrink (EuclideanGeometry.inversion 0 1 a)‖ ^ 2)⁻¹ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hs : 0 < ‖shrink a‖ := norm_pos_iff.2 (shrink_ne_zero ha)
  have e : ‖EuclideanGeometry.inversion 0 1 (shrink a)‖ ^ 2 = (‖shrink a‖ ^ 2)⁻¹ := by
    rw [inversion_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [e, norm_shrink_sq a, norm_shrink_inversion_sq ha]
  field_simp
  ring

/-- A shrunk point lies in the open unit ball. -/
theorem norm_shrink_lt (x : EuclideanSpace ℝ (Fin 3)) : ‖shrink x‖ ^ 2 < 1 := by
  rw [norm_shrink_sq, div_lt_one (by positivity)]
  linarith

/-- A point of the first ball and the inverse point of the second are wrapped to the same point. -/
theorem wrap_inversion {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    wrap (EuclideanGeometry.inversion 0 1 (shrink a)) =
      wrap (shrink (EuclideanGeometry.inversion 0 1 a)) := by
  refine Prod.ext ?_ ?_
  · show Manifold.SphereCone.radial pole _ = Manifold.SphereCone.radial pole _
    rw [radial_inversion (shrink_ne_zero ha), radial_shrink ha,
      radial_shrink (inversion_ne_zero ha),
      radial_inversion ha]
  · show Circle.exp _ = Circle.exp _
    rw [norm_inversion_shrink_sq ha, angle_inv_one_sub (norm_shrink_lt _), Circle.exp_add,
      Circle.exp_two_pi, mul_one]

open Manifold.SphereCone in
/-- A point is determined by its direction and its norm. -/
theorem eq_of_radial_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : radial pole x = radial pole y) (h' : ‖x‖ ^ 2 = ‖y‖ ^ 2) : x = y := by
  rw [← norm_smul_radial pole hx, ← norm_smul_radial pole hy, h,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h']

/-- If a point is a full turn further on the same circle, the two points are inversions of the two
balls. -/
theorem exists_of_angle_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Manifold.SphereCone.radial pole x = Manifold.SphereCone.radial pole y)
    (h' : angle (‖x‖ ^ 2) = angle (‖y‖ ^ 2) + 2 * Real.pi) :
    ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧ x = EuclideanGeometry.inversion 0 1 (shrink a) ∧
      y = shrink (EuclideanGeometry.inversion 0 1 a) := by
  have h1 : ‖y‖ ^ 2 < 1 := strictMono_angle.lt_iff_lt.1 (by
    rw [angle_one]
    linarith [angle_lt (‖x‖ ^ 2)])
  obtain ⟨b, rfl⟩ := exists_shrink_eq (z := y) (by
    rw [sq_lt_one_iff_abs_lt_one, abs_norm] at h1
    exact h1)
  have hb : b ≠ 0 := by
    rintro rfl
    exact hy shrink_zero
  have hinv : EuclideanGeometry.inversion 0 1 (EuclideanGeometry.inversion 0 1 b) = b :=
    EuclideanGeometry.inversion_inversion _ one_ne_zero _
  refine ⟨_, inversion_ne_zero hb, eq_of_radial_eq hx
    (inversion_ne_zero (shrink_ne_zero (inversion_ne_zero hb))) ?_ ?_, by rw [hinv]⟩
  · rw [h, radial_inversion (shrink_ne_zero (inversion_ne_zero hb)),
      radial_shrink (inversion_ne_zero hb), radial_inversion hb, radial_shrink hb]
  · rw [norm_inversion_shrink_sq (inversion_ne_zero hb), hinv]
    exact strictMono_angle.injective (h'.trans (angle_inv_one_sub h1).symm)

/-- Two points of punctured space are wrapped to the same point only if they are equal or are the
inversions of two points of the balls. -/
theorem wrap_eq_iff {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : y ≠ 0) :
    wrap x = wrap y ↔ x = y ∨ ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧
      (x = EuclideanGeometry.inversion 0 1 (shrink a) ∧
          y = shrink (EuclideanGeometry.inversion 0 1 a) ∨
        y = EuclideanGeometry.inversion 0 1 (shrink a) ∧
          x = shrink (EuclideanGeometry.inversion 0 1 a)) := by
  constructor
  · intro h
    have h1 : Manifold.SphereCone.radial pole x = Manifold.SphereCone.radial pole y :=
      congrArg Prod.fst h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    have hb : ∀ {x : EuclideanSpace ℝ (Fin 3)}, x ≠ 0 →
        -Real.pi < angle (‖x‖ ^ 2) ∧ angle (‖x‖ ^ 2) < 3 * Real.pi := fun {x} hx => by
      have := norm_pos_iff.2 hx
      exact ⟨angle_zero ▸ strictMono_angle (by positivity), angle_lt _⟩
    have hpi := Real.pi_pos
    have hm1 : (m : ℝ) < 2 := by nlinarith [hb hx, hb hy]
    have hm2 : (-2 : ℝ) < m := by nlinarith [hb hx, hb hy]
    have hm1' : m < 2 := by exact_mod_cast hm1
    have hm2' : -2 < m := by exact_mod_cast hm2
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · obtain ⟨a, ha, h2, h3⟩ := exists_of_angle_eq hy hx h1.symm (by push_cast at hm; linarith)
      exact Or.inr ⟨a, ha, Or.inr ⟨h2, h3⟩⟩
    · refine Or.inl (eq_of_radial_eq hx hy h1 (strictMono_angle.injective ?_))
      simpa using hm
    · obtain ⟨a, ha, h2, h3⟩ := exists_of_angle_eq hx hy h1 (by push_cast at hm; linarith)
      exact Or.inr ⟨a, ha, Or.inl ⟨h2, h3⟩⟩
  · rintro (rfl | ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact wrap_inversion ha
    · exact (wrap_inversion ha).symm

/-- Wrapping reaches every point of the product. -/
theorem exists_wrap_eq (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    ∃ x ≠ 0, wrap x = q := by
  have hc : Continuous angle := by
    unfold angle
    exact continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))
  obtain ⟨u, hu, hq⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show Complex.arg (q.2 : ℂ) ∈ Icc (angle 0) (angle 1) by
      rw [angle_zero, angle_one]
      exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h => by
    rw [← h, angle_zero] at hq
    exact (Complex.neg_pi_lt_arg (q.2 : ℂ)).ne hq
  have hs : 0 < √u := Real.sqrt_pos.2 hu0
  refine ⟨√u • (q.1 : EuclideanSpace ℝ (Fin 3)),
    smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere q.1),
    Prod.ext (Manifold.SphereCone.radial_smul pole hs q.1) ?_⟩
  show Circle.exp (angle _) = q.2
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs.le, Real.sq_sqrt hu0.le, hq,
    Circle.exp_arg]

open UnknotBalls IsSphereSum

/-- The 3-sphere without two points, wrapped around the product of the 2-sphere and the circle. -/
def handleMap (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  wrap (invFun (chart true) p)

/-- In the second chart of the sphere, `handleMap` is the wrapping. -/
theorem handleMap_chart (x : EuclideanSpace ℝ (Fin 3)) : handleMap (chart true x) = wrap x :=
  congrArg wrap (leftInverse_invFun (injective_chart true) x)

/-- The 3-sphere without two balls, with the two boundary spheres glued, is the product of the
2-sphere and the circle, with one of its orientations. -/
theorem exists_isGluing : ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
    IsSelfSum.IsGluing (Manifold.sphereOrientation 3) o (chart false ∘ shrink) (chart true ∘ shrink)
      handleMap := by
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        (Manifold.Orientation.euclidean 3).PreservesAt o wrap x := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3)
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (n := ∞) (by simp)
      (isConnected_compl_singleton_of_one_lt_rank (by
        rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) (0 : EuclideanSpace ℝ (Fin 3))).isPreconnected
      (fun x hx => isLocalDiffeomorphAt_wrap hx) with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  have hball : ∀ {o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {i : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}, IsBall o' i →
      IsBall o' (i ∘ shrink) := fun h =>
    ⟨fun x => (isLocalDiffeomorph_shrink x).comp _ _ (h.1 _), h.2.1.comp injective_shrink, fun x =>
      (h.2.2 _).comp (preserves_shrink x) ((h.1 _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_shrink x).mdifferentiableAt (by simp))⟩
  have hc : ∀ p ∈ ({(chart false ∘ shrink) 0, (chart true ∘ shrink) 0}ᶜ : Set _),
      ∃ x ≠ 0, chart true x = p := by
    intro p hp
    rw [comp_apply, comp_apply, shrink_zero, mem_compl_iff, mem_insert_iff, not_or] at hp
    obtain ⟨x, rfl⟩ := (range_chart true).superset hp.1
    exact ⟨x, fun h => hp.2 (by rw [h]; rfl), rfl⟩
  have hloc : ∀ x ≠ 0, IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ handleMap (chart true x) :=
    fun x hx => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (isLocalDiffeomorph_chart true x)
      (isLocalDiffeomorphAt_wrap hx) (Filter.Eventually.of_forall handleMap_chart)
  refine ⟨o, hball ⟨isLocalDiffeomorph_chart false, injective_chart false, preserves_chart false⟩,
    hball ⟨isLocalDiffeomorph_chart true, injective_chart true, preserves_chart true⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_iff_forall_ne]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    by_cases ha : a = 0
    · rw [comp_apply, ha, shrink_zero] at h
      exact (range_chart true).subset ⟨shrink b, h.symm⟩ rfl
    · rw [comp_apply, comp_apply, chart_eq_chart_not_inversion false (shrink_ne_zero ha)] at h
      have h1 := norm_inversion_shrink_sq ha
      rw [injective_chart true h] at h1
      have h2 := norm_shrink_lt b
      have h3 : 0 < ‖shrink (EuclideanGeometry.inversion 0 1 a)‖ := norm_pos_iff.2
        (shrink_ne_zero (inversion_ne_zero ha))
      have h4 := (one_lt_inv₀ (sub_pos.2 (norm_shrink_lt (EuclideanGeometry.inversion 0 1 a)))).2
        (sub_lt_self 1 (by positivity))
      linarith
  · rintro ⟨p, hp⟩
    obtain ⟨x, hx, rfl⟩ := hc p hp
    exact hloc x hx
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := hc p hp
    exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_chart true x)
      (by rw [show handleMap ∘ chart true = wrap from funext handleMap_chart]; exact ho x hx)
      ((hloc x hx).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_chart true x).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, hx, rfl⟩ := exists_wrap_eq q
    refine ⟨chart true x, ?_, handleMap_chart x⟩
    rw [comp_apply, comp_apply, shrink_zero]
    rintro (h | h)
    · exact (range_chart true).subset (mem_range_self x) h
    · exact hx (injective_chart true h)
  · intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := hc p hp
    obtain ⟨y, hy, rfl⟩ := hc q hq
    have key : ∀ {a : EuclideanSpace ℝ (Fin 3)}, a ≠ 0 → ∀ x,
        chart true x = (chart false ∘ shrink) a ↔
          x = EuclideanGeometry.inversion 0 1 (shrink a) := fun ha x => by
      rw [comp_apply, chart_eq_chart_not_inversion false (shrink_ne_zero ha)]
      exact (injective_chart true).eq_iff
    rw [handleMap_chart, handleMap_chart, wrap_eq_iff hx hy, (injective_chart true).eq_iff]
    refine or_congr_right (exists_congr fun a => and_congr_right fun ha => ?_)
    rw [key ha, key ha]
    exact or_congr (and_congr_right' (injective_chart true).eq_iff.symm)
      (and_congr_right' (injective_chart true).eq_iff.symm)

end Published5.SphereHandle
