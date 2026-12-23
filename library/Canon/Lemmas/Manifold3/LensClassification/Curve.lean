/-
A smooth knot in the three-sphere from a diffeomorphism of lens spaces.
-/
import Canon.Lemmas.Manifold3.LensClassification.CircleComplement
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold.SphereCone
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A knot from a diffeomorphism of lens spaces

An equivariant diffeomorphism of the sphere carries a circle `w u ^ (-m) = a` to a curve.  For
suitable `a` it misses the circle `z = 0` and a given point, and its image under the map
`(z, w) ↦ (‖z‖ u ^ p, w u ^ (-m'))`, `u = z / ‖z‖`, which is constant on the orbits of the second
group, is a regular closed curve.

## Main definitions and results

* `Manifold3.LensClassification.sphereFold`: the map `(z, w) ↦ (‖z‖ u ^ p, w u ^ (-m'))`.
* `Manifold3.LensClassification.levelPoint`: the parametrised circle `w u ^ (-m) = a`.
* `Manifold3.LensClassification.exists_smooth_curve`: the curve.
-/

open Metric Set Topology Filter
open scoped Manifold ContDiff

namespace Manifold3.LensClassification

open ComplexSphere

attribute [local instance] ComplexSphere.fact_finrank_real

/-- The map `(z, w) ↦ (‖z‖ u ^ p, w u ^ (-m))`, `u = z / ‖z‖`, of `ℂ²`. -/
noncomputable def sphereFold (p : ℕ) (m : ℤ) (x : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(‖x 0‖ : ℂ) * (x 0 / (‖x 0‖ : ℂ)) ^ p, x 1 * (x 0 / (‖x 0‖ : ℂ)) ^ (-m)]

/-- A smooth map to `ℂ²` from its two coordinates. -/
theorem contDiffAt_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => WithLp.toLp 2 ![f y, g y] : E → EuclideanSpace ℂ (Fin 2)) x := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.2 fun i => ?_)
  fin_cases i <;> assumption

/-- A coordinate of `ℂ²` is smooth over the reals. -/
theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ (Fin 2) => x i :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff

/-- The phase of the first coordinate is smooth off `z = 0`. -/
theorem contDiffAt_phase {x : EuclideanSpace ℂ (Fin 2)} (hx : x 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℂ (Fin 2) => y 0 / (‖y 0‖ : ℂ)) x :=
  (contDiff_coord 0).contDiffAt.mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiff_coord 0).contDiffAt.norm ℝ hx)).inv (by simpa using hx))

/-- The folding map is smooth off `z = 0`. -/
theorem contDiffAt_sphereFold (p : ℕ) (m : ℤ) {x : EuclideanSpace ℂ (Fin 2)} (hx : x 0 ≠ 0) :
    ContDiffAt ℝ ∞ (sphereFold p m) x := by
  have hu := contDiffAt_phase hx
  have h0 : x 0 / (‖x 0‖ : ℂ) ≠ 0 := div_ne_zero hx (by simpa using hx)
  refine contDiffAt_toLp ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiff_coord 0).contDiffAt.norm ℝ hx)).mul (hu.pow p))
    ((contDiff_coord 1).contDiffAt.mul ?_)
  rcases (-m).eq_nat_or_neg with ⟨j, hj | hj⟩ <;> rw [hj]
  · simpa using hu.pow j
  · simp only [zpow_neg, zpow_natCast]
    exact (hu.pow j).inv (pow_ne_zero j h0)

/-- Near a point off `z = 0` the folding map has a differentiable left inverse. -/
theorem exists_leftInverse_sphereFold {p : ℕ} (hp : 0 < p) (m : ℤ)
    {x₀ : EuclideanSpace ℂ (Fin 2)} (hx : x₀ 0 ≠ 0) :
    ∃ R : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      DifferentiableAt ℝ R (sphereFold p m x₀) ∧ ∀ᶠ x in 𝓝 x₀, R (sphereFold p m x) = x := by
  set φ : EuclideanSpace ℂ (Fin 2) → ℂ := fun y => y 0 / (‖y 0‖ : ℂ) with hφ
  have hunit : ∀ y, y 0 ≠ 0 → ‖φ y‖ = 1 := fun y hy => by simp [φ, hy]
  have hne : ∀ y, y 0 ≠ 0 → φ y ≠ 0 := fun y hy => norm_ne_zero_iff.1 (by rw [hunit y hy]; simp)
  set u₀ := φ x₀ with hu₀
  let V : EuclideanSpace ℂ (Fin 2) → ℂ := fun y => u₀ * Complex.exp (Complex.log (φ y / u₀ ^ p) / p)
  let R : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun y =>
    WithLp.toLp 2 ![(‖y 0‖ : ℂ) * V y, y 1 * V y ^ m]
  have hfold : ∀ x : EuclideanSpace ℂ (Fin 2), x 0 ≠ 0 →
      ‖sphereFold p m x 0‖ = ‖x 0‖ ∧ φ (sphereFold p m x) = φ x ^ p := fun x hx => by
    have h : ‖sphereFold p m x 0‖ = ‖x 0‖ := by
      show ‖(‖x 0‖ : ℂ) * φ x ^ p‖ = _
      rw [norm_mul, norm_pow, hunit x hx, one_pow, mul_one, Complex.norm_real, norm_norm]
    refine ⟨h, ?_⟩
    show (‖x 0‖ : ℂ) * φ x ^ p / (‖sphereFold p m x 0‖ : ℂ) = _
    rw [h, mul_div_cancel_left₀ _ (by simpa using hx)]
  have hy : sphereFold p m x₀ 0 ≠ 0 := norm_ne_zero_iff.1 (by
    rw [(hfold x₀ hx).1]; exact norm_ne_zero_iff.2 hx)
  have hV : ContDiffAt ℝ ∞ V (sphereFold p m x₀) := by
    refine contDiffAt_const.mul (ContDiffAt.cexp ((ContDiffAt.div_const ?_ _)))
    refine ((Complex.contDiffAt_log ?_).restrict_scalars ℝ).comp _
      ((contDiffAt_phase hy).div_const _)
    show φ (sphereFold p m x₀) / u₀ ^ p ∈ Complex.slitPlane
    rw [(hfold x₀ hx).2, div_self (pow_ne_zero _ (hne x₀ hx))]
    exact Complex.one_mem_slitPlane
  refine ⟨R, (contDiffAt_toLp (f := fun y => (‖y 0‖ : ℂ) * V y) (g := fun y => y 1 * V y ^ m)
    ?_ ?_).differentiableAt (by simp), ?_⟩
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiff_coord 0).contDiffAt.norm ℝ hy)).mul hV
  · refine (contDiff_coord 1).contDiffAt.mul ?_
    rcases m.eq_nat_or_neg with ⟨j, rfl | rfl⟩
    · simpa using hV.pow j
    · simp only [zpow_neg, zpow_natCast]
      exact (hV.pow j).inv (pow_ne_zero j (mul_ne_zero (hne x₀ hx) (Complex.exp_ne_zero _)))
  · have hc : ContinuousAt (fun x => (p : ℂ) * Complex.log (φ x / u₀)) x₀ := by
      refine continuousAt_const.mul (ContinuousAt.clog ((contDiffAt_phase hx).continuousAt.div_const _) ?_)
      rw [div_self (hne x₀ hx)]
      exact Complex.one_mem_slitPlane
    have him : ∀ᶠ x in 𝓝 x₀, |((p : ℂ) * Complex.log (φ x / u₀)).im| < Real.pi := by
      refine ((Complex.continuous_im.continuousAt.comp hc).abs).eventually_lt_const ?_
      simp [hu₀, div_self (hne x₀ hx), Real.pi_pos]
    filter_upwards [him, (contDiff_coord 0).continuous.continuousAt.eventually_ne hx] with x h1 hx'
    have hw : φ x / u₀ ≠ 0 := div_ne_zero (hne x hx') (hne x₀ hx)
    have hlog : Complex.log ((φ x / u₀) ^ p) = p * Complex.log (φ x / u₀) := by
      conv_lhs => rw [← Complex.exp_log hw, ← Complex.exp_nat_mul]
      exact Complex.log_exp (neg_lt_of_abs_lt h1) (le_of_lt (lt_of_abs_lt h1))
    have hVx : V (sphereFold p m x) = φ x := by
      simp only [V]
      rw [(hfold x hx').2, ← div_pow, hlog, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne'),
        Complex.exp_log hw, mul_div_cancel₀ _ (hne x₀ hx)]
    ext i
    fin_cases i
    · show (‖sphereFold p m x 0‖ : ℂ) * V (sphereFold p m x) = x 0
      rw [(hfold x hx').1, hVx]
      exact mul_div_cancel₀ _ (by simpa using hx')
    · show x 1 * φ x ^ (-m) * V (sphereFold p m x) ^ m = x 1
      rw [hVx, mul_assoc, ← zpow_add₀ (hne x hx'), neg_add_cancel, zpow_zero, mul_one]

/-- The folding map is unchanged along the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)`, `ζ ^ p = 1`. -/
theorem sphereFold_rot {p : ℕ} {ζ : Circle} (hζ : ζ ^ p = 1) (m k : ℤ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphereFold p m (rot (ζ ^ k) (ζ ^ (m * k)) x : EuclideanSpace ℂ (Fin 2)) =
      sphereFold p m x := by
  have hp : ((ζ ^ k : Circle) : ℂ) ^ p = 1 := by
    rw [← Circle.coe_pow, ← zpow_natCast (ζ ^ k), zpow_comm, zpow_natCast, hζ, one_zpow,
      Circle.coe_one]
  ext i
  fin_cases i
  · show (‖((ζ ^ k : Circle) : ℂ) * _‖ : ℂ) * _ = _
    simp only [rot_zero, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, mul_pow, hp]
    rfl
  · show ((ζ ^ (m * k) : Circle) : ℂ) * _ * _ = _
    simp only [rot_zero, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, mul_zpow]
    rw [← Circle.coe_zpow, ← zpow_mul, mul_neg, mul_comm k m, zpow_neg, Circle.coe_inv]
    have := Circle.coe_ne_zero (ζ ^ (m * k))
    show _ = (x : EuclideanSpace ℂ (Fin 2)) 1 * _
    field_simp
    exact mul_comm _ _

/-- The point of angle `t` of the circle `w u ^ (-m) = a`. -/
noncomputable def levelPoint (m : ℕ) (a : ℂ) (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(√(1 - ‖a‖ ^ 2) : ℝ) * (Circle.exp t : ℂ), a * (Circle.exp t : ℂ) ^ m]

/-- The point of angle `t` lies on the sphere. -/
theorem norm_levelPoint (m : ℕ) {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) : ‖levelPoint m a t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  show ‖((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) * (Circle.exp t : ℂ)‖ ^ 2 +
    ‖a * (Circle.exp t : ℂ) ^ m‖ ^ 2 = 1
  rw [norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le)), sub_add_cancel]

/-- For a smooth curve and a point some circle `w u ^ (-m) = a`, `‖a‖ < 1`, misses both. -/
theorem exists_levelCircle_disjoint (m : ℕ) {g : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hg : ContDiff ℝ ∞ g) (x₁ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ x₁ ∉ levelCircle m a ∧
      ∀ t, ∀ x ∈ levelCircle m a, g t ≠ (x : EuclideanSpace ℂ (Fin 2)) := by
  let U : EuclideanSpace ℂ (Fin 2) → ℂ := fun y => y 1 * (starRingEnd ℂ) (y 0) ^ m
  let r : ℝ → ℝ := fun s => s * √(1 - s ^ 2) ^ m
  have hU : ∀ a : ℂ, ∀ x ∈ levelCircle (m : ℤ) a,
      U x = a * (√(1 - ‖a‖ ^ 2) : ℝ) ^ m := by
    rintro a x ⟨u, h0, h1⟩
    simp only [U, h0, h1, map_mul, Complex.conj_ofReal, zpow_natCast, Circle.coe_pow,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_pow, inv_pow]
    have := pow_ne_zero m (Circle.coe_ne_zero u)
    field_simp
  have hUg : ContDiff ℝ 1 (U ∘ g) := by
    refine ContDiff.of_le ?_ (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    exact (((contDiff_coord 1).mul ((Complex.conjCLE.contDiff.comp (contDiff_coord 0)).pow m))).comp
      hg
  have hdense : Dense ((range (U ∘ g))ᶜ \ {U x₁}) :=
    (hUg.dense_compl_range_of_finrank_lt_finrank (by simp)).sdiff_singleton _
  have hrpos : 0 < r (1 / 2) := by
    have : (0 : ℝ) < √(1 - (1 / 2) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    positivity
  obtain ⟨c, hc, hcS⟩ := hdense.exists_mem_open isOpen_ball ⟨0, mem_ball_self (α := ℂ) hrpos⟩
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (f := r) (by fun_prop) (show ‖c‖ ∈ Icc (r 0) (r (1 / 2)) from
      ⟨by simp [r], (mem_ball_zero_iff.1 hcS).le⟩)
  let a : ℂ := (s : ℂ) * Complex.exp (Complex.arg c * Complex.I)
  have ha : ‖a‖ = s := by simp [a, Complex.norm_exp, abs_of_nonneg hs.1]
  have hac : a * (√(1 - ‖a‖ ^ 2) : ℝ) ^ m = c := by
    rw [ha]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I c, ← hsc]
    simp only [r, a]
    push_cast
    ring
  refine ⟨a, by linarith [hs.2], fun h => hc.2 ?_, fun t x hx h => hc.1 ⟨t, ?_⟩⟩
  · rw [mem_singleton_iff, hU a x₁ h, hac]
  · rw [Function.comp_apply, h, hU a x hx, hac]

/-- **The knot.** An equivariant diffeomorphism of the sphere carries some circle
`w u ^ (-m) = a` off the circle `z = 0` and off a given point, and the folded image is a regular
closed curve. -/
theorem exists_smooth_curve {p : ℕ} (hp : 0 < p) (m : ℕ) (m' k : ℤ) {ζ : Circle}
    (hζ : ζ = Circle.exp (2 * Real.pi / p))
    (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hH : ContMDiff (𝓡 3) (𝓡 3) ∞ H) (hH' : ContMDiff (𝓡 3) (𝓡 3) ∞ H.symm)
    (hrot : ∀ x, H (rot ζ (ζ ^ (m : ℤ)) x) = rot (ζ ^ k) (ζ ^ (m' * k)) (H x))
    (x₁ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ (a : ℂ) (c : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      ‖a‖ < 1 ∧ x₁ ∉ levelCircle m a ∧ Continuous c ∧
      (∀ t, (c t : EuclideanSpace ℂ (Fin 2)) = levelPoint m a (2 * Real.pi / p * t)) ∧
      range c = levelCircle (m : ℤ) a ∧
      (∀ t, c (t + 1) = rot ζ (ζ ^ (m : ℤ)) (c t)) ∧
      (∀ x ∈ levelCircle (m : ℤ) a, (H x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0) ∧
      ContDiff ℝ ∞ (fun t => sphereFold p m' (H (c t))) ∧
      (∀ t, deriv (fun t => sphereFold p m' (H (c t))) t ≠ 0) ∧
      Function.Periodic (fun t => sphereFold p m' (H (c t) : EuclideanSpace ℂ (Fin 2))) 1 := by
  have hExt : ∀ G : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ContMDiff (𝓡 3) (𝓡 3) ∞ G → ∀ y, y ≠ 0 →
      ContDiffAt ℝ ∞ (fun y => (G (Manifold.SphereCone.radial samplePoint y) :
        EuclideanSpace ℂ (Fin 2))) y := fun G hG y hy => by
    refine ContMDiffAt.contDiffAt ?_
    exact (contMDiff_coe_sphere.contMDiffAt.comp _ hG.contMDiffAt).comp y
      ((Manifold.SphereCone.contMDiffOn_radial samplePoint).contMDiffAt (isOpen_ne.mem_nhds hy))
  have hne : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (x : EuclideanSpace ℂ (Fin 2)) ≠ 0 := ne_zero_of_mem_unit_sphere
  -- the preimage of the circle `z = 0`
  let A : ℝ → EuclideanSpace ℂ (Fin 2) := fun t => WithLp.toLp 2 ![0, (Circle.exp t : ℂ)]
  have hexp : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp t : ℂ) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hAn : ∀ t, ‖A t‖ = 1 := fun t => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [A]
  have hA : ContDiff ℝ ∞ fun t =>
      (H.symm (Manifold.SphereCone.radial samplePoint (A t)) : EuclideanSpace ℂ (Fin 2)) :=
    contDiff_iff_contDiffAt.2 fun t => (hExt _ hH' _ (norm_ne_zero_iff.1 (by simp [hAn]))).comp t
      (contDiffAt_toLp contDiffAt_const hexp.contDiffAt)
  obtain ⟨a, ha, hx₁, hdisj⟩ := exists_levelCircle_disjoint m hA x₁
  have hmiss : ∀ x ∈ levelCircle (m : ℤ) a, (H x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := by
    intro x hx h0
    have hn : ‖(H x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 := by
      have h := norm_sq_add (H x)
      rw [h0, norm_zero] at h
      nlinarith [norm_nonneg ((H x : EuclideanSpace ℂ (Fin 2)) 1)]
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
    refine hdisj t x hx (congrArg Subtype.val ?_)
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [Manifold.SphereCone.coe_radial _ (norm_ne_zero_iff.1 (by simp [hAn]) : A t ≠ 0), hAn,
      inv_one, one_smul]
    ext i
    fin_cases i
    · exact h0.symm
    · exact congrArg Subtype.val ht
  let c : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun t =>
    ⟨levelPoint m a (2 * Real.pi / p * t), mem_sphere_zero_iff_norm.2 (norm_levelPoint m ha _)⟩
  have hcd : ContDiff ℝ ∞ fun t => (c t : EuclideanSpace ℂ (Fin 2)) := by
    have hlin : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi / p * t := contDiff_const.mul contDiff_id
    exact contDiff_iff_contDiffAt.2 fun t => contDiffAt_toLp
      (contDiffAt_const.mul (hexp.comp hlin).contDiffAt)
      (contDiffAt_const.mul ((hexp.comp hlin).contDiffAt.pow m))
  have hcont : Continuous c := hcd.continuous.subtype_mk _
  have hrange : range c = levelCircle (m : ℤ) a := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨Circle.exp (2 * Real.pi / p * t), rfl,
      by rw [zpow_natCast, Circle.coe_pow]; rfl⟩) ?_
    rintro x ⟨u, h0, h1⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hs : 2 * Real.pi / p * (s / (2 * Real.pi / p)) = s := mul_div_cancel₀ s (by positivity)
    refine ⟨s / (2 * Real.pi / p), ext ?_ ?_⟩
    · show ((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) * (Circle.exp _ : ℂ) = _
      rw [hs, h0]
    · show a * (Circle.exp _ : ℂ) ^ m = _
      rw [hs, h1, zpow_natCast, Circle.coe_pow]
  have hc1 : ∀ t, c (t + 1) = rot ζ (ζ ^ (m : ℤ)) (c t) := by
    intro t
    have he : Circle.exp (2 * Real.pi / p * (t + 1)) =
        ζ * Circle.exp (2 * Real.pi / p * t) := by
      rw [hζ, ← Circle.exp_add]; ring_nf
    refine ext ?_ ?_
    · show ((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) * (Circle.exp _ : ℂ) =
        (ζ : ℂ) * (((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) * (Circle.exp _ : ℂ))
      rw [he, Circle.coe_mul]; ring
    · show a * (Circle.exp _ : ℂ) ^ m =
        ((ζ ^ (m : ℤ) : Circle) : ℂ) * (a * (Circle.exp _ : ℂ) ^ m)
      rw [he, Circle.coe_mul, zpow_natCast, Circle.coe_pow]; ring
  -- the derivative of the curve on the sphere
  have hc0 : ∀ t, deriv (fun t => (c t : EuclideanSpace ℂ (Fin 2))) t ≠ 0 := by
    intro t h
    have hd : HasDerivAt (fun t => (c t : EuclideanSpace ℂ (Fin 2)) 0)
        (((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) * ((Circle.exp (2 * Real.pi / p * t) : ℂ) *
          ((2 * Real.pi / p : ℝ) * Complex.I))) t := by
      show HasDerivAt (fun t : ℝ => ((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) *
        (Circle.exp (2 * Real.pi / p * t) : ℂ)) _ t
      simp only [Circle.coe_exp]
      exact ((((hasDerivAt_id t).const_mul _).ofReal_comp.mul_const Complex.I).cexp.const_mul
        _).congr_deriv (by simp)
    have h' := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hcd.differentiable (by simp)).differentiableAt.hasDerivAt (x := t))
    rw [h] at h'
    have h2 := hd.unique h'
    simp [hp.ne', Real.sqrt_eq_zero', not_le.2 (sub_pos.2
      (pow_lt_one₀ (norm_nonneg a) ha two_ne_zero))] at h2
  have hHc : ContDiff ℝ ∞ fun t => (H (c t) : EuclideanSpace ℂ (Fin 2)) :=
    contDiff_iff_contDiffAt.2 fun t => by
      have := (hExt _ hH _ (hne (c t))).comp t hcd.contDiffAt
      simp only [Function.comp_def, Manifold.SphereCone.radial_coe] at this
      exact this
  have hmem : ∀ t, (H (c t) : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := fun t =>
    hmiss _ (hrange ▸ mem_range_self t)
  refine ⟨a, c, ha, hx₁, hcont, fun t => rfl, hrange, hc1, hmiss,
    contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := sphereFold p m') t
      (contDiffAt_sphereFold p m' (hmem t)) hHc.contDiffAt, fun t h => hc0 t ?_, fun t => ?_⟩
  · obtain ⟨R, hR, hRid⟩ := exists_leftInverse_sphereFold hp m' (hmem t)
    have h1 := (hR.hasFDerivAt.comp_hasDerivAt t (((contDiffAt_sphereFold p m' (hmem t)).comp t
      hHc.contDiffAt).differentiableAt (by simp)).hasDerivAt)
    have h' : deriv (sphereFold p m' ∘ fun t => (H (c t) : EuclideanSpace ℂ (Fin 2))) t = 0 := h
    rw [h', map_zero] at h1
    have h2 : HasDerivAt (fun t => (H (c t) : EuclideanSpace ℂ (Fin 2))) 0 t :=
      h1.congr_of_eventuallyEq ((hHc.continuous.continuousAt.eventually hRid).mono fun s hs =>
        hs.symm)
    have h3 := ((hExt _ hH' _ (hne (H (c t)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t h2
    simp only [map_zero, Function.comp_def, Manifold.SphereCone.radial_coe,
      Homeomorph.symm_apply_apply] at h3
    exact h3.deriv
  · show sphereFold p m' (H (c (t + 1)) : EuclideanSpace ℂ (Fin 2)) = _
    rw [hc1, hrot, sphereFold_rot]
    rw [hζ, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne'),
      Circle.exp_two_pi]

end Manifold3.LensClassification
