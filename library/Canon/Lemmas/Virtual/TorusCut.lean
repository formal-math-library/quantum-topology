/-
The torus cut along a parallel of its meridian and capped is a sphere.
-/
import Canon.Lemmas.Virtual.StablePairs
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# The torus cut along a parallel of its meridian

Cutting the torus `Circle × Circle` along the circle `w = -1` and capping the two boundary circles
with discs gives a sphere.  The cut is written as a partial diffeomorphism from the torus to the
unit sphere of `ℝ³ = ℂ × ℝ`: the point `(z, w)` goes to the point of the sphere at the height
`ε arg w / 4`, where `ε = ±1`, which lies over the point `z` of the equator.  Its source is the
complement of the circle `w = -1`, its target is the band `|x₂| < π / 4`, whose complement
consists of two polar caps, and the meridian `w = 1` goes to the equator.

## Main definitions and results

* `Virtual.Witnesses.contMDiffOn_sphere_of_coe`: a map into the unit sphere which is smooth on
  an open set as a map into the ambient space is smooth there as a map into the sphere.
* `Virtual.Witnesses.torusCut ε`: the cut, for `ε = ±1`.
* `Virtual.Witnesses.torusParallelLink`: the circle `w = -1`, as a knot on the torus.
* `Virtual.Witnesses.exists_disc_cap`: a closed cap of the sphere is a smooth closed disc.
* `Virtual.Witnesses.exists_preservesAt_torusCut`: for one of the two signs the cut preserves the
  standard orientations.  The sign is not computed: the differential of the cut is bijective, the
  source of the cut is connected, and the two cuts differ by the inversion of the second circle,
  which reverses the orientation of the torus.
* `Virtual.Witnesses.equatorKnot`: the equator `t ↦ (cos t, sin t, 0)` at the middle level of the
  thickened sphere.
* `Virtual.Witnesses.exists_torusCut`: for one of the two signs the torus cut along the parallel
  is the sphere without two discs, compatibly with the orientations; the meridian becomes the
  equator (`Virtual.Witnesses.torusCut_meridian`).
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] fact_finrank_three

section SphereOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M]

/-- A map into the unit sphere which is smooth on an open set as a map into the ambient space is
smooth on that set as a map into the sphere. -/
theorem contMDiffOn_sphere_of_coe {f : M → Metric.sphere (0 : E) 1} {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun x => (f x : E)) s) : ContMDiffOn I (𝓡 n) ∞ f s := by
  let U : TopologicalSpace.Opens M := ⟨s, hs⟩
  have h1 : ContMDiff I 𝓘(ℝ, E) ∞ (fun z : U => (f z : E)) :=
    hf.comp_contMDiff contMDiff_subtype_val (fun z => z.2)
  have h3 : ContMDiff I (𝓡 n) ∞ (fun z : U => f z) :=
    h1.codRestrict_sphere (fun z => (f z).2)
  intro z hz
  exact (contMDiffAt_subtype_iff.1 (h3 ⟨z, hz⟩)).contMDiffWithinAt

end SphereOn

/-- The point `(u.re, u.im, 0)` of `ℝ³` made from a complex number `u`, as a continuous
real-linear map. -/
def planeIncl : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 (1 : ℝ))

theorem planeIncl_apply_zero (u : ℂ) : planeIncl u 0 = u.re := by simp [planeIncl]

theorem planeIncl_apply_one (u : ℂ) : planeIncl u 1 = u.im := by simp [planeIncl]

theorem planeIncl_apply_two (u : ℂ) : planeIncl u 2 = 0 := by simp [planeIncl]

theorem planeCoord_planeIncl (u : ℂ) : planeCoord (planeIncl u) = u := by
  apply Complex.ext <;> simp [planeCoord, planeIncl]

theorem planeCoord_single_two (a : ℝ) :
    planeCoord (EuclideanSpace.single (2 : Fin 3) a) = 0 := by
  simp [planeCoord]

theorem planeIncl_planeCoord_add (y : EuclideanSpace ℝ (Fin 3)) :
    planeIncl (planeCoord y) + y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = y := by
  ext i
  fin_cases i <;> simp [planeCoord, planeIncl]

theorem norm_planeCoord_sq (y : S2) :
    ‖planeCoord (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + heightS2 y ^ 2 = 1 := by
  have hn : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have h1 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hn]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [planeCoord, heightS2]
  simp
  nlinarith [h1]

/-! ### The cut -/

/-- A point of the circle other than `-1` has argument different from `π`. -/
theorem arg_coe_ne_pi {w : Circle} (hw : w ≠ -1) : Complex.arg (w : ℂ) ≠ Real.pi := by
  intro h
  apply hw
  have h1 := Circle.exp_arg w
  rw [h] at h1
  rw [← h1]
  apply Circle.ext
  simp [Circle.coe_exp]

/-- The point `exp (i x)` of the circle is not `-1` when `|x| < π`. -/
theorem circleExp_ne_neg_one {x : ℝ} (hx : |x| < Real.pi) : Circle.exp x ≠ -1 := by
  intro h
  have h1 := Circle.arg_exp (abs_lt.1 hx).1 (abs_lt.1 hx).2.le
  rw [h] at h1
  have h2 : Complex.arg (((-1 : Circle) : ℂ)) = Real.pi := by simp
  rw [h2] at h1
  rw [← h1] at hx
  exact absurd hx (by simp [abs_of_pos Real.pi_pos])

variable {ε : ℝ}

/-- The height `ε arg w / 4` on the sphere of the image of a point `(z, w)` of the torus. -/
def cutHeight (ε : ℝ) (w : Circle) : ℝ := ε * Complex.arg (w : ℂ) / 4

theorem abs_cutHeight (hε : |ε| = 1) (w : Circle) :
    |cutHeight ε w| = |Complex.arg (w : ℂ)| / 4 := by
  rw [cutHeight, abs_div, abs_mul, hε, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem abs_cutHeight_le (hε : |ε| = 1) (w : Circle) : |cutHeight ε w| ≤ Real.pi / 4 := by
  rw [abs_cutHeight hε]
  have := Complex.abs_arg_le_pi (w : ℂ)
  linarith

theorem abs_cutHeight_lt (hε : |ε| = 1) {w : Circle} (hw : w ≠ -1) :
    |cutHeight ε w| < Real.pi / 4 := by
  rw [abs_cutHeight hε]
  have h1 := Complex.abs_arg_le_pi (w : ℂ)
  have h2 : |Complex.arg (w : ℂ)| ≠ Real.pi := by
    intro h
    rcases abs_eq Real.pi_pos.le |>.1 h with h3 | h3
    · exact arg_coe_ne_pi hw h3
    · have := Complex.neg_pi_lt_arg (w : ℂ)
      linarith
  have h3 : |Complex.arg (w : ℂ)| < Real.pi := lt_of_le_of_ne h1 h2
  linarith

theorem cutHeight_sq_lt_one (hε : |ε| = 1) (w : Circle) : cutHeight ε w ^ 2 < 1 := by
  have h := abs_cutHeight_le hε w
  have hpi := Real.pi_lt_four
  have h1 : |cutHeight ε w| < 1 := by linarith
  exact (sq_lt_one_iff_abs_lt_one _).2 h1

/-- The radius of the circle of latitude of the sphere at the height `cutHeight ε w`. -/
def cutRadius (ε : ℝ) (w : Circle) : ℝ := Real.sqrt (1 - cutHeight ε w ^ 2)

theorem cutRadius_pos (hε : |ε| = 1) (w : Circle) : 0 < cutRadius ε w :=
  Real.sqrt_pos.2 (by linarith [cutHeight_sq_lt_one hε w])

theorem cutRadius_sq (hε : |ε| = 1) (w : Circle) :
    cutRadius ε w ^ 2 + cutHeight ε w ^ 2 = 1 := by
  rw [cutRadius, Real.sq_sqrt (by linarith [cutHeight_sq_lt_one hε w])]
  ring

/-- The map `(z, w) ↦ (r z, ε arg w / 4)` from the torus to `ℝ³ = ℂ × ℝ`, where `r` is such
that the image lies on the unit sphere. -/
def cutFun (ε : ℝ) (p : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  cutRadius ε p.2 • planeIncl (p.1 : ℂ) +
    cutHeight ε p.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem cutFun_apply_two (ε : ℝ) (p : Circle × Circle) : cutFun ε p 2 = cutHeight ε p.2 := by
  simp [cutFun, planeIncl_apply_two]

theorem planeCoord_cutFun (ε : ℝ) (p : Circle × Circle) :
    planeCoord (cutFun ε p) = ((cutRadius ε p.2 : ℝ) : ℂ) * (p.1 : ℂ) := by
  rw [cutFun, map_add, map_smul, map_smul, planeCoord_planeIncl, planeCoord_single_two,
    smul_zero, add_zero, Complex.real_smul]

theorem cutFun_mem (hε : |ε| = 1) (p : Circle × Circle) :
    cutFun ε p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : cutFun ε p 0 = cutRadius ε p.2 * (p.1 : ℂ).re := by
    simp [cutFun, planeIncl_apply_zero]
  have h1 : cutFun ε p 1 = cutRadius ε p.2 * (p.1 : ℂ).im := by
    simp [cutFun, planeIncl_apply_one]
  rw [h0, h1, cutFun_apply_two]
  have h2 := cutRadius_sq hε p.2
  have h3 : (p.1 : ℂ).re * (p.1 : ℂ).re + (p.1 : ℂ).im * (p.1 : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have h4 : (cutRadius ε p.2 * (p.1 : ℂ).re) ^ 2 + (cutRadius ε p.2 * (p.1 : ℂ).im) ^ 2 =
      cutRadius ε p.2 ^ 2 * ((p.1 : ℂ).re * (p.1 : ℂ).re + (p.1 : ℂ).im * (p.1 : ℂ).im) := by
    ring
  rw [h4, h3, mul_one]
  exact h2

/-- The map `(z, w) ↦ (r z, ε arg w / 4)` from the torus to the sphere. -/
def cutMap (ε : ℝ) (hε : |ε| = 1) (p : Circle × Circle) : S2 := ⟨cutFun ε p, cutFun_mem hε p⟩

theorem heightS2_cutMap (hε : |ε| = 1) (p : Circle × Circle) :
    heightS2 (cutMap ε hε p) = cutHeight ε p.2 :=
  cutFun_apply_two ε p

/-- The inverse of the cut: `(u, h) ↦ (u / ‖u‖, exp (4 ε i h))`. -/
def cutInv (ε : ℝ) (y : S2) : Circle × Circle :=
  (PlanarDomain.dir (planeCoord (y : EuclideanSpace ℝ (Fin 3))), Circle.exp (4 * ε * heightS2 y))

theorem mul_self_of_abs_eq_one (hε : |ε| = 1) : ε * ε = 1 := by
  rw [← abs_mul_abs_self, hε, one_mul]

theorem cutInv_cutMap (hε : |ε| = 1) (p : Circle × Circle) : cutInv ε (cutMap ε hε p) = p := by
  refine Prod.ext ?_ ?_
  · show PlanarDomain.dir (planeCoord (cutFun ε p)) = p.1
    rw [planeCoord_cutFun]
    exact PlanarDomain.dir_mul_coe (cutRadius_pos hε p.2) p.1
  · show Circle.exp (4 * ε * heightS2 (cutMap ε hε p)) = p.2
    rw [heightS2_cutMap, cutHeight]
    have h : 4 * ε * (ε * Complex.arg (p.2 : ℂ) / 4) = Complex.arg (p.2 : ℂ) := by
      have := mul_self_of_abs_eq_one hε
      linear_combination Complex.arg (p.2 : ℂ) * this
    rw [h, Circle.exp_arg]

theorem abs_four_mul (hε : |ε| = 1) {a : ℝ} (ha : |a| < Real.pi / 4) :
    |4 * ε * a| < Real.pi := by
  rw [abs_mul, abs_mul, hε, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem cutHeight_circleExp (hε : |ε| = 1) {a : ℝ} (ha : |a| < Real.pi / 4) :
    cutHeight ε (Circle.exp (4 * ε * a)) = a := by
  have h := abs_lt.1 (abs_four_mul hε ha)
  rw [cutHeight, Circle.arg_exp h.1 h.2.le]
  have := mul_self_of_abs_eq_one hε
  linear_combination a * this

theorem cutMap_cutInv (hε : |ε| = 1) {y : S2} (hy : |heightS2 y| < Real.pi / 4) :
    cutMap ε hε (cutInv ε y) = y := by
  apply Subtype.ext
  show cutFun ε (cutInv ε y) = (y : EuclideanSpace ℝ (Fin 3))
  have hh : cutHeight ε (cutInv ε y).2 = heightS2 y := cutHeight_circleExp hε hy
  have hn := norm_planeCoord_sq y
  have hlt : heightS2 y ^ 2 < 1 := by
    have hpi := Real.pi_lt_four
    exact (sq_lt_one_iff_abs_lt_one _).2 (by linarith)
  have hr : cutRadius ε (cutInv ε y).2 = ‖planeCoord (y : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [cutRadius, hh]
    have : 1 - heightS2 y ^ 2 = ‖planeCoord (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by linarith
    rw [this, Real.sqrt_sq (norm_nonneg _)]
  have hne : planeCoord (y : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hn
    linarith
  rw [cutFun, hh, hr]
  have h1 : ‖planeCoord (y : EuclideanSpace ℝ (Fin 3))‖ • planeIncl ((cutInv ε y).1 : ℂ) =
      planeIncl (planeCoord (y : EuclideanSpace ℝ (Fin 3))) := by
    rw [← map_smul, Complex.real_smul]
    exact congrArg planeIncl (PlanarDomain.norm_mul_dir hne)
  rw [h1]
  exact planeIncl_planeCoord_add _

/-! ### Smoothness of the cut and of its inverse -/

theorem contMDiffOn_cutHeight (ε : ℝ) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (cutHeight ε) {w | w ≠ -1} := by
  intro w hw
  have hs : (w : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨arg_coe_ne_pi hw, w.coe_ne_zero⟩
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => ε * Complex.arg u / 4) (w : ℂ) :=
    (contDiffAt_const.mul (Manifold.contDiffAt_arg hs)).div_const 4
  exact (h1.comp_contMDiffAt (Manifold.contMDiff_circle_coe w)).contMDiffWithinAt

theorem contMDiffOn_cutRadius (hε : |ε| = 1) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (cutRadius ε) {w | w ≠ -1} := by
  intro w hw
  have h1 : ContMDiffWithinAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (cutHeight ε) {w | w ≠ -1} w :=
    contMDiffOn_cutHeight ε w hw
  have h2 : ContDiffAt ℝ ∞ (fun a : ℝ => Real.sqrt (1 - a ^ 2)) (cutHeight ε w) :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (sub_pos.2 (cutHeight_sq_lt_one hε w)).ne'
  exact h2.comp_contMDiffWithinAt h1

theorem contMDiffOn_cutFun (hε : |ε| = 1) :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (cutFun ε)
      {p | p.2 ≠ -1} := by
  have hR : ContMDiffOn ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Circle => cutRadius ε p.2) {p | p.2 ≠ -1} :=
    (contMDiffOn_cutRadius hε).comp contMDiffOn_snd (fun p hp => hp)
  have hH : ContMDiffOn ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Circle => cutHeight ε p.2) {p | p.2 ≠ -1} :=
    (contMDiffOn_cutHeight ε).comp contMDiffOn_snd (fun p hp => hp)
  have hP : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : Circle × Circle => planeIncl (p.1 : ℂ)) :=
    planeIncl.contDiff.comp_contMDiff (Manifold.contMDiff_circle_coe.comp contMDiff_fst)
  exact (hR.smul hP.contMDiffOn).add (hH.smul contMDiffOn_const)

theorem planeCoord_ne_zero {y : S2} (hy : |heightS2 y| < Real.pi / 4) :
    planeCoord (y : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  have hn := norm_planeCoord_sq y
  have hlt : heightS2 y ^ 2 < 1 := by
    have hpi := Real.pi_lt_four
    exact (sq_lt_one_iff_abs_lt_one _).2 (by linarith)
  intro h0
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hn
  linarith

theorem contMDiff_heightS2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ heightS2 :=
  (EuclideanSpace.proj (2 : Fin 3)).contDiff.comp_contMDiff contMDiff_coe_sphere

theorem contMDiffOn_cutInv (ε : ℝ) :
    ContMDiffOn (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (cutInv ε) {y | |heightS2 y| < Real.pi / 4} := by
  intro y hy
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : S2 => planeCoord (y : EuclideanSpace ℝ (Fin 3))) y :=
    (planeCoord.contDiff.comp_contMDiff contMDiff_coe_sphere) y
  have h2 : ContMDiffAt (𝓡 2) (𝓡 1) ∞
      (fun y : S2 => PlanarDomain.dir (planeCoord (y : EuclideanSpace ℝ (Fin 3)))) y :=
    (PlanarDomain.contMDiffAt_dir (planeCoord_ne_zero hy)).comp y h1
  have h3 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => 4 * ε * heightS2 y) :=
    (contDiff_const.mul contDiff_id).comp_contMDiff contMDiff_heightS2
  have h4 : ContMDiff (𝓡 2) (𝓡 1) ∞ (fun y : S2 => Circle.exp (4 * ε * heightS2 y)) :=
    contMDiff_circleExp.comp h3
  exact (h2.prodMk (h4 y)).contMDiffWithinAt

/-- The torus `Circle × Circle` cut along the circle `w = -1`, as a partial diffeomorphism onto
the band `|x₂| < π / 4` of the unit sphere: the point `(z, w)` goes to the point of the sphere at
height `ε arg w / 4` above or below the point `z` of the equator. -/
def torusCut (ε : ℝ) (hε : |ε| = 1) :
    PartialDiffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) (Circle × Circle) S2 ∞ where
  toFun := cutMap ε hε
  invFun := cutInv ε
  source := {p | p.2 ≠ -1}
  target := {y | |heightS2 y| < Real.pi / 4}
  map_source' p hp := by
    show |heightS2 (cutMap ε hε p)| < Real.pi / 4
    rw [heightS2_cutMap]
    exact abs_cutHeight_lt hε hp
  map_target' y hy := circleExp_ne_neg_one (abs_four_mul hε hy)
  left_inv' p _ := cutInv_cutMap hε p
  right_inv' y hy := cutMap_cutInv hε hy
  open_source := isOpen_ne_fun continuous_snd continuous_const
  open_target := isOpen_lt (continuous_abs.comp continuous_heightS2) continuous_const
  contMDiffOn_toFun :=
    contMDiffOn_sphere_of_coe (isOpen_ne_fun continuous_snd continuous_const)
      (contMDiffOn_cutFun hε)
  contMDiffOn_invFun := contMDiffOn_cutInv ε

/-! ### The curve of the cut and the discs of the capping -/

/-- The parallel `t ↦ (exp (i t), -1)` of the meridian of the torus. -/
def torusParallel (t : ℝ) : Circle × Circle := (Circle.exp t, -1)

theorem contMDiff_torusParallel : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusParallel :=
  contMDiff_circleExp.prodMk contMDiff_const

/-- The parallel `t ↦ (exp (i t), -1)` of the meridian, as a knot on the torus. -/
def torusParallelLink : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 where
  toFun _ := torusParallel
  contMDiff' _ := contMDiff_torusParallel
  periodic' _ t := by simp [torusParallel]
  mfderiv_ne_zero' _ t := by
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    refine mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := 𝓡 1)
      ((contMDiff_fst.mdifferentiable hn) _) ((contMDiff_torusParallel.mdifferentiable hn) t) ?_
    exact Manifold.mfderiv_circleExp_ne_zero t
  injective' i j _ _ h := ⟨Subsingleton.elim i j, circleExp_inj (congrArg Prod.fst h)⟩

theorem carrier_torusParallelLink :
    torusParallelLink.carrier = {p : Circle × Circle | p.2 = -1} := by
  ext p
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    rfl
  · intro hp
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    exact ⟨0, t, Prod.ext ht (Eq.symm hp)⟩

theorem torusCut_source_eq (hε : |ε| = 1) :
    (torusCut ε hε).source = torusParallelLink.carrierᶜ := by
  rw [carrier_torusParallelLink]
  rfl

/-- The homothety of ratio `R ≠ 0` of the plane, as a diffeomorphism. -/
def planeScale (R : ℝ) (hR : R ≠ 0) : EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 2))
    (Units.mk0 R hR)).toDiffeomorph

/-- The closed cap `⟨v, y⟩ ≤ c` of the sphere, where `-1 < c < 1`, is a smooth closed disc: the
image of the closed unit disc under the ball chart around `-v` composed with a homothety. -/
theorem exists_disc_cap (v : S2) {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧ Function.Injective d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
      d '' Metric.closedBall 0 1 =
        {y : S2 | inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤ c} := by
  have hq : 0 < (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  set R : ℝ := Real.sqrt ((1 + c) / (1 - c)) with hRdef
  have hR : 0 < R := Real.sqrt_pos.2 hq
  have hR2 : R ^ 2 = (1 + c) / (1 - c) := Real.sq_sqrt hq.le
  have hR2' : R ^ 2 * (1 - c) = 1 + c := by
    rw [hR2]
    exact div_mul_cancel₀ _ (by linarith : (1 - c) ≠ 0)
  have hld : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      (Manifold.sphereBall v ∘ planeScale R hR.ne') := by
    intro x
    exact IsLocalDiffeomorphAt.comp (𝓡 2) S2 ((planeScale R hR.ne').isLocalDiffeomorph x)
      (Manifold.isLocalDiffeomorph_sphereBall (n := 2) v (planeScale R hR.ne' x))
  have key : ∀ x : EuclideanSpace ℝ (Fin 2),
      inner ℝ (v : EuclideanSpace ℝ (Fin 3))
        (Manifold.sphereBall v (R • x) : EuclideanSpace ℝ (Fin 3)) ≤ c ↔ ‖x‖ ≤ 1 := by
    intro x
    rw [inner_sphereBall, norm_smul, Real.norm_of_nonneg hR.le, mul_pow,
      div_le_iff₀ (by positivity)]
    constructor
    · intro h
      have h1 : R ^ 2 * (1 - c) * ‖x‖ ^ 2 ≤ 1 + c := by nlinarith
      rw [hR2'] at h1
      have h2 : ‖x‖ ^ 2 ≤ 1 := by
        have h3 : (0 : ℝ) < 1 + c := by linarith
        nlinarith
      exact (sq_le_one_iff₀ (norm_nonneg x)).1 h2
    · intro h
      have h2 : ‖x‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg x)).2 h
      have h1 : R ^ 2 * (1 - c) * ‖x‖ ^ 2 ≤ 1 + c := by
        rw [hR2']
        have h3 : (0 : ℝ) < 1 + c := by linarith
        nlinarith
      nlinarith
  refine ⟨Manifold.sphereBall v ∘ planeScale R hR.ne', hld.contMDiff,
    (Manifold.injective_sphereBall v).comp (planeScale R hR.ne').injective, fun z => ?_, ?_⟩
  · have h := (hld z).mfderivToContinuousLinearEquiv_coe (by simp)
    rw [← h]
    exact ((hld z).mfderivToContinuousLinearEquiv (by simp)).injective
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      exact (key x).2 hx1
    · intro hy
      have hy0 : inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤ c := hy
      have hyv : y ∈ ({v}ᶜ : Set S2) := by
        intro hyv
        rw [Set.mem_singleton_iff] at hyv
        rw [hyv, real_inner_self_eq_norm_sq] at hy0
        simp at hy0
        linarith
      rw [← Manifold.range_sphereBall (n := 2) v] at hyv
      obtain ⟨x, rfl⟩ := hyv
      refine ⟨R⁻¹ • x, ?_, ?_⟩
      · have h1 : ‖R⁻¹ • x‖ ≤ 1 := by
          rw [← key, smul_inv_smul₀ hR.ne']
          exact hy0
        simpa using h1
      · show Manifold.sphereBall v (R • R⁻¹ • x) = Manifold.sphereBall v x
        rw [smul_inv_smul₀ hR.ne']

theorem torusCut_target_eq (hε : |ε| = 1) :
    (torusCut ε hε).target =
      ({y : S2 | inner ℝ (southPole : EuclideanSpace ℝ (Fin 3))
          (y : EuclideanSpace ℝ (Fin 3)) ≤ -(Real.pi / 4)} ∪
        {y : S2 | inner ℝ (northPole : EuclideanSpace ℝ (Fin 3))
          (y : EuclideanSpace ℝ (Fin 3)) ≤ -(Real.pi / 4)})ᶜ := by
  ext y
  show |heightS2 y| < Real.pi / 4 ↔ _
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, inner_southPole,
    inner_northPole, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩ (h | h) <;> linarith
  · intro h
    constructor
    · by_contra h1
      exact h (Or.inr (by linarith))
    · by_contra h1
      exact h (Or.inl (by linarith))

/-! ### Orientation -/

theorem isPreconnected_compl_neg_one : IsPreconnected {w : Circle | w ≠ -1} := by
  have h : {w : Circle | w ≠ -1} = Circle.exp '' Set.Ioo (-Real.pi) Real.pi := by
    ext w
    constructor
    · intro hw
      exact ⟨Complex.arg (w : ℂ), ⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) (arg_coe_ne_pi hw)⟩, Circle.exp_arg w⟩
    · rintro ⟨x, hx, rfl⟩
      exact circleExp_ne_neg_one (abs_lt.2 hx)
  rw [h]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

theorem isPreconnected_torusCut_source :
    IsPreconnected {p : Circle × Circle | p.2 ≠ -1} := by
  have h : {p : Circle × Circle | p.2 ≠ -1} = Set.univ ×ˢ {w : Circle | w ≠ -1} := by
    ext p
    simp
  rw [h]
  exact isPreconnected_univ.prod isPreconnected_compl_neg_one

theorem bijective_mfderiv_torusCut (hε : |ε| = 1) {x : Circle × Circle}
    (hx : x ∈ (torusCut ε hε).source) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) (torusCut ε hε) x) :=
  (((torusCut ε hε).isLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞
    hx).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem one_mem_torusCut_source (hε : |ε| = 1) :
    ((1 : Circle), (1 : Circle)) ∈ (torusCut ε hε).source :=
  fun h => Circle.neg_ne_self 1 h.symm

/-- The cut preserves orientation at every point of its source as soon as it does so at the
point `(1, 1)`: its source is connected. -/
theorem preservesAt_torusCut_of_one (hε : |ε| = 1)
    (h₀ : Surface.torusOrientation.PreservesAt (Manifold.sphereOrientation 2) (torusCut ε hε)
      (1, 1)) {x : Circle × Circle} (hx : x ∈ (torusCut ε hε).source) :
    Surface.torusOrientation.PreservesAt (Manifold.sphereOrientation 2) (torusCut ε hε) x :=
  Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected (torusCut ε hε).open_source
    isPreconnected_torusCut_source ((torusCut ε hε).contMDiffOn_toFun.of_le (by simp))
    (fun _ hy => bijective_mfderiv_torusCut hε hy) (one_mem_torusCut_source hε) h₀ hx

/-- The cut with `ε = -1` is the cut with `ε = 1` after the inversion of the second circle. -/
theorem cutMap_neg_one {p : Circle × Circle} (hp : p.2 ≠ -1) :
    cutMap (-1) (by simp) p = cutMap 1 abs_one (Torus.linMap 1 0 0 (-1) p) := by
  apply Subtype.ext
  show cutFun (-1) p = cutFun 1 (Torus.linMap 1 0 0 (-1) p)
  have h1 : Torus.linMap 1 0 0 (-1) p = (p.1, p.2⁻¹) := by simp [Torus.linMap]
  have h2 : cutHeight 1 p.2⁻¹ = cutHeight (-1) p.2 := by
    simp only [cutHeight, Circle.coe_inv]
    rw [Complex.arg_inv, if_neg (arg_coe_ne_pi hp)]
    ring
  rw [h1]
  simp only [cutFun, cutRadius, h2]

/-- One of the two cuts preserves orientation, from the standard orientation of the torus to
the standard orientation of the sphere, at every point of its source. -/
theorem exists_preservesAt_torusCut :
    ∃ (ε : ℝ) (hε : |ε| = 1), ∀ x ∈ (torusCut ε hε).source,
      Surface.torusOrientation.PreservesAt (Manifold.sphereOrientation 2) (torusCut ε hε) x := by
  have hx₀ := one_mem_torusCut_source abs_one
  rcases Manifold.Orientation.preservesAt_or_neg Surface.torusOrientation
    (Manifold.sphereOrientation 2) (bijective_mfderiv_torusCut abs_one hx₀) with h | h
  · exact ⟨1, abs_one, fun x hx => preservesAt_torusCut_of_one abs_one h hx⟩
  · have hε : |(-1 : ℝ)| = 1 := by simp
    refine ⟨-1, hε, fun x hx => preservesAt_torusCut_of_one hε ?_ hx⟩
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hι : Surface.torusOrientation.PreservesAt (-Surface.torusOrientation)
        (Torus.linMap 1 0 0 (-1)) (1, 1) :=
      Surface.reverses_torusOrientation_linMap (by norm_num) (1, 1)
    have hι1 : Torus.linMap 1 0 0 (-1) ((1 : Circle), (1 : Circle)) = (1, 1) := by
      simp [Torus.linMap]
    have h' : (-Surface.torusOrientation).PreservesAt (Manifold.sphereOrientation 2)
        (torusCut 1 abs_one) (Torus.linMap 1 0 0 (-1) (1, 1)) := by
      rw [hι1]
      have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 h
      rwa [Manifold.Orientation.neg_neg] at h2
    have hd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) (torusCut 1 abs_one)
        (Torus.linMap 1 0 0 (-1) (1, 1)) := by
      rw [hι1]
      exact (((torusCut 1 abs_one).contMDiffOn_toFun).contMDiffAt
        ((torusCut 1 abs_one).open_source.mem_nhds hx₀)).mdifferentiableAt hn
    have hcomp := h'.comp hι hd ((Torus.contMDiff_linMap 1 0 0 (-1)).mdifferentiableAt hn)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(torusCut 1 abs_one).open_source.mem_nhds hx₀] with p hp
    exact (cutMap_neg_one hp).symm

/-! ### The meridian -/

theorem equatorPoint_mem (t : ℝ) :
    !₂[Real.cos t, Real.sin t, 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := latitudeAux_mem (r := 1) (z := 0) (by norm_num) t
  simpa [latitudeAux] using h

theorem equator_eq (t : ℝ) :
    equator t = ⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩ := by
  apply Subtype.ext
  simp [equator, latitude_coe]

theorem equatorCurve_eq :
    (fun (_ : Fin 1) (t : ℝ) =>
      ((⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩ : S2), half)) = unknotS2.toFun := by
  funext i t
  exact Prod.ext (equator_eq t).symm rfl

/-- The equator `t ↦ (cos t, sin t, 0)` of the unit sphere at the level one half of the
thickened sphere, as a knot. -/
def equatorKnot : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 where
  toFun _ t := (⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩, half)
  contMDiff' i := by
    have h := unknotS2.contMDiff' i
    rw [← equatorCurve_eq] at h
    exact h
  periodic' i := by
    have h := unknotS2.periodic' i
    rw [← equatorCurve_eq] at h
    exact h
  mfderiv_ne_zero' i := by
    have h := unknotS2.mfderiv_ne_zero' i
    rw [← equatorCurve_eq] at h
    exact h
  injective' := by
    have h := unknotS2.injective'
    rw [← equatorCurve_eq] at h
    exact h

theorem torusCut_meridian (hε : |ε| = 1) (t : ℝ) :
    torusCut ε hε (Circle.exp t, 1) = ⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩ := by
  apply Subtype.ext
  show cutFun ε (Circle.exp t, 1) = !₂[Real.cos t, Real.sin t, 0]
  have hh : cutHeight ε 1 = 0 := by simp [cutHeight]
  have hr : cutRadius ε 1 = 1 := by simp [cutRadius, hh]
  simp only [cutFun, hh, hr, one_smul, zero_smul, add_zero]
  ext i
  fin_cases i <;> simp [planeIncl, Circle.coe_exp]

theorem meridian_notMem_carrier (t : ℝ) :
    ((Circle.exp t, 1) : Circle × Circle) ∉ torusParallelLink.carrier := by
  rw [carrier_torusParallelLink]
  exact fun h => Circle.neg_ne_self 1 (Eq.symm h)

/-- The torus cut along a parallel of its meridian and capped is a sphere: for one of the two
signs `ε`, the cut `torusCut ε` is a partial diffeomorphism from the torus to the sphere whose
source is the complement of the parallel, whose target is the complement of two disjoint smooth
closed discs, and which preserves the standard orientations. -/
theorem exists_torusCut :
    ∃ (ε : ℝ) (hε : |ε| = 1),
      (torusCut ε hε).source = torusParallelLink.carrierᶜ ∧
        (∃ D₁ D₂ : Set S2,
          (∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
            Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
            d '' Metric.closedBall 0 1 = D₁) ∧
          (∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
            Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
            d '' Metric.closedBall 0 1 = D₂) ∧
          Disjoint D₁ D₂ ∧ (torusCut ε hε).target = (D₁ ∪ D₂)ᶜ) ∧
        ∀ x ∈ (torusCut ε hε).source,
          Surface.torusOrientation.PreservesAt (Manifold.sphereOrientation 2)
            (torusCut ε hε) x := by
  obtain ⟨ε, hε, hor⟩ := exists_preservesAt_torusCut
  have hpi : -1 < -(Real.pi / 4) := by linarith [Real.pi_lt_four]
  have hpi' : -(Real.pi / 4) < 1 := by linarith [Real.pi_pos]
  refine ⟨ε, hε, torusCut_source_eq hε, ⟨_, _, exists_disc_cap southPole hpi hpi',
    exists_disc_cap northPole hpi hpi', ?_, torusCut_target_eq hε⟩, hor⟩
  rw [Set.disjoint_left]
  intro y h1 h2
  have h1' : inner ℝ (southPole : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤
      -(Real.pi / 4) := h1
  have h2' : inner ℝ (northPole : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤
      -(Real.pi / 4) := h2
  rw [inner_southPole] at h1'
  rw [inner_northPole] at h2'
  linarith [Real.pi_pos]

end Virtual.Witnesses
