/-
Holomorphic polygons between an arc of the unit circle and three rays from its centre.
-/
import Canon.Lemmas.HeegaardFloer.BigonUnique
import Canon.Lemmas.HeegaardFloer.PlaneDisk
import Canon.Lemmas.Published5.BrokenStrips
import Canon.Lemmas.Published5.RectangleStrip
import Canon.Lemmas.Published5.RigidFamily
import Canon.Lemmas.Published5.SectorUnique

/-!
# Polygons in a sector

The edges are an arc of the unit circle about `1` and the rays from `0` at the angles `-π / 3`, `0`
and `π / 3`.  A holomorphic polygon between them is determined by one vertex on the arc, and the
products of two maps that send the right edge of the strip into the circle and the left one into
rays at small angles are such polygons.

## Main results

* `Published5.SlitSector.corner`: the disk mapped onto the sector of the angle `π / 3`.
* `Published5.SlitSector.eq_of_edges`: the uniqueness.
* `Published5.SlitSector.IsFactor.mul`: the products.
-/

open Complex Metric Set Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Published5

namespace SlitSector

/-- The disk mapped onto the right half of the unit disk, with the left edge going to the imaginary
axis and the point `-1` to `0`. -/
def halfFun (z : ℂ) : ℂ :=
  -I * bigonMap (-z)

/-- It is continuous on the closed disk and holomorphic inside. -/
theorem diffContOnCl_halfFun : DiffContOnCl ℂ halfFun (ball 0 1) := by
  refine ⟨(differentiableOn_bigonMap.comp differentiableOn_id.neg fun z hz => ?_).const_mul _, ?_⟩
  · simpa using hz
  · rw [closure_ball _ one_ne_zero]
    exact (continuousOn_bigonMap.comp continuousOn_id.neg fun z hz => by simpa using hz).const_mul _

/-- The real and imaginary parts. -/
theorem halfFun_re_im (z : ℂ) :
    (halfFun z).re = (bigonMap (-z)).im ∧ (halfFun z).im = -(bigonMap (-z)).re := by
  simp [halfFun]

/-- Its values have non-negative real part. -/
theorem re_halfFun_nonneg {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ (halfFun z).re := by
  refine re_nonneg_of_sphere diffContOnCl_halfFun (fun w hw => ?_) hz
  have hw' : ‖-w‖ = 1 := by simpa using hw
  rw [(halfFun_re_im w).1]
  rcases le_total 0 (-w).re with h | h
  · exact (im_bigonMap_of_re_nonneg hw' h).ge
  · exact im_bigonMap_nonneg_of_re_nonpos hw' h

/-- It vanishes at `-1` only. -/
theorem halfFun_eq_zero_iff {z : ℂ} : halfFun z = 0 ↔ z = -1 := by
  rw [halfFun, mul_eq_zero, or_iff_right (neg_ne_zero.2 I_ne_zero), ← ModelDisk.bigonMap_one,
    injective_bigonMap.eq_iff, neg_eq_iff_eq_neg]

/-- The real part of `bigonMap z` has the sign of the imaginary part of `z`. -/
theorem re_bigonMap (z : ℂ) :
    (0 ≤ z.im → 0 ≤ (bigonMap z).re) ∧ (z.im ≤ 0 → (bigonMap z).re ≤ 0) := by
  have h1 : (bigonMap z).re = (‖z + I‖ - ‖1 + I * z‖) /
      normSq ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ)) := by
    have hp : ∀ w : ℂ, normSq (w ^ (2⁻¹ : ℂ)) = ‖w‖ := fun w => by
      rw [← Complex.sq_norm, ← norm_pow, cpow_ofNat_inv_pow]
    rw [bigonMap_eq_div_normSq, div_ofReal_re, ← hp (z + I), ← hp (1 + I * z)]
    congr 1
    simp only [normSq_apply, mul_re, conj_re, conj_im, add_re, add_im, sub_re, sub_im]
    ring
  have h2 : ‖z + I‖ ^ 2 - ‖1 + I * z‖ ^ 2 = 4 * z.im := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    ring
  rw [h1]
  constructor <;> intro h
  · refine div_nonneg (sub_nonneg.2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2) (normSq_nonneg _)
    linarith
  · refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2)
      (normSq_nonneg _)
    linarith

/-- The cube root of the map onto the half disk: the disk mapped onto a sector. -/
def cornerFun (z : ℂ) : ℂ :=
  halfFun z ^ (3⁻¹ : ℂ)

/-- It is continuous on the closed disk and holomorphic inside. -/
theorem diffContOnCl_cornerFun : DiffContOnCl ℂ cornerFun (ball 0 1) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · have h0 := re_halfFun_nonneg (ball_subset_closedBall hz)
    have h1 : halfFun z ≠ 0 := fun h => by
      rw [halfFun_eq_zero_iff.1 h] at hz
      simp at hz
    refine (DifferentiableAt.cpow (diffContOnCl_halfFun.differentiableAt isOpen_ball hz)
      (differentiableAt_const _) ?_).differentiableWithinAt
    by_contra h2
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h2
    exact h1 (Complex.ext (le_antisymm h2.1 h0) h2.2)
  · rw [closure_ball _ one_ne_zero]
    exact fun z hz => (continuousAt_cpow_const_of_re_pos (Or.inl (re_halfFun_nonneg hz))
      (by norm_num)).comp_continuousWithinAt (diffContOnCl_halfFun.continuousOn_ball z hz)

/-- The polar form of a cube root. -/
theorem cpow_third (w : ℂ) :
    w ^ (3⁻¹ : ℂ) = ‖w ^ (3⁻¹ : ℂ)‖ * Complex.exp ((w.arg / 3 : ℝ) * I) := by
  rcases eq_or_ne w 0 with rfl | h
  · simp
  · have h1 : log w * 3⁻¹ = (Real.log ‖w‖ / 3 : ℝ) + (w.arg / 3 : ℝ) * I := by
      rw [log]
      push_cast
      ring
    rw [cpow_def_of_ne_zero h, h1, norm_exp, Complex.exp_add, ← ofReal_exp]
    simp

/-! ### The edges -/

/-- The ray from `0` at the angle `θ`. -/
def ray (θ : ℝ) : Set ℂ :=
  {z | z = ‖z‖ * Complex.exp (θ * I)}

/-- Its points have these coordinates. -/
theorem re_im_of_mem_ray {θ : ℝ} {z : ℂ} (hz : z ∈ ray θ) :
    z.re = ‖z‖ * Real.cos θ ∧ z.im = ‖z‖ * Real.sin θ := by
  constructor
  · refine (congrArg Complex.re hz).trans ?_
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  · refine (congrArg Complex.im hz).trans ?_
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The angles of a product add up. -/
theorem mul_mem_ray {θ θ' : ℝ} {z w : ℂ} (hz : z ∈ ray θ) (hw : w ∈ ray θ') :
    z * w ∈ ray (θ + θ') := by
  change z * w = ‖z * w‖ * Complex.exp ((θ + θ' : ℝ) * I)
  conv_lhs => rw [hz, hw]
  rw [norm_mul, ofReal_add, add_mul, Complex.exp_add]
  push_cast
  ring

/-- Near the positive reals they are in a sector. -/
theorem norm_le_of_mem_ray {θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) {z : ℂ} (hz : z ∈ ray θ) :
    ‖z‖ ≤ 2 * z.re := by
  have h1 : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ
  rw [(re_im_of_mem_ray hz).1]
  nlinarith [norm_nonneg z]

/-- The edges: an arc of the unit circle and three rays from its centre. -/
abbrev edges : Fin 4 → Set ℂ :=
  ![{z | ‖z‖ = 1 ∧ 1 ≤ 2 * z.re}, ray (-(Real.pi / 3)), ray 0, ray (Real.pi / 3)]

/-- The last three edges are rays near the positive reals. -/
theorem exists_ray {i : Fin 4} (hi : i ≠ 0) :
    ∃ θ : ℝ, edges i = ray θ ∧ |θ| ≤ Real.pi / 3 ∧ Real.sin (θ + θ + θ) = 0 := by
  have h3 : 0 ≤ Real.pi / 3 := by positivity
  have h1 : Real.pi / 3 + Real.pi / 3 + Real.pi / 3 = Real.pi := by ring
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨_, rfl, by rw [abs_neg, abs_of_nonneg h3], by
      rw [← neg_add, ← neg_add, h1, Real.sin_neg, Real.sin_pi, neg_zero]⟩
  · exact ⟨0, rfl, by rwa [abs_zero], by simp⟩
  · exact ⟨_, rfl, (abs_of_nonneg h3).le, by rw [h1, Real.sin_pi]⟩

/-- All edges are in a sector. -/
theorem norm_le_of_mem_edges {i : Fin 4} {z : ℂ} (hz : z ∈ edges i) : ‖z‖ ≤ 2 * z.re := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact hz.1.le.trans hz.2
  · obtain ⟨θ, h, hθ, -⟩ := exists_ray hi
    exact norm_le_of_mem_ray hθ (h ▸ hz)

/-- Two points of one edge have one modulus or lie on one line through `0`. -/
theorem norm_eq_or_im_eq_zero {i : Fin 4} {z w : ℂ} (hz : z ∈ edges i) (hw : w ∈ edges i) :
    ‖z‖ = ‖w‖ ∨ (z * conj w).im = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inl (hz.1.trans hw.1.symm)
  · obtain ⟨θ, h, -⟩ := exists_ray hi
    rw [h] at hz hw
    obtain ⟨z1, z2⟩ := re_im_of_mem_ray hz
    obtain ⟨w1, w2⟩ := re_im_of_mem_ray hw
    right
    rw [mul_im, conj_re, conj_im, z1, z2, w1, w2]
    ring

/-- Two edges have one point in common, which is `0` for two rays. -/
theorem eq_of_mem_edges {i j : Fin 4} (hij : i < j) {x y : ℂ} (hx : x ∈ edges i ∧ x ∈ edges j)
    (hy : y ∈ edges i ∧ y ∈ edges j) : x = y ∧ (i ≠ 0 → x = 0) := by
  have hs : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have key : ∀ {θ θ' : ℝ} {z : ℂ}, Real.sin θ ≠ Real.sin θ' → z ∈ ray θ → z ∈ ray θ' → z = 0 :=
    fun h h1 h2 => by
      by_contra h0
      exact h (mul_left_cancel₀ (norm_ne_zero_iff.2 h0)
        ((re_im_of_mem_ray h1).2.symm.trans (re_im_of_mem_ray h2).2))
  rcases eq_or_ne i 0 with rfl | hi
  · obtain ⟨θ, h, -⟩ := exists_ray hij.ne'
    rw [h] at hx hy
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [hx.2, hy.2, hx.1.1, hy.1.1]
  · have h0 : ∀ {z : ℂ}, z ∈ edges i → z ∈ edges j → z = 0 := fun h1 h2 => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hi
        | exact absurd hij (by decide)
        | exact key (by simp only [Real.sin_neg, Real.sin_zero]; linarith) h1 h2
    rw [h0 hx.1 hx.2, h0 hy.1 hy.2]
    exact ⟨rfl, fun _ => rfl⟩

/-- For a map of the disk only the inside has to be looked at. -/
theorem diffContOnCl_iff {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    DiffContOnCl ℂ (diskExtension u) (ball 0 1) ↔
      DifferentiableOn ℂ (diskExtension u) (ball 0 1) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [closure_ball _ one_ne_zero, continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun z => (StripDisc.diskExtension_apply z.2).symm

/-- The holomorphic maps of the disk for the complex structure of the plane. -/
theorem isHolomorphic_rotation_iff {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension u) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z I = rotation (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z (1 : ℂ))) ↔
      DiffContOnCl ℂ (diskExtension u) (ball 0 1) := by
  rw [diffContOnCl_iff, contMDiffOn_iff_contDiffOn, ← contDiffOn_and_fderiv_I_iff]
  refine and_congr_right fun _ => forall₂_congr fun z _ => ?_
  rw [mfderiv_eq_fderiv]
  rfl

variable {u v : C(closedBall (0 : ℂ) 1, ℂ)}

/-- **Uniqueness.**  Two holomorphic polygons with the same edges and a common vertex other than `0`
are equal. -/
theorem eq_of_edges (hu : DiffContOnCl ℂ (diskExtension u) (ball 0 1))
    (hv : DiffContOnCl ℂ (diskExtension v) (ball 0 1))
    (hv0 : ∀ z ∈ ball (0 : ℂ) 1, diskExtension v z ≠ 0)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ i, u z ∈ edges i ∧ v z ∈ edges i)
    (hvp : v bottomPoint ≠ 0) (hup : u bottomPoint = v bottomPoint) : u = v := by
  have he : ∀ (w : C(closedBall (0 : ℂ) 1, ℂ)) (z : closedBall (0 : ℂ) 1),
      diskExtension w z = w z := fun w z => StripDisc.diskExtension_apply z.2
  have hs : ∀ z ∈ sphere (0 : ℂ) 1,
      ∃ i, diskExtension u z ∈ edges i ∧ diskExtension v z ∈ edges i := fun z hz => by
    have := h ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)
    rwa [← he, ← he] at this
  have hb : (bottomPoint : ℂ) ∈ sphere (0 : ℂ) 1 := by simp [bottomPoint]
  have key := eqOn_of_sector hu hv hv0 (fun z hz => norm_le_of_mem_edges (hs z hz).choose_spec.1)
    (fun z hz => norm_le_of_mem_edges (hs z hz).choose_spec.2)
    (fun z hz => norm_eq_or_im_eq_zero (hs z hz).choose_spec.1 (hs z hz).choose_spec.2) hb
    (by rwa [he]) (by rwa [he, he])
  refine ContinuousMap.ext fun z => ?_
  rw [← he, ← he]
  exact key z.2

/-- A holomorphic polygon whose edges are rays is constant when it has the vertex `0`. -/
theorem eq_zero_of_rays (hu : DiffContOnCl ℂ (diskExtension u) (ball 0 1))
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ i ≠ 0, u z ∈ edges i)
    (hup : u bottomPoint = 0) : u = 0 := by
  have he : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z :=
    fun z => StripDisc.diskExtension_apply z.2
  have hb : (bottomPoint : ℂ) ∈ sphere (0 : ℂ) 1 := by simp [bottomPoint]
  have hc := hu.continuousOn_ball
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  have key : EqOn (diskExtension u) 0 (ball 0 1) := fun z hz => by
    refine pow_eq_zero_iff three_ne_zero |>.1 (eq_zero_of_im_eq_zero
      (F := fun z => diskExtension u z ^ 3) (g := fun _ => 1) diffContOnCl_const
      (fun _ _ => one_ne_zero) (hu.differentiableOn.pow 3) (C := C ^ 3) (fun z hz => ?_)
      (fun z hz _ => ⟨?_, ?_⟩) hb one_ne_zero (by rw [he, hup]; simp) hz)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC z hz) 3
    · exact (hc z (sphere_subset_closedBall hz)).pow 3
    · obtain ⟨i, hi, hz'⟩ := h ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)
      obtain ⟨θ, h1, -, h3⟩ := exists_ray hi
      rw [h1, ← he] at hz'
      have := (re_im_of_mem_ray (mul_mem_ray (mul_mem_ray hz' hz') hz')).2
      rw [h3, mul_zero] at this
      rw [pow_three', this]
  refine ContinuousMap.ext fun z => ?_
  rw [← he]
  exact key.of_subset_closure hc continuousOn_const ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero]) z.2

/-! ### The factors -/

/-- The map onto a sector as a continuous map of the closed disk. -/
def corner : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => cornerFun z,
    continuousOn_iff_continuous_domRestrict.1 diffContOnCl_cornerFun.continuousOn_ball⟩

/-- The values on the circle. -/
theorem cornerFun_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (0 ≤ z.re → ‖cornerFun z‖ = 1) ∧
    (z.re ≤ 0 → (z.im ≤ 0 → cornerFun z ∈ ray (-(Real.pi / 6))) ∧
      (0 ≤ z.im → cornerFun z ∈ ray (Real.pi / 6))) := by
  have hz' : ‖-z‖ = 1 := by rwa [norm_neg]
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have h1 : ‖halfFun z‖ = 1 := by
      rw [halfFun, norm_mul, norm_neg, norm_I, one_mul,
        norm_bigonMap_of_re_nonpos hz' (by simpa using hr)]
    have := norm_cpow_inv_nat (halfFun z) 3
    rw [h1, Real.one_rpow] at this
    exact_mod_cast this
  · have h0 : (halfFun z).re = 0 := by
      rw [(halfFun_re_im z).1, im_bigonMap_of_re_nonneg hz' (by simpa using hr)]
    have hp := cpow_third (halfFun z)
    have key : halfFun z = 0 → ∀ θ, cornerFun z ∈ ray θ := fun h θ => by
      simp [cornerFun, h, ray]
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have h1 : (halfFun z).im ≤ 0 := by
        rw [(halfFun_re_im z).2, neg_nonpos]
        exact (re_bigonMap _).1 (by simpa using hi)
      rcases h1.eq_or_lt with h1 | h1
      · exact key (Complex.ext h0 h1) _
      · rw [arg_eq_neg_pi_div_two_iff.2 ⟨h0, h1⟩] at hp
        rwa [show -(Real.pi / 2) / 3 = -(Real.pi / 6) by ring] at hp
    · have h1 : 0 ≤ (halfFun z).im := by
        rw [(halfFun_re_im z).2, neg_nonneg]
        exact (re_bigonMap _).2 (by simpa using hi)
      rcases h1.eq_or_lt with h1 | h1
      · exact key (Complex.ext h0 h1.symm) _
      · rw [arg_eq_pi_div_two_iff.2 ⟨h0, h1⟩] at hp
        rwa [show Real.pi / 2 / 3 = Real.pi / 6 by ring] at hp

/-- The factors of the polygons: holomorphic maps without a zero inside, with values of small angle,
that send the right edge of the strip into the unit circle. -/
structure IsFactor (a : C(closedBall (0 : ℂ) 1, ℂ)) : Prop where
  diffContOnCl : DiffContOnCl ℂ (diskExtension a) (ball 0 1)
  ne_zero : ∀ z ∈ ball (0 : ℂ) 1, diskExtension a z ≠ 0
  mem_ray : ∀ z, ∃ θ : ℝ, |θ| ≤ Real.pi / 6 ∧ a z ∈ ray θ
  norm_eq_one : (‖a bottomPoint‖ = 1 ∧ ‖a topPoint‖ = 1) ∧ ∀ t, ‖stripArc a t 1‖ = 1

/-- The map onto a sector is one. -/
theorem isFactor_corner : IsFactor corner := by
  have he : EqOn (diskExtension corner) cornerFun (closedBall 0 1) := fun z hz =>
    StripDisc.diskExtension_apply hz
  refine ⟨?_, fun z hz h => ?_, fun z => ⟨_, ?_, cpow_third _⟩, ⟨?_, ?_⟩, fun t => ?_⟩
  · exact diffContOnCl_iff.2 (diffContOnCl_cornerFun.differentiableOn.congr fun z hz =>
      he (ball_subset_closedBall hz))
  · rw [he (ball_subset_closedBall hz), cornerFun, cpow_eq_zero_iff] at h
    rw [halfFun_eq_zero_iff.1 h.1] at hz
    simp at hz
  · have := abs_arg_le_pi_div_two_iff.2 (re_halfFun_nonneg z.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · exact (cornerFun_of_norm_eq_one (by simp [bottomPoint])).1 (by simp [bottomPoint])
  · exact (cornerFun_of_norm_eq_one (by simp [topPoint])).1 (by simp [topPoint])
  · exact (cornerFun_of_norm_eq_one (norm_stripPoint_edge t).2.1).1 (norm_stripPoint_edge t).2.2.le

variable {a b : C(closedBall (0 : ℂ) 1, ℂ)}

/-- Translates of factors are factors. -/
theorem IsFactor.translate (ha : IsFactor a) (τ : ℝ) : IsFactor (translate τ a) := by
  set c := -Real.tanh (Real.pi * τ / 2) with hc'
  have hc : |c| < 1 := by
    rw [hc', abs_neg]
    exact Real.abs_tanh_lt_one _
  have hm : ∀ z ∈ ball (0 : ℂ) 1, diskTranslationFun c z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (norm_diskTranslationFun_lt hc (mem_ball_zero_iff.1 hz))
  have he : EqOn (diskExtension (FloerAnalysis.translate τ a))
      (diskExtension a ∘ diskTranslationFun c) (ball 0 1) := fun z hz => by
    rw [StripDisc.diskExtension_apply (ball_subset_closedBall hz), Function.comp_apply,
      StripDisc.diskExtension_apply (ball_subset_closedBall (hm z hz))]
    rfl
  refine ⟨diffContOnCl_iff.2 ((ha.diffContOnCl.differentiableOn.comp
    (ModelDisk.differentiableOn_diskTranslationFun hc) hm).congr he), fun z hz => ?_,
    fun z => ha.mem_ray _, ⟨?_, ?_⟩, fun t => ?_⟩
  · rw [he hz]
    exact ha.ne_zero _ (hm z hz)
  · rw [(translate_bottom_top τ a).1]
    exact ha.norm_eq_one.1.1
  · rw [(translate_bottom_top τ a).2]
    exact ha.norm_eq_one.1.2
  · rw [stripArc_translate]
    exact ha.norm_eq_one.2 _

/-- So are constants of small angle. -/
theorem isFactor_const {θ : ℝ} (hθ : |θ| ≤ Real.pi / 6) :
    IsFactor (ContinuousMap.const _ (Complex.exp (θ * I))) := by
  have h1 := norm_exp_ofReal_mul_I θ
  have he : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) (Complex.exp (θ * I))) =
      fun _ => Complex.exp (θ * I) := funext fun z => by unfold diskExtension; split_ifs <;> rfl
  refine ⟨he ▸ diffContOnCl_const, fun z _ => he ▸ exp_ne_zero _, fun z => ⟨θ, hθ, ?_⟩,
    ⟨h1, h1⟩, fun t => h1⟩
  change Complex.exp (θ * I) = ‖Complex.exp (θ * I)‖ * Complex.exp (θ * I)
  rw [h1, ofReal_one, one_mul]

/-- The product of two factors. -/
theorem IsFactor.mul (ha : IsFactor a) (hb : IsFactor b) :
    DiffContOnCl ℂ (diskExtension (a * b)) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, diskExtension (a * b) z ≠ 0) ∧
        ((a * b) bottomPoint ∈ edges 0 ∧ (a * b) topPoint ∈ edges 0) ∧
          ∀ t, stripArc (a * b) t 1 ∈ edges 0 := by
  have he : diskExtension (a * b) = diskExtension a * diskExtension b := funext fun z => by
    rw [Pi.mul_apply]
    unfold diskExtension
    split_ifs <;> rfl
  have key : ∀ z, ‖a z‖ = 1 → ‖b z‖ = 1 → (a * b) z ∈ edges 0 := fun z h1 h2 => by
    have h3 : ‖(a * b) z‖ = 1 := by rw [ContinuousMap.mul_apply, norm_mul, h1, h2, one_mul]
    obtain ⟨θ, hθ, hz⟩ := ha.mem_ray z
    obtain ⟨θ', hθ', hz'⟩ := hb.mem_ray z
    refine ⟨h3, h3.symm.trans_le (norm_le_of_mem_ray ?_ (mul_mem_ray hz hz'))⟩
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨he ▸ ⟨ha.diffContOnCl.1.mul hb.diffContOnCl.1, ha.diffContOnCl.2.mul hb.diffContOnCl.2⟩,
    fun z hz => he ▸ mul_ne_zero (ha.ne_zero z hz) (hb.ne_zero z hz),
    ⟨key _ ha.norm_eq_one.1.1 hb.norm_eq_one.1.1, key _ ha.norm_eq_one.1.2 hb.norm_eq_one.1.2⟩,
    fun t => key _ (ha.norm_eq_one.2 t) (hb.norm_eq_one.2 t)⟩

end SlitSector

end Published5

end
