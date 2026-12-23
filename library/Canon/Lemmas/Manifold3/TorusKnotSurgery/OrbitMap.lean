/-
The space of orbits of a weighted circle action on the 3-sphere.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Knot.TorusPoint
import Mathlib.Topology.MetricSpace.Basic

/-!
# The orbit map of a weighted circle action on the 3-sphere

For coprime non-zero integers `a`, `b` the circle acts on the unit sphere of `ℂ²` by
`θ • (u, v) = (θ ^ a u, θ ^ b v)`. The map
`(u, v) ↦ (2 ‖u‖ ‖v‖ (u/‖u‖) ^ b (v/‖v‖) ^ (-a), ‖u‖² - ‖v‖²)` onto the unit sphere of `ℝ³` is
continuous and onto, and its point inverses are the orbits.

## Main results

* `Manifold3.WeightedAction.orbitMap`: the map.
* `Manifold3.WeightedAction.orbitMap_eq_iff`: its point inverses are the orbits.
* `Manifold3.WeightedAction.continuous_orbitMap`, `Manifold3.WeightedAction.orbitMap_surjective`.
-/

open Metric Filter Topology

noncomputable section

namespace Manifold3.WeightedAction

/-- The first complex coordinate of a point of the 3-sphere. -/
def fstCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩

/-- The second complex coordinate of a point of the 3-sphere. -/
def sndCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩

/-- The squares of the norms of the two coordinates add up to one. -/
theorem norm_sq_add_norm_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖fstCoord x‖ ^ 2 + ‖sndCoord x‖ ^ 2 = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [fstCoord, sndCoord, Complex.sq_norm, Complex.normSq_mk]
  linarith

/-- Two points of the 3-sphere with the same coordinates are equal. -/
theorem ext_coord {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h₁ : fstCoord x = fstCoord y)
    (h₂ : sndCoord x = sndCoord y) : x = y := by
  simp only [fstCoord, sndCoord, Complex.mk.injEq] at h₁ h₂
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A pair of complex numbers of square norms adding up to one, as a point of the 3-sphere. -/
def ofCoord (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[u.re, u.im, v.re, v.im], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith⟩

/-- The first coordinate of a point given by coordinates. -/
@[simp] theorem fstCoord_ofCoord (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    fstCoord (ofCoord u v h) = u := rfl

/-- The second coordinate of a point given by coordinates. -/
@[simp] theorem sndCoord_ofCoord (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    sndCoord (ofCoord u v h) = v := rfl

/-- The first coordinate is continuous. -/
theorem continuous_fstCoord : Continuous fstCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).comp continuous_subtype_val))

/-- The second coordinate is continuous. -/
theorem continuous_sndCoord : Continuous sndCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).comp continuous_subtype_val))

/-- The orbit relation of `θ • (u, v) = (θ ^ a u, θ ^ b v)`. -/
def IsOrbit (a b : ℤ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∃ θ : Circle, fstCoord y = (θ ^ a : Circle) * fstCoord x ∧
    sndCoord y = (θ ^ b : Circle) * sndCoord x

/-- The direction `z / ‖z‖` of a complex number, zero for `z = 0`. -/
def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The direction of a nonzero number has absolute value one. -/
theorem norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

/-- A rotation rotates the direction. -/
theorem dir_mul (w : Circle) (z : ℂ) : dir ((w : ℂ) * z) = (w : ℂ) * dir z := by
  rw [dir, dir, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- The first component of the orbit map: `2 ‖u‖ ‖v‖ (u/‖u‖) ^ b (v/‖v‖) ^ (-a)`. -/
def phase (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ((2 * (‖fstCoord x‖ * ‖sndCoord x‖) : ℝ) : ℂ) *
    (dir (fstCoord x) ^ b * dir (sndCoord x) ^ (-a))

/-- The second component of the orbit map: `‖u‖² - ‖v‖²`. -/
def height (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  ‖fstCoord x‖ ^ 2 - ‖sndCoord x‖ ^ 2

/-- The absolute value of the phase is `2 ‖u‖ ‖v‖`. -/
theorem norm_phase (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖phase a b x‖ = 2 * (‖fstCoord x‖ * ‖sndCoord x‖) := by
  rcases eq_or_ne (fstCoord x) 0 with hu | hu
  · simp [phase, hu]
  rcases eq_or_ne (sndCoord x) 0 with hv | hv
  · simp [phase, hv]
  rw [phase, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_dir hu, norm_dir hv, one_zpow,
    one_zpow, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The orbit map lands on the unit sphere. -/
theorem phase_sq_add_height_sq (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖phase a b x‖ ^ 2 + height x ^ 2 = 1 := by
  rw [norm_phase, height]
  linear_combination (‖fstCoord x‖ ^ 2 + ‖sndCoord x‖ ^ 2 + 1) * norm_sq_add_norm_sq x

/-- The orbit map of the action `θ • (u, v) = (θ ^ a u, θ ^ b v)` onto the unit sphere of `ℝ³`. -/
def orbitMap (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(phase a b x).re, (phase a b x).im, height x], by
    have h := phase_sq_add_height_sq a b x
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith⟩

/-- The phase is continuous. -/
theorem continuous_phase (a b : ℤ) : Continuous (phase a b) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : fstCoord x = 0 ∨ sndCoord x = 0
  · have h0 : phase a b x = 0 := by rcases h with h | h <;> simp [phase, h]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun y => 2 * (‖fstCoord y‖ * ‖sndCoord y‖))
      (fun y => (norm_phase a b y).le) ?_
    have hc : Continuous fun y => 2 * (‖fstCoord y‖ * ‖sndCoord y‖) :=
      continuous_const.mul (continuous_fstCoord.norm.mul continuous_sndCoord.norm)
    have := hc.tendsto x
    rcases h with h | h <;> simpa [h] using this
  · obtain ⟨hu, hv⟩ := not_or.1 h
    have hd : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, Continuous f → f x ≠ 0 →
        ∀ m : ℤ, ContinuousAt (fun y => dir (f y) ^ m) x := fun f hf hfx m =>
      ((hf.continuousAt.div (Complex.continuous_ofReal.comp hf.norm).continuousAt
        (by simpa using hfx))).zpow₀ m (Or.inl fun h0 => by simp [hfx] at h0)
    exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_fstCoord.norm.mul continuous_sndCoord.norm))).continuousAt.mul
        ((hd _ continuous_fstCoord hu b).mul (hd _ continuous_sndCoord hv (-a)))

/-- The orbit map is continuous. -/
theorem continuous_orbitMap (a b : ℤ) : Continuous (orbitMap a b) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Complex.continuous_re.comp (continuous_phase a b)
  · exact Complex.continuous_im.comp (continuous_phase a b)
  · exact (continuous_fstCoord.norm.pow 2).sub (continuous_sndCoord.norm.pow 2)

/-- Two points have one image exactly when their phases and heights agree. -/
theorem orbitMap_eq_iff_data {a b : ℤ} {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    orbitMap a b x = orbitMap a b y ↔ phase a b x = phase a b y ∧ height x = height y := by
  constructor
  · intro h
    have h' := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (z : EuclideanSpace ℝ (Fin 3))) h
    exact ⟨Complex.ext (congrArg (fun z => z 0) h') (congrArg (fun z => z 1) h'),
      congrArg (fun z => z 2) h'⟩
  · rintro ⟨h₁, h₂⟩
    simp only [orbitMap, h₁, h₂]

/-- The point inverses of the orbit map are the orbits. -/
theorem orbitMap_eq_iff {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    orbitMap a b x = orbitMap a b y ↔ IsOrbit a b x y := by
  rw [orbitMap_eq_iff_data]
  constructor
  · rintro ⟨hp, hh⟩
    have hx := norm_sq_add_norm_sq x
    have hy := norm_sq_add_norm_sq y
    have hu : ‖fstCoord y‖ = ‖fstCoord x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simp only [height] at hh; linarith)
    have hv : ‖sndCoord y‖ = ‖sndCoord x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simp only [height] at hh; linarith)
    rcases eq_or_ne (fstCoord x) 0 with hu0 | hu0
    · have hu1 : fstCoord y = 0 := by simpa [hu0] using hu
      have hv1 : ‖sndCoord x‖ = 1 := by
        nlinarith [norm_nonneg (sndCoord x), hx, (norm_eq_zero.2 hu0)]
      obtain ⟨θ, hθ⟩ := exists_zpow_eq hb
        (⟨sndCoord y / sndCoord x, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, hv, hv1, div_one])⟩ : Circle)
      refine ⟨θ, by rw [hu0, hu1, mul_zero], ?_⟩
      rw [hθ]
      exact (div_mul_cancel₀ _ (norm_ne_zero_iff.1 (by rw [hv1]; norm_num))).symm
    rcases eq_or_ne (sndCoord x) 0 with hv0 | hv0
    · have hv1 : sndCoord y = 0 := by simpa [hv0] using hv
      have hu1 : ‖fstCoord x‖ = 1 := by
        nlinarith [norm_nonneg (fstCoord x), hx, (norm_eq_zero.2 hv0)]
      obtain ⟨θ, hθ⟩ := exists_zpow_eq ha
        (⟨fstCoord y / fstCoord x, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, hu, hu1, div_one])⟩ : Circle)
      refine ⟨θ, ?_, by rw [hv0, hv1, mul_zero]⟩
      rw [hθ]
      exact (div_mul_cancel₀ _ hu0).symm
    let A : Circle := ⟨fstCoord y / fstCoord x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hu, div_self (norm_ne_zero_iff.2 hu0)])⟩
    let B : Circle := ⟨sndCoord y / sndCoord x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hv, div_self (norm_ne_zero_iff.2 hv0)])⟩
    have hA : fstCoord y = (A : ℂ) * fstCoord x := (div_mul_cancel₀ _ hu0).symm
    have hB : sndCoord y = (B : ℂ) * sndCoord x := (div_mul_cancel₀ _ hv0).symm
    have hAB : A ^ b * B ^ (-a) = 1 := by
      simp only [phase] at hp
      rw [hu, hv] at hp
      have hc : ((2 * (‖fstCoord x‖ * ‖sndCoord x‖) : ℝ) : ℂ) ≠ 0 := by
        have : 0 < 2 * (‖fstCoord x‖ * ‖sndCoord x‖) := by
          have := norm_pos_iff.2 hu0
          have := norm_pos_iff.2 hv0
          positivity
        exact_mod_cast this.ne'
      have hp' := (mul_left_cancel₀ hc hp).symm
      rw [hA, hB, dir_mul, dir_mul, mul_zpow, mul_zpow, mul_mul_mul_comm,
        mul_eq_right₀ (mul_ne_zero
          (zpow_ne_zero _ (fun h => by simpa [h] using norm_dir hu0))
          (zpow_ne_zero _ (fun h => by simpa [h] using norm_dir hv0))),
        ← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.coe_mul, Circle.coe_eq_one] at hp'
      exact hp'
    obtain ⟨m, n, hmn⟩ := hab
    have hAB' : A ^ b = B ^ a := by
      rwa [zpow_neg, mul_inv_eq_one] at hAB
    refine ⟨A ^ m * B ^ n, ?_, ?_⟩
    · rw [hA]
      congr 2
      calc A = A ^ (m * a + n * b) := by rw [hmn, zpow_one]
        _ = (A ^ m * B ^ n) ^ a := by
          rw [zpow_add, mul_zpow, mul_comm n b, zpow_mul, zpow_mul, hAB', ← zpow_mul, ← zpow_mul,
            mul_comm a n, zpow_mul, zpow_mul]
    · rw [hB]
      congr 2
      calc B = B ^ (m * a + n * b) := by rw [hmn, zpow_one]
        _ = (A ^ m * B ^ n) ^ b := by
          rw [zpow_add, mul_zpow, mul_comm m a, zpow_mul, zpow_mul, ← hAB', ← zpow_mul, ← zpow_mul,
            mul_comm b m, zpow_mul, zpow_mul]
  · rintro ⟨θ, h₁, h₂⟩
    have hθ : ((θ ^ a : Circle) : ℂ) ^ b * ((θ ^ b : Circle) : ℂ) ^ (-a) = 1 := by
      rw [← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.coe_mul, Circle.coe_eq_one, ← zpow_mul,
        ← zpow_mul, ← zpow_add]
      rw [show a * b + b * -a = 0 by ring, zpow_zero]
    constructor
    · simp only [phase, h₁, h₂, norm_mul, Circle.norm_coe, one_mul, dir_mul, mul_zpow]
      rw [mul_mul_mul_comm (((θ ^ a : Circle) : ℂ) ^ b), hθ, one_mul]
    · simp only [height, h₁, h₂, norm_mul, Circle.norm_coe, one_mul]

/-- The orbit map is onto. -/
theorem orbitMap_surjective {a b : ℤ} (hab : IsCoprime a b) :
    Function.Surjective (orbitMap a b) := by
  intro P
  set h : ℝ := (P : EuclideanSpace ℝ (Fin 3)) 2 with hh
  set z : ℂ := ⟨(P : EuclideanSpace ℝ (Fin 3)) 0, (P : EuclideanSpace ℝ (Fin 3)) 1⟩ with hz
  have hP : ‖z‖ ^ 2 + h ^ 2 = 1 := by
    have := mem_sphere_zero_iff_norm.1 P.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [hz, hh, Complex.sq_norm, Complex.normSq_mk]
    linarith
  have h1 : 0 ≤ (1 + h) / 2 := by nlinarith [sq_nonneg ‖z‖]
  have h2 : 0 ≤ (1 - h) / 2 := by nlinarith [sq_nonneg ‖z‖]
  set χ : Circle := if hz0 : z = 0 then 1 else ⟨dir z, mem_sphere_zero_iff_norm.2 (norm_dir hz0)⟩
  have hχ : ((‖z‖ : ℝ) : ℂ) * (χ : ℂ) = z := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz0
      have hχ' : χ = ⟨dir z, mem_sphere_zero_iff_norm.2 (norm_dir hz0)⟩ := dif_neg hz0
      rw [hχ']
      exact mul_div_cancel₀ _ hn
  obtain ⟨m, n, hmn⟩ := hab
  set r := Real.sqrt ((1 + h) / 2) with hr
  set s := Real.sqrt ((1 - h) / 2) with hs
  set α : Circle := χ ^ n
  set β : Circle := χ ^ (-m)
  have hsum : ‖(r : ℂ) * α‖ ^ 2 + ‖(s : ℂ) * β‖ ^ 2 = 1 := by
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, hr, hs,
      Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  refine ⟨ofCoord _ _ hsum, ?_⟩
  have hN₁ : ‖(r : ℂ) * α‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hN₂ : ‖(s : ℂ) * β‖ = s := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hrs : 2 * (r * s) = ‖z‖ := by
    refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, mul_pow, hr, hs, Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  have hphase : phase a b (ofCoord _ _ hsum) = z := by
    simp only [phase, fstCoord_ofCoord, sndCoord_ofCoord, hN₁, hN₂, hrs]
    rcases eq_or_ne z 0 with hz0 | hz0
    · simp [hz0]
    have hrs0 : r ≠ 0 ∧ s ≠ 0 := by
      constructor <;> intro h0 <;> simp [h0] at hrs <;> exact hz0 (by simpa using hrs.symm)
    have hd : ∀ (t : ℝ) (w : Circle), t ≠ 0 → 0 ≤ t → dir ((t : ℂ) * w) = w := by
      intro t w ht ht0
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      rw [dir, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact mul_div_cancel_left₀ _ this
    rw [hd r α hrs0.1 (Real.sqrt_nonneg _), hd s β hrs0.2 (Real.sqrt_nonneg _),
      ← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.coe_mul]
    have : α ^ b * β ^ (-a) = χ := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show n * b + -m * -a = 1 by linarith, zpow_one]
    rw [this, hχ]
  have hheight : height (ofCoord _ _ hsum) = h := by
    simp only [height, fstCoord_ofCoord, sndCoord_ofCoord]
    rw [hN₁, hN₂, hr, hs, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  refine Subtype.ext (PiLp.ext fun i => ?_)
  simp only [orbitMap, hphase, hheight]
  fin_cases i <;> rfl

end Manifold3.WeightedAction
