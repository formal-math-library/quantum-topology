/-
The powers of the twist about the separating section of the standard surface of genus two are
not homotopic to the identity.
-/
import Canon.Lemmas.Surface.GenusTwoSepTwist

/-!
# The separating twist of the standard surface of genus two has infinite order

The twist `Surface.SepTwist.twist` about the section `x = 0` of the standard surface of genus two
acts as the identity on the first homology, so that no map to the circle tells its powers from
the identity.  They are told apart by a map to the torus without a point.

The surface, folded onto its left half, maps to the torus by the angle `A` round the left hole
and the direction `B` of a height function, and no point goes to `(1, 1)`
(`Surface.GenusTwo.not_foldVec_heightVec_pos`).  The section of the surface by the plane `y = 0`
between the two holes is a loop `Surface.SepTwist.crossLoop` that crosses the tube of the twist
twice and along which `A = 1`.  Along its image under the `k`-th power of the twist the two
angles have logarithms `a` and `b`, and the loop `b - i a` in the plane turns `-k` times round
the origin (`Surface.SepTwist.degree_dirMap_planeLoop_log`).  A homotopy from the power of the
twist to the identity would lift to a homotopy, in the plane without the origin, from this loop
to a loop on a line (`Surface.SepTwist.exists_log_of_homotopy`,
`Surface.SepTwist.nullhomotopic_dirMap_planeLoop_of_const`), which does not turn round the
origin.

## Main results

* `Surface.SepTwist.not_homotopic_twist_pow`: no power `k ≠ 0` of the twist is homotopic to the
  identity.
* `Surface.SepTwist.not_isOfFinOrder_mk_twist`: the mapping class of the twist has infinite
  order.

This file contains lemmas only; the definitions are auxiliary constructions for them.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.SepTwist

open StandardModel Hyperelliptic HoleTwist

/-! ### The sign of the argument -/

/-- The argument of a complex number has the sign of its imaginary part: if the imaginary part
has the strict sign of `r`, so has the argument. -/
theorem arg_mul_pos {w : ℂ} {r : ℝ} (h : 0 < w.im * r) : 0 < Complex.arg w * r := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have him : w.im < 0 := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    exact mul_pos_of_neg_of_neg (Complex.arg_neg_iff.2 him) hr
  · rw [hr, mul_zero] at h
    exact absurd h (lt_irrefl _)
  · have him : 0 < w.im := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    exact mul_pos (GenusTwo.arg_pos_of_im_pos him) hr

/-- The argument of a complex number in the closed second quadrant, off the origin, is
positive. -/
theorem arg_pos_of_re_neg {w : ℂ} (hre : w.re < 0) (him : 0 ≤ w.im) : 0 < Complex.arg w := by
  rcases (Complex.arg_nonneg_iff.2 him).lt_or_eq with h | h
  · exact h
  · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).1 (not_le.2 hre)

/-! ### The two angles on the tube -/

/-- The folded position of a point of the tube. -/
theorem foldVec_tube (p : Circle × Icc (0 : ℝ) 1) :
    GenusTwo.foldVec (tube p) =
      ⟨1 / 2 - |abscissa p.2|, radius (abscissa p.2) * (p.1 : ℂ).re⟩ := rfl

/-- The height function of a point of the tube. -/
theorem heightVec_tube (p : Circle × Icc (0 : ℝ) 1) :
    GenusTwo.heightVec (tube p) =
      ⟨((|abscissa p.2| - 1 / 2) ^ 2 + (radius (abscissa p.2) * (p.1 : ℂ).re) ^ 2 - 1 / 36) -
        (1 - abscissa p.2 ^ 2 - (radius (abscissa p.2) * (p.1 : ℂ).re) ^ 2),
      radius (abscissa p.2) * (p.1 : ℂ).im *
        Real.sqrt (pair (abscissa p.2) (radius (abscissa p.2) * (p.1 : ℂ).re))⟩ := rfl

/-- On the tube the height function avoids the non-positive real axis. -/
theorem heightVec_tube_mem_slitPlane (p : Circle × Icc (0 : ℝ) 1) :
    GenusTwo.heightVec (tube p) ∈ Complex.slitPlane := by
  have hx := abscissa_sq_lt p.2
  have hρ := radius_pos hx
  have hρ2 := radius_sq hx
  have hs := Real.sqrt_pos.2 (pair_pos hx (radius (abscissa p.2) * (p.1 : ℂ).re))
  have hz := re_sq_add_im_sq p.1
  rw [heightVec_tube, Complex.mem_slitPlane_iff]
  by_cases him : (p.1 : ℂ).im = 0
  · left
    have hre : (p.1 : ℂ).re ^ 2 = 1 := by rw [him] at hz; linarith
    have habs : |abscissa p.2| ^ 2 = abscissa p.2 ^ 2 := sq_abs _
    have hlt : |abscissa p.2| < 1 / 3 := by
      have h0 := abs_nonneg (abscissa p.2)
      nlinarith
    change 0 < ((|abscissa p.2| - 1 / 2) ^ 2 + (radius (abscissa p.2) * (p.1 : ℂ).re) ^ 2 -
      1 / 36) - (1 - abscissa p.2 ^ 2 - (radius (abscissa p.2) * (p.1 : ℂ).re) ^ 2)
    rw [mul_pow, hre, mul_one, hρ2]
    nlinarith
  · right
    exact mul_ne_zero (mul_ne_zero hρ.ne' him) hs.ne'

/-- **The signs of the two angles on the tube.**  At the point of the tube at the angle `z` the
argument of the folded position has the sign of the real part of `z` and the argument of the
height function has the sign of the imaginary part of `z`. -/
theorem arg_mul_re_add_arg_mul_im_pos (p : Circle × Icc (0 : ℝ) 1) :
    0 < Complex.arg (GenusTwo.foldVec (tube p)) * (p.1 : ℂ).re +
      Complex.arg (GenusTwo.heightVec (tube p)) * (p.1 : ℂ).im := by
  have hx := abscissa_sq_lt p.2
  have hρ := radius_pos hx
  have hs := Real.sqrt_pos.2 (pair_pos hx (radius (abscissa p.2) * (p.1 : ℂ).re))
  have hz := re_sq_add_im_sq p.1
  have h1 : (p.1 : ℂ).re ≠ 0 →
      0 < Complex.arg (GenusTwo.foldVec (tube p)) * (p.1 : ℂ).re := fun hre => by
    refine arg_mul_pos ?_
    rw [foldVec_tube]
    change 0 < radius (abscissa p.2) * (p.1 : ℂ).re * (p.1 : ℂ).re
    have := mul_pos hρ (mul_self_pos.2 hre)
    linarith
  have h2 : (p.1 : ℂ).im ≠ 0 →
      0 < Complex.arg (GenusTwo.heightVec (tube p)) * (p.1 : ℂ).im := fun him => by
    refine arg_mul_pos ?_
    rw [heightVec_tube]
    change 0 < radius (abscissa p.2) * (p.1 : ℂ).im *
      Real.sqrt (pair (abscissa p.2) (radius (abscissa p.2) * (p.1 : ℂ).re)) * (p.1 : ℂ).im
    have := mul_pos (mul_pos hρ hs) (mul_self_pos.2 him)
    linarith
  by_cases hre : (p.1 : ℂ).re = 0
  · have him : (p.1 : ℂ).im ≠ 0 := by
      intro him
      rw [hre, him] at hz
      norm_num at hz
    rw [hre, mul_zero, zero_add]
    exact h2 him
  · by_cases him : (p.1 : ℂ).im = 0
    · rw [him, mul_zero, add_zero]
      exact h1 hre
    · exact add_pos (h1 hre) (h2 him)

/-! ### The powers of the twist -/

/-- On the tube, the `k`-th power of the twist is the twist of the annulus by `k` turns. -/
theorem twist_pow_tube (k : ℕ) (p : Circle × Icc (0 : ℝ) 1) :
    ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) (tube p) = tube (AnnulusTwist.twist k p) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, Nat.cast_zero, AnnulusTwist.twist_zero]
    rfl
  | succ k ih =>
    rw [pow_succ]
    change ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) ((twist : standard 2 ≃ₜ standard 2) (tube p)) = _
    rw [twist_tube, ih, Nat.cast_succ, AnnulusTwist.twist_add]
    rfl

/-- Off the tube, the powers of the twist are the identity. -/
theorem twist_pow_of_notMem (k : ℕ) {x : standard 2} (hx : x ∉ range tube) :
    ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    change ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) ((twist : standard 2 ≃ₜ standard 2) x) = _
    rw [twist_of_notMem hx, ih]

/-- The powers of the twist preserve the first coordinate. -/
theorem twist_pow_coord_zero (k : ℕ) (x : standard 2) :
    ((((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) x : standard 2) : EuclideanSpace ℝ (Fin 3)) 0 =
      (x : EuclideanSpace ℝ (Fin 3)) 0 := by
  by_cases hx : x ∈ range tube
  · obtain ⟨p, rfl⟩ := hx
    rw [twist_pow_tube, tube_coord_zero, tube_coord_zero]
    rfl
  · rw [twist_pow_of_notMem k hx]

/-! ### The loop across the tube -/

/-- The point of the section of the standard surface of genus two by the plane `y = 0`, between
the two holes, at the parameter `w`: the first coordinate is `Re w / 3`. -/
def crossParam (w : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(w : ℂ).re / 3, 0, (w : ℂ).im / 3 *
    Real.sqrt ((1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2))]

/-- The real part of a point of the unit circle has square at most `1`. -/
theorem re_sq_le_one (w : Circle) : (w : ℂ).re ^ 2 ≤ 1 := by
  have hz := re_sq_add_im_sq w
  nlinarith [sq_nonneg ((w : ℂ).im)]

/-- The factor under the square root in the third coordinate of the loop is positive. -/
theorem crossFactor_pos (w : Circle) :
    0 < (1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2) := by
  have h := re_sq_le_one w
  exact mul_pos (by nlinarith) (by nlinarith)

/-- The points of the loop lie on the standard surface of genus two. -/
theorem crossParam_mem (w : Circle) : crossParam w ∈ standard 2 := by
  rw [GenusTwo.mem_iff]
  have hz := re_sq_add_im_sq w
  change ((w : ℂ).im / 3 *
      Real.sqrt ((1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2))) ^ 2 =
    (1 - ((w : ℂ).re / 3) ^ 2 - (0 : ℝ) ^ 2) *
      ((((w : ℂ).re / 3 + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) *
        (((w : ℂ).re / 3 - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36))
  rw [mul_pow, Real.sq_sqrt (crossFactor_pos w).le]
  have him : (w : ℂ).im ^ 2 = 1 - (w : ℂ).re ^ 2 := by linarith
  rw [div_pow, him]
  ring

/-- The section of the standard surface of genus two by the plane `y = 0` between the two holes,
parametrised by the unit circle: a loop through both holes, which crosses the tube twice. -/
def crossLoop : C(Circle, standard 2) :=
  ⟨fun w => ⟨crossParam w, crossParam_mem w⟩,
    (GenusTwo.continuous_vec3 (by fun_prop) continuous_const (by fun_prop)).subtype_mk _⟩

/-- The first coordinate of a point of the loop. -/
theorem crossLoop_coord_zero (w : Circle) :
    (crossLoop w : EuclideanSpace ℝ (Fin 3)) 0 = (w : ℂ).re / 3 := rfl

/-- The second coordinate of a point of the loop. -/
theorem crossLoop_coord_one (w : Circle) : (crossLoop w : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl

/-- The third coordinate of a point of the loop. -/
theorem crossLoop_coord_two (w : Circle) :
    (crossLoop w : EuclideanSpace ℝ (Fin 3)) 2 = (w : ℂ).im / 3 *
      Real.sqrt ((1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2)) := rfl

/-- The height of a point of the loop. -/
theorem height_crossLoop (w : Circle) : height (crossLoop w) = 1 / 2 + 2 / 3 * (w : ℂ).re := by
  unfold height
  rw [crossLoop_coord_zero]
  ring

/-- The folded position along the loop lies on the positive real axis. -/
theorem foldVec_crossLoop (w : Circle) :
    GenusTwo.foldVec (crossLoop w) = ⟨1 / 2 - |(w : ℂ).re / 3|, 0⟩ := rfl

/-- Along the loop the real part of the height function is negative. -/
theorem heightVec_crossLoop_re (w : Circle) : (GenusTwo.heightVec (crossLoop w)).re < 0 := by
  change ((|(w : ℂ).re / 3| - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) -
    (1 - ((w : ℂ).re / 3) ^ 2 - (0 : ℝ) ^ 2) < 0
  have h := re_sq_le_one w
  have habs : |(w : ℂ).re / 3| ^ 2 = ((w : ℂ).re / 3) ^ 2 := sq_abs _
  have h0 := abs_nonneg ((w : ℂ).re / 3)
  nlinarith

/-- Along the loop the imaginary part of the height function is the third coordinate. -/
theorem heightVec_crossLoop_im (w : Circle) :
    (GenusTwo.heightVec (crossLoop w)).im = (w : ℂ).im / 3 *
      Real.sqrt ((1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2)) := rfl

/-- The point `i` of the unit circle. -/
def iC : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

/-- The point `i` of the unit circle, as a complex number. -/
theorem coe_iC : (iC : ℂ) = Complex.I := rfl

/-- The part of the loop with `|Re w| ≤ 3/4` lies in the tube. -/
theorem crossLoop_mem_range_tube {w : Circle} (hre : |(w : ℂ).re| ≤ 3 / 4) :
    crossLoop w ∈ range tube := by
  rw [mem_range_tube_iff, height_crossLoop]
  have := abs_le.1 hre
  constructor <;> linarith [this.1, this.2]

/-- The upper part of the loop with `|Re w| ≤ 3/4` is the line of the tube at the angle `i`. -/
theorem crossLoop_eq_tube_of_im_pos {w : Circle} (hre : |(w : ℂ).re| ≤ 3 / 4)
    (him : 0 < (w : ℂ).im) :
    ∃ t : Icc (0 : ℝ) 1, (t : ℝ) = 1 / 2 + 2 / 3 * (w : ℂ).re ∧ crossLoop w = tube (iC, t) := by
  obtain ⟨p, hp⟩ := crossLoop_mem_range_tube hre
  have hpol := polar_tube p
  rw [hp] at hpol
  have h2 : (p.2 : ℝ) = 1 / 2 + 2 / 3 * (w : ℂ).re := by
    rw [← height_crossLoop]
    exact (congrArg Prod.snd hpol).symm
  have hx : ((w : ℂ).re / 3) ^ 2 < 1 / 9 := by
    have := abs_le.1 hre
    nlinarith [this.1, this.2]
  have hs := Real.sqrt_pos.2 (pair_pos hx 0)
  have hc : 0 < (w : ℂ).im / 3 *
      Real.sqrt ((1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2)) *
        (Real.sqrt (pair ((w : ℂ).re / 3) 0))⁻¹ :=
    mul_pos (mul_pos (by linarith) (Real.sqrt_pos.2 (crossFactor_pos w))) (inv_pos.2 hs)
  have hvec : sepVector (crossLoop w) = (((w : ℂ).im / 3 *
      Real.sqrt ((1 - ((w : ℂ).re / 3) ^ 2) * (4 / 9 - ((w : ℂ).re / 3) ^ 2)) *
        (Real.sqrt (pair ((w : ℂ).re / 3) 0))⁻¹ : ℝ) : ℂ) * (iC : ℂ) := by
    rw [coe_iC]
    apply Complex.ext
    · change (0 : ℝ) = _
      simp
    · change (crossLoop w : EuclideanSpace ℝ (Fin 3)) 2 *
        (Real.sqrt (pair ((crossLoop w : EuclideanSpace ℝ (Fin 3)) 0)
          ((crossLoop w : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹ = _
      rw [crossLoop_coord_zero, crossLoop_coord_one, crossLoop_coord_two]
      simp
  have h1 : p.1 = iC := by
    have := (congrArg Prod.fst hpol).symm
    change p.1 = PlanarDomain.dir (sepVector (crossLoop w)) at this
    rw [this, hvec]
    exact PlanarDomain.dir_mul_coe hc iC
  refine ⟨p.2, h2, ?_⟩
  rw [← hp, ← h1]

/-- Where `|Re w| ≥ 1/4`, the powers of the twist fix the point of the loop: it lies off the
tube, or at a height where the twist turns by whole turns. -/
theorem twist_pow_crossLoop_of_le (k : ℕ) {w : Circle} (h : 1 / 4 ≤ |(w : ℂ).re|) :
    ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) (crossLoop w) = crossLoop w := by
  by_cases hx : crossLoop w ∈ range tube
  · obtain ⟨p, hp⟩ := hx
    have hp2 : (p.2 : ℝ) = 1 / 2 + 2 / 3 * (w : ℂ).re := by
      rw [← height_tube p, hp, height_crossLoop]
    rw [← hp, twist_pow_tube, AnnulusTwist.twist_apply]
    congr 1
    refine Prod.ext ?_ rfl
    change p.1 * Circle.exp (2 * Real.pi * (k : ℝ) * AnnulusTwist.profile p.2) = p.1
    rcases le_abs.1 h with h' | h'
    · rw [AnnulusTwist.profile_of_ge (by linarith), mul_one,
        show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, Circle.exp_two_pi_mul_int, mul_one]
    · rw [AnnulusTwist.profile_of_le (by linarith), mul_zero, Circle.exp_zero, mul_one]
  · exact twist_pow_of_notMem k hx

/-- The upper part of the image of the loop under a power of the twist, in the tube: the point
at the parameter `w` lies at the angle `i exp (2π i k ρ(t))` of the tube, `ρ` the profile of the
twist and `t` the height. -/
theorem twist_pow_crossLoop_of_im_pos (k : ℕ) {w : Circle} (hre : |(w : ℂ).re| ≤ 3 / 4)
    (him : 0 < (w : ℂ).im) :
    ∃ t : Icc (0 : ℝ) 1, (t : ℝ) = 1 / 2 + 2 / 3 * (w : ℂ).re ∧
      ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
        standard 2 ≃ₜ standard 2) (crossLoop w) =
          tube (iC * Circle.exp (2 * Real.pi * (k : ℝ) * AnnulusTwist.profile t), t) := by
  obtain ⟨t, ht, hw⟩ := crossLoop_eq_tube_of_im_pos hre him
  exact ⟨t, ht, by rw [hw, twist_pow_tube, AnnulusTwist.twist_apply]⟩

/-! ### Logarithms of the two angles along the twisted loop -/

/-- The argument of a continuous complex function is continuous on a set on which the function
avoids the non-positive real axis, except at points where it meets the negative real axis and
near which, within the set, its imaginary part is non-negative. -/
theorem continuousOn_arg_comp {Y : Type*} [TopologicalSpace Y] {g : Y → ℂ} {s : Set Y}
    (hg : ContinuousOn g s)
    (h : ∀ y ∈ s, g y ∈ Complex.slitPlane ∨
      ((g y).re < 0 ∧ (g y).im = 0 ∧ ∀ᶠ y' in nhdsWithin y s, 0 ≤ (g y').im)) :
    ContinuousOn (fun y => Complex.arg (g y)) s := by
  intro y hy
  rcases h y hy with h1 | ⟨hre, him, hev⟩
  · exact (Complex.continuousAt_arg h1).comp_continuousWithinAt (hg y hy)
  · have hw := Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre him
    have ht : Filter.Tendsto g (nhdsWithin y s) (nhdsWithin (g y) {z : ℂ | 0 ≤ z.im}) :=
      tendsto_nhdsWithin_iff.2 ⟨hg y hy, hev⟩
    exact hw.tendsto.comp ht

/-- The image of the loop across the tube under the `k`-th power of the twist. -/
def lam (k : ℕ) : C(Circle, standard 2) :=
  (((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
    standard 2 ≃ₜ standard 2) : C(standard 2, standard 2)).comp crossLoop

/-- The twisted loop, at a point. -/
theorem lam_apply (k : ℕ) (w : Circle) :
    lam k w = ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) (crossLoop w) := rfl

/-- Where `|Re w| ≥ 1/4` the twisted loop is the loop. -/
theorem lam_of_le (k : ℕ) {w : Circle} (h : 1 / 4 ≤ |(w : ℂ).re|) : lam k w = crossLoop w :=
  twist_pow_crossLoop_of_le k h

/-- Where `|Re w| ≤ 3/4` the twisted loop lies in the tube. -/
theorem lam_mem_range_tube (k : ℕ) {w : Circle} (hre : |(w : ℂ).re| ≤ 3 / 4) :
    lam k w ∈ range tube := by
  obtain ⟨p, hp⟩ := crossLoop_mem_range_tube hre
  exact ⟨AnnulusTwist.twist k p, by rw [lam_apply, ← hp, twist_pow_tube]⟩

/-- The real part of the folded position along the twisted loop. -/
theorem foldVec_lam_re (k : ℕ) (w : Circle) :
    (GenusTwo.foldVec (lam k w)).re = 1 / 2 - |(w : ℂ).re / 3| := by
  change 1 / 2 - |(lam k w : EuclideanSpace ℝ (Fin 3)) 0| = _
  rw [lam_apply, twist_pow_coord_zero, crossLoop_coord_zero]

/-- Along the twisted loop the folded position has positive real part. -/
theorem foldVec_lam_mem_slitPlane (k : ℕ) (w : Circle) :
    GenusTwo.foldVec (lam k w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [foldVec_lam_re]
  have h := re_sq_le_one w
  have h3 : |(w : ℂ).re / 3| ≤ 1 / 3 := by
    rw [abs_le]
    constructor <;> nlinarith
  linarith

/-- A logarithm of the angle round the left hole along the twisted loop: the argument of the
folded position. -/
def logA (k : ℕ) : C(Circle, ℝ) :=
  ⟨fun w => Complex.arg (GenusTwo.foldVec (lam k w)), continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w => GenusTwo.foldVec (lam k w)) (g := Complex.arg)
      (Complex.continuousAt_arg (foldVec_lam_mem_slitPlane k w))
      (GenusTwo.foldVec.continuous.comp (lam k).continuous).continuousAt⟩

/-- The logarithm `logA` is a logarithm of the angle round the left hole. -/
theorem exp_logA (k : ℕ) (w : Circle) :
    Circle.exp (logA k w) =
      GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero (lam k w) :=
  GenusTwo.exp_arg (GenusTwo.foldVec_ne_zero _)

/-- A point of the upper half of the circle with `|Re w| ≤ 3/4` has positive imaginary part. -/
theorem im_pos_of_abs_re_le {w : Circle} (hre : |(w : ℂ).re| ≤ 3 / 4) (him : 0 ≤ (w : ℂ).im) :
    0 < (w : ℂ).im := by
  have hz := re_sq_add_im_sq w
  have h := abs_le.1 hre
  rcases him.lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0] at hz
    nlinarith [h.1, h.2]

/-- On the upper half of the circle the argument of the height function along the twisted loop
is continuous. -/
theorem continuousOn_arg_heightVec_lam (k : ℕ) :
    ContinuousOn (fun w : Circle => Complex.arg (GenusTwo.heightVec (lam k w)))
      {w : Circle | 0 ≤ (w : ℂ).im} := by
  refine continuousOn_arg_comp
    (GenusTwo.heightVec.continuous.comp (lam k).continuous).continuousOn fun w hw => ?_
  have hw' : 0 ≤ (w : ℂ).im := hw
  by_cases hre : |(w : ℂ).re| ≤ 1 / 2
  · left
    obtain ⟨p, hp⟩ := lam_mem_range_tube k (w := w) (by linarith)
    rw [← hp]
    exact heightVec_tube_mem_slitPlane p
  · have hre' : 1 / 2 < |(w : ℂ).re| := not_le.1 hre
    have hlam := lam_of_le k (w := w) (by linarith)
    rcases hw'.lt_or_eq with him | him
    · left
      rw [hlam, Complex.mem_slitPlane_iff]
      right
      rw [heightVec_crossLoop_im]
      exact (mul_pos (by linarith) (Real.sqrt_pos.2 (crossFactor_pos w))).ne'
    · right
      refine ⟨by rw [hlam]; exact heightVec_crossLoop_re w,
        by rw [hlam, heightVec_crossLoop_im, ← him]; simp, ?_⟩
      have hopen : IsOpen {w' : Circle | 1 / 2 < |(w' : ℂ).re|} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hre')] with w' hT hN
      have hN' : 1 / 2 < |(w' : ℂ).re| := hN
      have hT' : 0 ≤ (w' : ℂ).im := hT
      rw [lam_of_le k (w := w') (by linarith), heightVec_crossLoop_im]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- On the lower half of the circle the argument of the conjugate of the height function along
the twisted loop is continuous. -/
theorem continuousOn_arg_conj_heightVec_lam (k : ℕ) :
    ContinuousOn (fun w : Circle =>
      Complex.arg ((starRingEnd ℂ) (GenusTwo.heightVec (lam k w))))
      {w : Circle | (w : ℂ).im ≤ 0} := by
  refine continuousOn_arg_comp (Complex.continuous_conj.comp
    (GenusTwo.heightVec.continuous.comp (lam k).continuous)).continuousOn fun w hw => ?_
  have hw' : (w : ℂ).im ≤ 0 := hw
  by_cases hre : |(w : ℂ).re| ≤ 1 / 2
  · left
    obtain ⟨p, hp⟩ := lam_mem_range_tube k (w := w) (by linarith)
    have h := heightVec_tube_mem_slitPlane p
    rw [hp, Complex.mem_slitPlane_iff] at h
    rw [Complex.mem_slitPlane_iff, Complex.conj_re, Complex.conj_im]
    exact h.imp id fun h2 h3 => h2 (neg_eq_zero.1 h3)
  · have hre' : 1 / 2 < |(w : ℂ).re| := not_le.1 hre
    have hlam := lam_of_le k (w := w) (by linarith)
    rcases hw'.lt_or_eq with him | him
    · left
      rw [hlam, Complex.mem_slitPlane_iff, Complex.conj_im, heightVec_crossLoop_im]
      right
      exact (neg_pos.2 (mul_neg_of_neg_of_pos (by linarith)
        (Real.sqrt_pos.2 (crossFactor_pos w)))).ne'
    · right
      refine ⟨by rw [hlam, Complex.conj_re]; exact heightVec_crossLoop_re w,
        by rw [hlam, Complex.conj_im, heightVec_crossLoop_im, him]; simp, ?_⟩
      have hopen : IsOpen {w' : Circle | 1 / 2 < |(w' : ℂ).re|} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hre')] with w' hT hN
      have hN' : 1 / 2 < |(w' : ℂ).re| := hN
      have hT' : (w' : ℂ).im ≤ 0 := hT
      rw [lam_of_le k (w := w') (by linarith), Complex.conj_im, heightVec_crossLoop_im]
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- A point of the circle on the real axis has `|Re w| ≥ 1/4`. -/
theorem quarter_le_abs_re_of_im_eq_zero {w : Circle} (him : (w : ℂ).im = 0) :
    1 / 4 ≤ |(w : ℂ).re| := by
  have hz := re_sq_add_im_sq w
  have h1 : |(w : ℂ).re| ^ 2 = 1 := by rw [sq_abs]; rw [him] at hz; linarith
  nlinarith [abs_nonneg ((w : ℂ).re)]

/-- At the two points of the circle on the real axis, the height function along the twisted loop
lies on the negative real axis. -/
theorem heightVec_lam_of_im_eq_zero (k : ℕ) {w : Circle} (him : (w : ℂ).im = 0) :
    (GenusTwo.heightVec (lam k w)).re < 0 ∧ (GenusTwo.heightVec (lam k w)).im = 0 := by
  rw [lam_of_le k (quarter_le_abs_re_of_im_eq_zero him)]
  exact ⟨heightVec_crossLoop_re w, by rw [heightVec_crossLoop_im, him]; simp⟩

/-- A logarithm of the direction of the height function along the twisted loop: its argument on
the upper half of the circle and `2π` minus the argument of its conjugate on the lower half. -/
def logB (k : ℕ) : C(Circle, ℝ) :=
  ⟨fun w => if 0 ≤ (w : ℂ).im then Complex.arg (GenusTwo.heightVec (lam k w))
      else 2 * Real.pi - Complex.arg ((starRingEnd ℂ) (GenusTwo.heightVec (lam k w))), by
    have him : Continuous fun w : Circle => (w : ℂ).im := by fun_prop
    refine continuous_if (fun w hw => ?_) ((continuousOn_arg_heightVec_lam k).mono ?_)
      ((continuousOn_const.sub (continuousOn_arg_conj_heightVec_lam k)).mono ?_)
    · have h0 : (0 : ℝ) = (w : ℂ).im := frontier_le_subset_eq continuous_const him hw
      obtain ⟨h1, h2⟩ := heightVec_lam_of_im_eq_zero k h0.symm
      rw [Complex.arg_eq_pi_iff.2 ⟨h1, h2⟩, Complex.arg_eq_pi_iff.2
        ⟨by rw [Complex.conj_re]; exact h1, by rw [Complex.conj_im, h2, neg_zero]⟩]
      ring
    · exact closure_minimal (fun w hw => hw) (isClosed_le continuous_const him)
    · exact closure_minimal (fun w hw => (not_le.1 hw).le) (isClosed_le him continuous_const)⟩

/-- The logarithm `logB` is a logarithm of the direction of the height function. -/
theorem exp_logB (k : ℕ) (w : Circle) :
    Circle.exp (logB k w) =
      GenusTwo.dirMap GenusTwo.heightVec GenusTwo.heightVec_ne_zero (lam k w) := by
  change Circle.exp (if 0 ≤ (w : ℂ).im then Complex.arg (GenusTwo.heightVec (lam k w))
    else 2 * Real.pi - Complex.arg ((starRingEnd ℂ) (GenusTwo.heightVec (lam k w)))) =
      Circle.ofNonzero ⟨GenusTwo.heightVec (lam k w), GenusTwo.heightVec_ne_zero _⟩
  split_ifs with h
  · exact GenusTwo.exp_arg _
  · have hne : (starRingEnd ℂ) (GenusTwo.heightVec (lam k w)) ≠ 0 := fun h0 =>
      GenusTwo.heightVec_ne_zero _ ((map_eq_zero _).1 h0)
    rw [sub_eq_add_neg, add_comm, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_neg,
      GenusTwo.exp_arg hne]
    apply Circle.ext
    rw [Circle.coe_inv_eq_conj]
    change (starRingEnd ℂ) ((starRingEnd ℂ) (GenusTwo.heightVec (lam k w)) /
      (‖(starRingEnd ℂ) (GenusTwo.heightVec (lam k w))‖ : ℂ)) =
        GenusTwo.heightVec (lam k w) / (‖GenusTwo.heightVec (lam k w)‖ : ℂ)
    rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.norm_conj]

/-! ### The model loop -/

/-- At the heights where `|Re w| ≥ 1/4` the twist by `k` turns rotates by whole turns. -/
theorem exp_profile_of_le (k : ℕ) {w : Circle} (h : 1 / 4 ≤ |(w : ℂ).re|) :
    Circle.exp (2 * Real.pi * (k : ℝ) * AnnulusTwist.profile (1 / 2 + 2 / 3 * (w : ℂ).re)) =
      1 := by
  rcases le_abs.1 h with h' | h'
  · rw [AnnulusTwist.profile_of_ge (by linarith), mul_one,
      show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, Circle.exp_two_pi_mul_int]
  · rw [AnnulusTwist.profile_of_le (by linarith), mul_zero, Circle.exp_zero]

/-- The model of the twisted loop: the loop of the circle which on the upper half circle turns
with the profile of the twist, `k` times in all, and which is constant on the lower half. -/
def model (k : ℕ) : C(Circle, Circle) :=
  ⟨fun w => if 0 ≤ (w : ℂ).im then
      Circle.exp (2 * Real.pi * (k : ℝ) * AnnulusTwist.profile (1 / 2 + 2 / 3 * (w : ℂ).re))
      else 1, by
    have him : Continuous fun w : Circle => (w : ℂ).im := by fun_prop
    have hre : Continuous fun w : Circle => (w : ℂ).re := by fun_prop
    have hprof := AnnulusTwist.contDiff_profile.continuous
    refine Continuous.if (fun w hw => ?_) (Circle.exp.continuous.comp (continuous_const.mul
      (hprof.comp (continuous_const.add (continuous_const.mul hre))))) continuous_const
    have h0 : (0 : ℝ) = (w : ℂ).im := frontier_le_subset_eq continuous_const him hw
    exact exp_profile_of_le k (quarter_le_abs_re_of_im_eq_zero h0.symm)⟩

/-- The model on the upper half circle. -/
theorem model_of_im_nonneg (k : ℕ) {w : Circle} (h : 0 ≤ (w : ℂ).im) :
    model k w = Circle.exp (2 * Real.pi * (k : ℝ) *
      AnnulusTwist.profile (1 / 2 + 2 / 3 * (w : ℂ).re)) :=
  if_pos h

/-- The model is `1` where `|Re w| ≥ 1/4`. -/
theorem model_of_le (k : ℕ) {w : Circle} (h : 1 / 4 ≤ |(w : ℂ).re|) : model k w = 1 := by
  by_cases him : 0 ≤ (w : ℂ).im
  · rw [model_of_im_nonneg k him, exp_profile_of_le k h]
  · exact if_neg him

/-- The model turns `-k` times. -/
theorem degree_model (k : ℕ) : Circle.degree (model k) = -(k : ℤ) := by
  have hpi := Real.pi_pos
  have hre : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ).re = Real.cos s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ).im = Real.sin s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hG : ContinuousOn (fun s : ℝ => 2 * Real.pi * (k : ℝ) *
      AnnulusTwist.profile (1 / 2 + 2 / 3 * Real.cos s)) (Icc 0 Real.pi) :=
    (continuous_const.mul (AnnulusTwist.contDiff_profile.continuous.comp
      (continuous_const.add (continuous_const.mul Real.continuous_cos)))).continuousOn
  refine degree_eq_neg_of_arc (a := 0) (b := Real.pi) hpi.le (by linarith) hG k
    (fun s hs => ?_) (fun s hs => ?_) ?_ ?_
  · rw [model_of_im_nonneg k (by rw [him]; exact Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2),
      hre]
  · have h2 : Real.sin s ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.2]) (by linarith [hs.1])
    by_cases h : 0 ≤ ((Circle.exp s : Circle) : ℂ).im
    · exact model_of_le k (quarter_le_abs_re_of_im_eq_zero
        (le_antisymm (by rw [him]; exact h2) h))
    · exact if_neg h
  · rw [Real.cos_zero, AnnulusTwist.profile_of_ge (by norm_num)]
    push_cast
    ring
  · rw [Real.cos_pi, AnnulusTwist.profile_of_le (by norm_num), mul_zero]

/-! ### The loop of the logarithms -/

/-- Along the twisted loop, the logarithms `(b, -a)` of the two angles make a positive scalar
product with the model. -/
theorem logB_mul_re_sub_logA_mul_im_pos (k : ℕ) (w : Circle) :
    0 < logB k w * (model k w : ℂ).re - logA k w * (model k w : ℂ).im := by
  by_cases him : 0 ≤ (w : ℂ).im
  · have hB : logB k w = Complex.arg (GenusTwo.heightVec (lam k w)) := if_pos him
    by_cases hre : 1 / 4 ≤ |(w : ℂ).re|
    · rw [model_of_le k hre, hB, lam_of_le k hre]
      simp only [Circle.coe_one, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero]
      refine arg_pos_of_re_neg (heightVec_crossLoop_re w) ?_
      rw [heightVec_crossLoop_im]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    · have hre' : |(w : ℂ).re| ≤ 3 / 4 := by linarith [not_le.1 hre]
      obtain ⟨t, ht, hw⟩ := twist_pow_crossLoop_of_im_pos k hre' (im_pos_of_abs_re_le hre' him)
      have hA : logA k w = Complex.arg (GenusTwo.foldVec (lam k w)) := rfl
      have hm : Circle.exp (2 * Real.pi * (k : ℝ) * AnnulusTwist.profile t) = model k w := by
        rw [model_of_im_nonneg k him, ht]
      rw [hm] at hw
      have key := arg_mul_re_add_arg_mul_im_pos (iC * model k w, t)
      have h1 : ((iC * model k w : Circle) : ℂ).re = -(model k w : ℂ).im := by
        rw [Circle.coe_mul, coe_iC]
        simp
      have h2 : ((iC * model k w : Circle) : ℂ).im = (model k w : ℂ).re := by
        rw [Circle.coe_mul, coe_iC]
        simp
      rw [h1, h2, ← hw, ← lam_apply] at key
      rw [hB, hA]
      linarith
  · have hm : model k w = 1 := if_neg him
    have hB : logB k w =
        2 * Real.pi - Complex.arg ((starRingEnd ℂ) (GenusTwo.heightVec (lam k w))) := if_neg him
    rw [hm, hB]
    simp only [Circle.coe_one, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero]
    linarith [Complex.arg_le_pi ((starRingEnd ℂ) (GenusTwo.heightVec (lam k w))), Real.pi_pos]

/-- The map to the plane with coordinates `(b, -a)`. -/
def planeLoop {Y : Type*} [TopologicalSpace Y] (a b : C(Y, ℝ)) : C(Y, ℂ) :=
  ⟨fun y => ⟨b y, -a y⟩,
    Complex.equivRealProdCLM.symm.continuous.comp (b.continuous.prodMk a.continuous.neg)⟩

/-- The first coordinate of the map to the plane. -/
theorem planeLoop_re {Y : Type*} [TopologicalSpace Y] (a b : C(Y, ℝ)) (y : Y) :
    (planeLoop a b y).re = b y := rfl

/-- The second coordinate of the map to the plane. -/
theorem planeLoop_im {Y : Type*} [TopologicalSpace Y] (a b : C(Y, ℝ)) (y : Y) :
    (planeLoop a b y).im = -a y := rfl

/-- If `a` and `b` are logarithms of the angle round the left hole and of the direction of the
height function along a map to the surface, then `(b, -a)` is not the origin. -/
theorem planeLoop_ne_zero {Y : Type*} [TopologicalSpace Y] {γ : C(Y, standard 2)}
    {a b : C(Y, ℝ)}
    (ha : ∀ y, Circle.exp (a y) =
      GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero (γ y))
    (hb : ∀ y, Circle.exp (b y) =
      GenusTwo.dirMap GenusTwo.heightVec GenusTwo.heightVec_ne_zero (γ y)) (y : Y) :
    planeLoop a b y ≠ 0 := by
  intro h
  have hb0 : b y = 0 := congrArg Complex.re h
  have ha0 : a y = 0 := neg_eq_zero.1 (congrArg Complex.im h)
  have hA := ha y
  have hB := hb y
  rw [ha0, Circle.exp_zero] at hA
  rw [hb0, Circle.exp_zero] at hB
  obtain ⟨e1, e2⟩ := GenusTwo.pos_of_ofNonzero_eq_one (GenusTwo.foldVec_ne_zero (γ y)) hA.symm
  obtain ⟨e3, e4⟩ := GenusTwo.pos_of_ofNonzero_eq_one (GenusTwo.heightVec_ne_zero (γ y)) hB.symm
  exact GenusTwo.not_foldVec_heightVec_pos (γ y) ⟨e1, e2, e3, e4⟩

/-- The loop of the logarithms along the twisted loop turns `-k` times round the origin. -/
theorem degree_dirMap_planeLoop_log (k : ℕ) :
    Circle.degree (GenusTwo.dirMap (planeLoop (logA k) (logB k))
      (planeLoop_ne_zero (γ := lam k) (exp_logA k) (exp_logB k))) = -(k : ℤ) := by
  rw [← degree_model k]
  have hmodel : GenusTwo.dirMap (⟨fun w : Circle => (model k w : ℂ), by fun_prop⟩ : C(Circle, ℂ))
      (fun w => (model k w).coe_ne_zero) = model k := by
    ext w
    change (model k w : ℂ) / ‖(model k w : ℂ)‖ = model k w
    rw [Circle.norm_coe]
    simp
  rw [← hmodel]
  refine Circle.degree_eq_of_homotopic (GenusTwo.dirMap_homotopic _ _ _ _ fun t w h => ?_)
  have h' : (1 - (t : ℝ)) • planeLoop (logA k) (logB k) w + (t : ℝ) • (model k w : ℂ) = 0 := h
  have key := logB_mul_re_sub_logA_mul_im_pos k w
  have hz := GenusTwo.re_sq_add_im_sq (model k w)
  have hre : (1 - (t : ℝ)) * logB k w + (t : ℝ) * (model k w : ℂ).re = 0 := by
    have := congrArg Complex.re h'
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, planeLoop_re] at this
    exact this
  have him : (1 - (t : ℝ)) * (-logA k w) + (t : ℝ) * (model k w : ℂ).im = 0 := by
    have := congrArg Complex.im h'
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, planeLoop_im] at this
    exact this
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hsum : (1 - (t : ℝ)) * (logB k w * (model k w : ℂ).re - logA k w * (model k w : ℂ).im) +
      (t : ℝ) = 0 := by
    linear_combination (model k w : ℂ).re * hre + (model k w : ℂ).im * him - (t : ℝ) * hz
  rcases ht0.lt_or_eq with h0 | h0
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) key.le]
  · rw [← h0] at hsum
    linarith

/-! ### Following a homotopy -/

/-- Logarithms of the two angles along a loop of the surface follow a homotopy of the loop, and
the loop of the plane which they make keeps its direction up to homotopy. -/
theorem exists_log_of_homotopy {γ₀ γ₁ : C(Circle, standard 2)} (H : γ₀.Homotopy γ₁)
    {a₀ b₀ : C(Circle, ℝ)}
    (ha₀ : ∀ w, Circle.exp (a₀ w) =
      GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero (γ₀ w))
    (hb₀ : ∀ w, Circle.exp (b₀ w) =
      GenusTwo.dirMap GenusTwo.heightVec GenusTwo.heightVec_ne_zero (γ₀ w)) :
    ∃ (a₁ b₁ : C(Circle, ℝ))
      (ha₁ : ∀ w, Circle.exp (a₁ w) =
        GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero (γ₁ w))
      (hb₁ : ∀ w, Circle.exp (b₁ w) =
        GenusTwo.dirMap GenusTwo.heightVec GenusTwo.heightVec_ne_zero (γ₁ w)),
      (GenusTwo.dirMap (planeLoop a₀ b₀) (planeLoop_ne_zero ha₀ hb₀)).Homotopic
        (GenusTwo.dirMap (planeLoop a₁ b₁) (planeLoop_ne_zero ha₁ hb₁)) := by
  let A : C(standard 2, Circle) := GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero
  let B : C(standard 2, Circle) := GenusTwo.dirMap GenusTwo.heightVec GenusTwo.heightVec_ne_zero
  let KA : C(unitInterval × Circle, Circle) := A.comp H.toContinuousMap
  let KB : C(unitInterval × Circle, Circle) := B.comp H.toContinuousMap
  have KA0 : ∀ w, KA (0, w) = Circle.exp (a₀ w) := fun w => by
    rw [ha₀]
    change A (H (0, w)) = A (γ₀ w)
    rw [H.apply_zero]
  have KB0 : ∀ w, KB (0, w) = Circle.exp (b₀ w) := fun w => by
    rw [hb₀]
    change B (H (0, w)) = B (γ₀ w)
    rw [H.apply_zero]
  let LA := Circle.isCoveringMap_exp.liftHomotopy KA a₀ KA0
  let LB := Circle.isCoveringMap_exp.liftHomotopy KB b₀ KB0
  have hLA : ∀ p, Circle.exp (LA p) = A (H.toContinuousMap p) := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts KA a₀ KA0) p
  have hLB : ∀ p, Circle.exp (LB p) = B (H.toContinuousMap p) := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts KB b₀ KB0) p
  have hLA0 : ∀ w, LA (0, w) = a₀ w := Circle.isCoveringMap_exp.liftHomotopy_zero KA a₀ KA0
  have hLB0 : ∀ w, LB (0, w) = b₀ w := Circle.isCoveringMap_exp.liftHomotopy_zero KB b₀ KB0
  let a₁ : C(Circle, ℝ) := LA.comp ⟨fun w => (1, w), by fun_prop⟩
  let b₁ : C(Circle, ℝ) := LB.comp ⟨fun w => (1, w), by fun_prop⟩
  have ha₁ : ∀ w, Circle.exp (a₁ w) = A (γ₁ w) := fun w => by
    change Circle.exp (LA (1, w)) = A (γ₁ w)
    rw [hLA]
    change A (H (1, w)) = A (γ₁ w)
    rw [H.apply_one]
  have hb₁ : ∀ w, Circle.exp (b₁ w) = B (γ₁ w) := fun w => by
    change Circle.exp (LB (1, w)) = B (γ₁ w)
    rw [hLB]
    change B (H (1, w)) = B (γ₁ w)
    rw [H.apply_one]
  refine ⟨a₁, b₁, ha₁, hb₁, ?_⟩
  have hW := planeLoop_ne_zero (γ := H.toContinuousMap) (a := LA) (b := LB) hLA hLB
  have key := GenusTwo.dirMap_homotopic_of_family (planeLoop LA LB) hW
  have e₀ : GenusTwo.dirMap ((planeLoop LA LB).comp ⟨fun y => (0, y), by fun_prop⟩)
      (fun y => hW _) = GenusTwo.dirMap (planeLoop a₀ b₀) (planeLoop_ne_zero ha₀ hb₀) := by
    ext w
    change (planeLoop LA LB (0, w)) / ‖planeLoop LA LB (0, w)‖ =
      (planeLoop a₀ b₀ w) / ‖planeLoop a₀ b₀ w‖
    have : planeLoop LA LB (0, w) = planeLoop a₀ b₀ w := by
      change (⟨LB (0, w), -LA (0, w)⟩ : ℂ) = ⟨b₀ w, -a₀ w⟩
      rw [hLA0, hLB0]
    rw [this]
  have e₁ : GenusTwo.dirMap ((planeLoop LA LB).comp ⟨fun y => (1, y), by fun_prop⟩)
      (fun y => hW _) = GenusTwo.dirMap (planeLoop a₁ b₁) (planeLoop_ne_zero ha₁ hb₁) := rfl
  rwa [e₀, e₁] at key

/-- Along the loop across the tube the angle round the left hole is `1`. -/
theorem dirMap_foldVec_crossLoop (w : Circle) :
    GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero (crossLoop w) = 1 := by
  have h := re_sq_le_one w
  have h3 : |(w : ℂ).re / 3| ≤ 1 / 3 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hpos : (0 : ℝ) < 1 / 2 - |(w : ℂ).re / 3| := by linarith
  have hval : GenusTwo.foldVec (crossLoop w) = ((1 / 2 - |(w : ℂ).re / 3| : ℝ) : ℂ) := by
    rw [foldVec_crossLoop]
    apply Complex.ext <;> simp
  apply Circle.ext
  rw [GenusTwo.coe_dirMap, hval, Complex.norm_real, Real.norm_of_nonneg hpos.le, Circle.coe_one]
  exact div_self (by exact_mod_cast hpos.ne')

/-- If the first logarithm is constant, the loop `(b, -a)` of the logarithms of the two angles
along a loop of the surface lies on a line, and its direction is null-homotopic. -/
theorem nullhomotopic_dirMap_planeLoop_of_const {γ : C(Circle, standard 2)}
    {a b : C(Circle, ℝ)}
    (ha : ∀ w, Circle.exp (a w) =
      GenusTwo.dirMap GenusTwo.foldVec GenusTwo.foldVec_ne_zero (γ w))
    (hb : ∀ w, Circle.exp (b w) =
      GenusTwo.dirMap GenusTwo.heightVec GenusTwo.heightVec_ne_zero (γ w))
    (hconst : ∀ w, a w = a 1) :
    (GenusTwo.dirMap (planeLoop a b) (planeLoop_ne_zero ha hb)).Nullhomotopic := by
  have hne := planeLoop_ne_zero ha hb
  refine GenusTwo.nullhomotopic_of_homotopic
    (GenusTwo.dirMap_homotopic (planeLoop a b) (ContinuousMap.const Circle (planeLoop a b 1))
      hne (fun _ => hne 1) fun t w h => ?_)
    (GenusTwo.dirMap_const_nullhomotopic (planeLoop a b 1) (hne 1))
  have h' : (1 - (t : ℝ)) • planeLoop a b w + (t : ℝ) • planeLoop a b 1 = 0 := h
  have hre : (1 - (t : ℝ)) * b w + (t : ℝ) * b 1 = 0 := by
    have := congrArg Complex.re h'
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, planeLoop_re] at this
    exact this
  have him : (1 - (t : ℝ)) * (-a w) + (t : ℝ) * (-a 1) = 0 := by
    have := congrArg Complex.im h'
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, planeLoop_im] at this
    exact this
  -- the constant value of `a` vanishes
  have ha0 : ∀ w', a w' = 0 := fun w' => by
    rw [hconst w'] at *
    rw [hconst w] at him
    linarith
  -- so `b` does not vanish, and has a constant sign
  have hb0 : ∀ w', b w' ≠ 0 := fun w' h0 => hne w' (by
    change (⟨b w', -a w'⟩ : ℂ) = 0
    rw [h0, ha0 w', neg_zero]
    rfl)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine GenusTwo.combo_ne_zero t ?_ hre
  rcases lt_or_gt_of_ne (hb0 w) with hw | hw
  · rcases lt_or_gt_of_ne (hb0 1) with h1 | h1
    · exact Or.inr ⟨hw, h1⟩
    · obtain ⟨ξ, hξ⟩ := intermediate_value_univ w 1 b.continuous ⟨hw.le, h1.le⟩
      exact absurd hξ (hb0 ξ)
  · rcases lt_or_gt_of_ne (hb0 1) with h1 | h1
    · obtain ⟨ξ, hξ⟩ := intermediate_value_univ 1 w b.continuous ⟨h1.le, hw.le⟩
      exact absurd hξ (hb0 ξ)
    · exact Or.inl ⟨hw, h1⟩

/-! ### The powers of the twist -/

/-- **No power `k ≠ 0` of the twist about the separating section of the standard surface of
genus two is homotopic to the identity**: it carries the loop across the tube, along which the
angle round the left hole is constant, to a loop along which the logarithms of the two angles
turn `-k` times round the origin. -/
theorem not_homotopic_twist_pow {k : ℕ} (hk : k ≠ 0) :
    ¬ (((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) : C(standard 2, standard 2)).Homotopic
        (ContinuousMap.id (standard 2)) := by
  intro h
  have h1 : (lam k).Homotopic crossLoop := by
    have := h.comp (ContinuousMap.Homotopic.refl crossLoop)
    rwa [ContinuousMap.id_comp] at this
  obtain ⟨H⟩ := h1
  obtain ⟨a₁, b₁, ha₁, hb₁, hhom⟩ := exists_log_of_homotopy H (exp_logA k) (exp_logB k)
  have hconst : ∀ w, a₁ w = a₁ 1 := GenusTwo.eq_of_exp_eq a₁.continuous fun w => by
    rw [ha₁, ha₁, dirMap_foldVec_crossLoop, dirMap_foldVec_crossLoop]
  obtain ⟨c, hc⟩ := nullhomotopic_dirMap_planeLoop_of_const ha₁ hb₁ hconst
  have hdeg := Circle.degree_eq_of_homotopic (hhom.trans hc)
  rw [degree_dirMap_planeLoop_log, Circle.degree_const] at hdeg
  exact hk (by exact_mod_cast neg_eq_zero.1 hdeg)

/-- No power `k ≠ 0` of the mapping class of the twist about the separating section of the
standard surface of genus two is trivial. -/
theorem mk_twist_pow_ne_one {k : ℕ} (hk : k ≠ 0) :
    (QuotientGroup.mk twist : Mod (standardOrientation 2) (∅ : Set (standard 2))) ^ k ≠ 1 := by
  intro h
  rw [← QuotientGroup.mk_pow] at h
  have h1 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup (standardOrientation 2) ∅)
      ((twist ^ k : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
        standard 2 ≃ₜ standard 2) 1 := (QuotientGroup.eq_one_iff _).1 h
  exact not_homotopic_twist_pow hk h1.homotopic

/-- **The mapping class of the twist about the separating section of the standard surface of
genus two has infinite order.** -/
theorem not_isOfFinOrder_mk_twist :
    ¬ IsOfFinOrder (QuotientGroup.mk twist : Mod (standardOrientation 2) (∅ : Set (standard 2))) :=
  fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact mk_twist_pow_ne_one hn.ne' h1

end Surface.SepTwist
