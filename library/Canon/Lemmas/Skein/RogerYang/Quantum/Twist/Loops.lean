/-
The loop of the first smoothing of a turned resolution is the loop of a relation.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Smoothings

/-!
# The loop of the smoothing is a loop of a relation

The loop which splits off a turned resolution lies near the axis.  On the side `1` it moves to a
flat ring around the axis in a small puncture ball, on the side `-1` to a flat ring in a small
ball off the axis, and the link does not meet these balls.

## Main statements

* `Skein.RogerYang.Quantum.isLoopBand_innerLoop`.
* `Skein.RogerYang.Quantum.exists_punctureLoopUnion`, `exists_trivialLoopUnion`.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten RibbonSurgery Merge

/-- The tube around the axis inside the radius of the crossing. -/
def loopRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ^ 2 + q 1 ^ 2 < (1 / 2 - crossScale / 2) ^ 2}

theorem polarAt_mem_loopRegion {r z : ℝ} (hr : 0 < r) (hr' : r < 1 / 2 - crossScale / 2)
    (hz : |z| ≤ 3) (a : ℝ) : polarAt r a z ∈ loopRegion ∩ standardBall := by
  refine ⟨?_, polarAt_mem_standardBall ?_ hz a⟩
  · show polarAt r a z 0 ^ 2 + polarAt r a z 1 ^ 2 < _
    rw [polarAt_sq]
    exact pow_lt_pow_left₀ hr' hr.le two_ne_zero
  · rw [abs_of_pos hr]
    have := crossScale_pos
    linarith

/-- The loop is a loop band in the tube. -/
theorem isLoopBand_innerLoop {e : ℝ} (he : |e| = 1) :
    IsLoopBand (loopRegion ∩ standardBall) (innerLoop e) := by
  have hp : (29 / 64 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  refine ((isHump_loop he).isArch (by rw [abs_neg, he]) hp).isLoopBand rfl contDiff_loopHeight
    (fun x z a hz => ?_) periodic_loopRadius ?_ periodic_loopHeight
  · have h := loopRadius_mem x
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_loopHeight_le x)
    obtain ⟨z1, z2⟩ := abs_le.1 hz
    have hc := crossScale_pos
    have := polarAt_mem_loopRegion (z := z) h.1 (by linarith [h.2])
      (abs_le.2 ⟨by linarith, by linarith⟩) a
    exact ⟨this, this.2⟩
  · rcases abs_eq_one_iff he with rfl | rfl
    · exact ⟨-1, fun x => by rw [loopAngle_add_one, loopShift]; push_cast; ring⟩
    · exact ⟨0, fun x => by rw [loopAngle_add_one, loopShift]; push_cast; ring⟩

/-! ### The ring -/

/-- The standing circle of radius `3 / 2`, laid flat by the amount `μ`, run through clockwise
from the angle `c`. -/
def tiltRing (c μ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (3 / 2 + μ * p.2 / 2) (c - 2 * π * p.1) ((1 - μ) * (2 * p.2))

theorem contDiff_tiltRing (c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => tiltRing c (familyTime q.1) q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => familyTime q.1 :=
    contDiff_familyTime.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact contDiff_polarAt ((contDiff_const (c := (3 / 2 : ℝ))).add ((h0.mul h2).div_const 2))
    ((contDiff_const (c := c)).sub ((contDiff_const (c := 2 * π)).mul h1))
    (((contDiff_const (c := (1 : ℝ))).sub h0).mul ((contDiff_const (c := (2 : ℝ))).mul h2))

theorem tiltRing_radius_mem {μ t : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    3 / 2 + μ * t / 2 ∈ Icc (1 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem isLoopBand_tiltRing (c : ℝ) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    IsLoopBand standardBall (tiltRing c μ) := by
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 / 2 + μ * p.2 / 2 :=
    contDiff_const.add ((contDiff_const.mul contDiff_snd).div_const 2)
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => c - 2 * π * p.1 :=
    contDiff_const.sub (contDiff_const.mul contDiff_fst)
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - μ) * (2 * p.2) :=
    contDiff_const.mul (contDiff_const.mul contDiff_snd)
  have hpos : ∀ {t : ℝ}, |t| ≤ 1 → 0 < 3 / 2 + μ * t / 2 := fun ht => by
    linarith [(tiltRing_radius_mem hμ ht).1]
  refine ⟨contDiff_polarAt hR hA hZ, fun x t => ?_, fun x t ht => ?_,
    fun x t x' t' ht ht' h => ?_, fun x t ht => ?_, fun x t ht => polarAt_ne_axis (hpos ht) _ _⟩
  · simp only [tiltRing]
    rw [show c - 2 * π * (x + 1) = c - 2 * π * x + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      polarAt_add_two_pi]
  · obtain ⟨r1, r2⟩ := tiltRing_radius_mem hμ ht
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    have h : tiltRing c μ (x, t) ∈ standardBall :=
      polarAt_mem_standardBall (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by nlinarith [hμ.1, hμ.2], by nlinarith [hμ.1, hμ.2]⟩) _
    exact ⟨h, h⟩
  · obtain ⟨hr, hz, k, hk⟩ := polarAt_eq_imp (hpos ht) (hpos ht') h
    simp only at hr hz hk
    refine ⟨?_, -k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by push_cast; linarith)⟩
    rcases eq_or_ne μ 1 with rfl | h1
    · linarith
    · exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
        (mul_left_cancel₀ (sub_ne_zero.2 h1.symm) hz)
  · refine injective_fderiv_polarAt hR hA hZ (hpos ht) fun w e0 e1 e2 => ?_
    have d0 : HasFDerivAt (fun p : ℝ × ℝ => 3 / 2 + μ * p.2 / 2)
        ((μ / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
      rw [show (fun p : ℝ × ℝ => 3 / 2 + μ * p.2 / 2) = fun p => 3 / 2 + μ / 2 * p.2 from
        funext fun p => by ring]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (μ / 2)).const_add (3 / 2)
    have d1 : HasFDerivAt (fun p : ℝ × ℝ => c - 2 * π * p.1)
        (-((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (x, t) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (2 * π)).const_sub c
    have d2 : HasFDerivAt (fun p : ℝ × ℝ => (1 - μ) * (2 * p.2))
        ((1 - μ) • ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, t) :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (2 : ℝ))).const_mul (1 - μ)
    rw [d0.fderiv] at e0
    rw [d1.fderiv] at e1
    rw [d2.fderiv] at e2
    simp [pi_ne_zero] at e0 e1 e2
    refine Prod.ext e1 ?_
    show w.2 = 0
    rcases e0 with e0 | e0
    · rcases e2 with e2 | e2
      · linarith
      · exact e2
    · exact e0

theorem image_tiltRing_one (c : ℝ) :
    tiltRing c 1 '' (univ ×ˢ Icc (-1 : ℝ) 1) = standardAnnulus := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    have h := polarAt_sq (3 / 2 + t / 2) (c - 2 * π * x) 0
    simp only [tiltRing, sub_self, zero_mul, one_mul]
    refine ⟨rfl, ?_, ?_⟩ <;> rw [← sq, ← sq, h] <;> nlinarith [ht.1, ht.2]
  · rintro ⟨hz, h1, h2⟩
    set z : ℂ := ⟨q 0, q 1⟩
    have hsq : ‖z‖ * ‖z‖ = q 0 * q 0 + q 1 * q 1 := by
      rw [← sq, Complex.sq_norm, Complex.normSq_mk]
    have hn1 : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    have hn2 : ‖z‖ ≤ 2 := by nlinarith [norm_nonneg z]
    refine ⟨((c - z.arg) / (2 * π), 2 * (‖z‖ - 3 / 2)), ⟨trivial, by linarith, by linarith⟩, ?_⟩
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    simp only [tiltRing, sub_self, zero_mul, one_mul, mul_div_cancel₀ _ hπ, sub_sub_cancel,
      show (3 / 2 : ℝ) + 2 * (‖z‖ - 3 / 2) / 2 = ‖z‖ by ring]
    ext k
    fin_cases k
    · simp [Complex.norm_mul_cos_arg, z]
    · simp [Complex.norm_mul_sin_arg, z]
    · simpa using hz.symm

/-! ### The two small balls -/

/-- The whole space mapped into a small ball on the axis. -/
def tubeSquash (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[compressLine 1 (q 0) / 10, compressLine 1 (q 1) / 10, compressLine 1 (q 2) / 8]

/-- The whole space mapped into a small ball off the axis. -/
def sideSquash (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (1 / 4 + compressLine 1 (q 0) / 32) (loopBase (-1) + compressLine 1 (q 1) / 32)
    (compressLine 1 (q 2) / 8)

theorem contDiff_tubeSquash : ContDiff ℝ ∞ tubeSquash := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [tubeSquash, Function.comp_def] using
      ((contDiff_compressLine 1).comp (hk 0)).div_const 10
  · simpa [tubeSquash, Function.comp_def] using
      ((contDiff_compressLine 1).comp (hk 1)).div_const 10
  · simpa [tubeSquash, Function.comp_def] using
      ((contDiff_compressLine 1).comp (hk 2)).div_const 8

theorem contDiff_sideSquash : ContDiff ℝ ∞ sideSquash := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  exact contDiff_polarAt
    (contDiff_const.add (((contDiff_compressLine 1).comp (hk 0)).div_const 32))
    (contDiff_const.add (((contDiff_compressLine 1).comp (hk 1)).div_const 32))
    (((contDiff_compressLine 1).comp (hk 2)).div_const 8)

theorem strictMono_compressLine_one : StrictMono (compressLine 1) :=
  strictMono_of_deriv_pos (deriv_compressLine_pos one_pos)

theorem compressLine_one_eq_zero_iff {t : ℝ} : compressLine 1 t = 0 ↔ t = 0 := by
  have h : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by norm_num)
  exact ⟨fun e => strictMono_compressLine_one.injective (e.trans h.symm), fun e => e ▸ h⟩

theorem tubeSquash_injective : Injective tubeSquash := by
  intro p q h
  have h0 := congrArg (fun r => r 0) h
  have h1 := congrArg (fun r => r 1) h
  have h2 := congrArg (fun r => r 2) h
  simp [tubeSquash, strictMono_compressLine_one.injective.eq_iff] at h0 h1 h2
  ext i
  fin_cases i <;> simp [h0, h1, h2]

theorem sideSquash_radius_mem (t : ℝ) :
    1 / 4 + compressLine 1 t / 32 ∈ Ioo (0 : ℝ) (1 / 2 - crossScale / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos t)
  rw [crossScale]
  constructor <;> linarith

theorem sideSquash_injective : Injective sideSquash := by
  intro p q h
  obtain ⟨e0, e2, k, e1⟩ := polarAt_eq_imp (sideSquash_radius_mem _).1
    (sideSquash_radius_mem _).1 h
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos (p 1))
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos (q 1))
  have h3 := pi_gt_three
  have k1 : -1 < (k : ℝ) := by nlinarith
  have k2 : (k : ℝ) < 1 := by nlinarith
  have k1' : -1 < k := by exact_mod_cast k1
  have k2' : k < 1 := by exact_mod_cast k2
  obtain rfl : k = 0 := by omega
  push_cast at e1
  have f0 : compressLine 1 (p 0) = compressLine 1 (q 0) := by linarith
  have f1 : compressLine 1 (p 1) = compressLine 1 (q 1) := by linarith
  have f2 : compressLine 1 (p 2) = compressLine 1 (q 2) := by linarith
  rw [strictMono_compressLine_one.injective.eq_iff] at f0 f1 f2
  ext i
  fin_cases i <;> simp [f0, f1, f2]

theorem tubeSquash_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    tubeSquash q ∈ loopRegion ∩ standardBall := by
  have h := fun i => abs_le.1 (hq i)
  have he : tubeSquash q = !₂[q 0 / 10, q 1 / 10, q 2 / 8] := by
    simp [tubeSquash, compressLine_of_abs_le one_pos (hq _)]
  rw [he]
  refine ⟨?_, fun i => ?_⟩
  · simp [loopRegion, crossScale]
    nlinarith [h 0, h 1, sq_nonneg (q 0), sq_nonneg (q 1)]
  · obtain ⟨a0, b0⟩ := h 0
    obtain ⟨a1, b1⟩ := h 1
    obtain ⟨a2, b2⟩ := h 2
    fin_cases i <;> simp [abs_le] <;> constructor <;> linarith

theorem sideSquash_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    sideSquash q ∈ loopRegion ∩ standardBall := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hq 2)
  refine polarAt_mem_loopRegion (sideSquash_radius_mem _).1 (sideSquash_radius_mem _).2 ?_ _
  rw [compressLine_of_abs_le one_pos (hq 2), abs_le]
  constructor <;> linarith

theorem tubeSquash_axis (q : EuclideanSpace ℝ (Fin 3)) :
    tubeSquash q 0 = 0 ∧ tubeSquash q 1 = 0 ↔ q 0 = 0 ∧ q 1 = 0 := by
  simp [tubeSquash, compressLine_one_eq_zero_iff]

theorem sideSquash_ne_axis (q : EuclideanSpace ℝ (Fin 3)) :
    ¬(sideSquash q 0 = 0 ∧ sideSquash q 1 = 0) :=
  polarAt_ne_axis (sideSquash_radius_mem _).1 _ _

theorem preserves_tubeSquash :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      tubeSquash := by
  intro x
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hl : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => compressLine 1 (y i))
      (deriv (compressLine 1) (x i) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := fun i =>
    (((contDiff_compressLine 1).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt
      (f := fun y : EuclideanSpace ℝ (Fin 3) => y i) x (hp i)
  have hd : HasFDerivAt tubeSquash (fderiv ℝ tubeSquash x) x :=
    (contDiff_tubeSquash.differentiable (by simp) x).hasFDerivAt
  have g : ∀ (i : Fin 3) (b : ℝ), (∀ y, tubeSquash y i = b⁻¹ * compressLine 1 (y i)) →
      ∀ w, fderiv ℝ tubeSquash x w i = b⁻¹ * (deriv (compressLine 1) (x i) * w i) := by
    intro i b hb w
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).unique
      (((hl i).const_mul b⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall hb))
    simpa using DFunLike.congr_fun this w
  have g0 := g 0 10 fun y => by simp [tubeSquash, div_eq_inv_mul]
  have g1 := g 1 10 fun y => by simp [tubeSquash, div_eq_inv_mul]
  have g2 := g 2 8 fun y => by simp [tubeSquash, div_eq_inv_mul]
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, g0, g1, g2]
  simp
  have h := fun i : Fin 3 => deriv_compressLine_pos (ε := 1) one_pos (x i)
  positivity [h 0, h 1, h 2]

theorem preserves_sideSquash :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      sideSquash := by
  intro x
  set r := 1 / 4 + compressLine 1 (x 0) / 32
  set β := loopBase (-1) + compressLine 1 (x 1) / 32
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hl : ∀ (i : Fin 3) (b : ℝ),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => b⁻¹ * compressLine 1 (y i))
      (b⁻¹ • deriv (compressLine 1) (x i) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := fun i b =>
    ((((contDiff_compressLine 1).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt
      (f := fun y : EuclideanSpace ℝ (Fin 3) => y i) x (hp i)).const_mul b⁻¹
  have hr := (hl 0 32).const_add (1 / 4 : ℝ)
  have hβ := (hl 1 32).const_add (loopBase (-1))
  have hd : HasFDerivAt sideSquash (fderiv ℝ sideSquash x) x :=
    (contDiff_sideSquash.differentiable (by simp) x).hasFDerivAt
  have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp x hd).unique
    ((hr.mul hβ.cos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [sideSquash, div_eq_inv_mul]))
  have g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp x hd).unique
    ((hr.mul hβ.sin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [sideSquash, div_eq_inv_mul]))
  have g2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp x hd).unique
    ((hl 2 8).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [sideSquash, div_eq_inv_mul]))
  have h0 := fun w => DFunLike.congr_fun g0 w
  have h1 := fun w => DFunLike.congr_fun g1 w
  have h2 := fun w => DFunLike.congr_fun g2 w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp
  have hr0 : 0 < r := (sideSquash_radius_mem (x 0)).1
  have hd0 := deriv_compressLine_pos (ε := 1) one_pos (x 0)
  have hd1 := deriv_compressLine_pos (ε := 1) one_pos (x 1)
  have hd2 := deriv_compressLine_pos (ε := 1) one_pos (x 2)
  have hcs := sin_sq_add_cos_sq (loopBase (-1) + 1 / 32 * compressLine 1 (x 1))
  simp only [r, div_eq_inv_mul] at hr0
  norm_num at hr0 ⊢
  have hK := mul_pos (mul_pos (mul_pos hr0 hd0) hd1) hd2
  nlinarith [hK, congrArg (fun y => (1 / 4 + 1 / 32 * compressLine 1 (x 0)) *
    deriv (compressLine 1) (x 0) * deriv (compressLine 1) (x 1) *
    deriv (compressLine 1) (x 2) * y) hcs]

/-! ### The union with the loop -/

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [T2Space Sbar] in
/-- A small ball of the tube. -/
theorem isOrientedBall_comp_tube (hφ : IsAxisBall o V v φ)
    {Ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΞ : ContDiff ℝ ∞ Ξ)
    (hinj : Injective Ξ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Ξ) :
    IsOrientedBall (thickenedOrientation o) fun p => φ (Ξ p) :=
  ⟨hφ.isOrientedBall.1.comp hΞ.contMDiff,
    fun x => Manifold.Orientation.PreservesAt.comp (f := Ξ) (g := φ)
      (hφ.isOrientedBall.2.1 (Ξ x)) (ho x)
      (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
      (hΞ.contMDiff.mdifferentiableAt (by simp)),
    (hφ.injective.comp hinj).injOn⟩

/-- **The loop becomes a flat ring of a small ball**, when loop bands in the tube join it to the
standing circle of that ball. -/
theorem exists_flatRing_union (hφ : IsAxisBall o V v φ) (hP : IsLinkParam V c a) {L L' : Link V}
    (hL : L.1 = bandSystemSet c a) (hd : Disjoint L.1 (φ '' (loopRegion ∩ standardBall)))
    {ℓ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hL' : L'.1 = L.1 ∪ φ '' (ℓ '' (univ ×ˢ Icc (-1) 1)))
    {Ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΞ : ContDiff ℝ ∞ Ξ)
    (hinj : Injective Ξ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Ξ)
    (hmem : ∀ q ∈ standardBall, Ξ q ∈ loopRegion ∩ standardBall)
    (hax : ∀ q, ¬(q 0 = 0 ∧ q 1 = 0) → ¬(Ξ q 0 = 0 ∧ Ξ q 1 = 0))
    {F G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hFs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hF : ∀ u, IsLoopBand (loopRegion ∩ standardBall) (F u)) (hF0 : F 0 = ℓ)
    (hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.1 q.2)
    (hG : ∀ u, IsLoopBand (loopRegion ∩ standardBall) (G u)) (hFG : F 1 = G 0) {c' : ℝ}
    (hG1 : EqOn (G 1) (fun p => Ξ (tiltRing c' 0 p)) (univ ×ˢ Icc (-1) 1)) :
    ∃ L'' : Link V, Disjoint ((fun p => φ (Ξ p)) '' standardBall) L.1 ∧
      L''.1 = L.1 ∪ (fun p => φ (Ξ p)) '' standardAnnulus ∧
      LinkClass.mk L' = LinkClass.mk L'' := by
  have hd' : Disjoint (bandSystemSet c a) (φ '' (loopRegion ∩ standardBall)) := hL ▸ hd
  have hax' : ∀ p ∈ loopRegion ∩ standardBall, (φ p).1 ∈ V → p 0 = 0 ∧ p 1 = 0 :=
    fun p _ => (hφ.mem_iff p).1
  set H : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u p => Ξ (tiltRing c' (familyTime u) p) with hHdef
  have hH : ∀ u, IsLoopBand (loopRegion ∩ standardBall) (H u) := fun u => by
    have hpre : ∀ q, Injective (fderiv ℝ Ξ q) := fun q => by
      have hB : IsOrientedBall (Manifold.Orientation.euclidean 3) Ξ :=
        ⟨hΞ.contMDiff, ho, hinj.injOn⟩
      have h := hB.bijective_mfderiv q
      rw [mfderiv_eq_fderiv] at h
      exact h.1
    have h := (isLoopBand_tiltRing c' (familyTime_mem u)).comp (K' := loopRegion ∩ standardBall)
      hΞ hpre hinj.injOn (fun q hq => ⟨hmem q hq.2, (hmem q hq.2).2⟩) fun q _ => hax q
    exact h
  have key : ∀ {T : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      (ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => T q.1 q.2) →
      (∀ u, IsLoopBand (loopRegion ∩ standardBall) (T u)) → ∀ L₀ L₁ : Link V,
      L₀.1 = bandSystemSet c a ∪ φ '' (T 0 '' (univ ×ˢ Icc (-1) 1)) →
      L₁.1 = bandSystemSet c a ∪ φ '' (T 1 '' (univ ×ˢ Icc (-1) 1)) →
      LinkClass.mk L₀ = LinkClass.mk L₁ := by
    intro T hTs hT L₀ L₁ h₀ h₁
    have hl := fun u => exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hT u)
    have h := mk_eq_of_loops hP hφ.isOrientedBall hax' hd' hTs hT
      (fun u => ⟨_, _, _, _, _, (hl u).1, rfl⟩) fun u => (hl u).2
    refine (congrArg LinkClass.mk (Subtype.ext ?_)).trans
      (h.trans (congrArg LinkClass.mk (Subtype.ext ?_)))
    · exact h₀.trans (hl 0).2.symm
    · exact (hl 1).2.trans h₁.symm
  obtain ⟨M, hM⟩ : ∃ M : Link V,
      M.1 = bandSystemSet c a ∪ φ '' (F 1 '' (univ ×ˢ Icc (-1) 1)) :=
    ⟨⟨_, _, _, _, _, (exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hF 1)).1, rfl⟩,
      (exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hF 1)).2⟩
  obtain ⟨M', hM'⟩ : ∃ M : Link V,
      M.1 = bandSystemSet c a ∪ φ '' (H 0 '' (univ ×ˢ Icc (-1) 1)) :=
    ⟨⟨_, _, _, _, _, (exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hH 0)).1, rfl⟩,
      (exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hH 0)).2⟩
  obtain ⟨M'', hM''⟩ : ∃ M : Link V,
      M.1 = bandSystemSet c a ∪ φ '' (H 1 '' (univ ×ˢ Icc (-1) 1)) :=
    ⟨⟨_, _, _, _, _, (exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hH 1)).1, rfl⟩,
      (exists_isLinkParam_loop hP hφ.isOrientedBall hax' hd' (hH 1)).2⟩
  refine ⟨M'', ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hx
    exact disjoint_left.1 hd hx (mem_image_of_mem φ (hmem q hq))
  · rw [hM'', hL, ← image_tiltRing_one c', image_image, image_image]
    simp [hHdef]
  · refine ((key hFs hF L' M ?_ hM).trans (key hGs hG M M' ?_ ?_)).trans
      (key (hΞ.comp (contDiff_tiltRing c')) hH M' M'' hM' hM'')
    · rw [hL', hL, hF0]
    · rw [hM, hFG]
    · rw [hM', hG1.image_eq]
      simp [hHdef]

/-- **On the side `1` the loop is a loop around the puncture.** -/
theorem exists_punctureLoopUnion (hφ : IsAxisBall o V v φ) (hP : IsLinkParam V c a) {L : Link V}
    (hL : L.1 = bandSystemSet c a) (hd : Disjoint L.1 (φ '' (loopRegion ∩ standardBall)))
    (L' : Link V) (hL' : L'.1 = L.1 ∪ φ '' (innerLoop 1 '' (univ ×ˢ Icc (-1) 1))) :
    ∃ L'' : Link V, IsPunctureLoopUnion o v L L'' ∧ LinkClass.mk L' = LinkClass.mk L'' := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hd' : ∀ (R d x : ℝ), HasDerivAt (fun y => R - d * cos (2 * π * y))
      (d * (2 * π * sin (2 * π * x))) x := fun R d x => by
    have := ((((hasDerivAt_id' x).const_mul (2 * π)).cos).const_mul d).const_sub R
    exact this.congr_deriv (by ring)
  have hsin : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 < sin (2 * π * x) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1, pi_pos]) (by nlinarith [hx.2, pi_pos])
  have hT : IsHump (29 / 64) (-1) (-1) (fun x => 3 / 20 - 1 / 20 * cos (2 * π * x))
      fun x => -(2 * π * x) := by
    refine ⟨by fun_prop, by fun_prop, fun x => by linarith [cos_le_one (2 * π * x)],
      fun x => by simp, fun x => by ring, fun x hx => ⟨by nlinarith [hx.1, pi_pos],
      by nlinarith [hx.2, pi_pos]⟩, ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, ?_,
      fun x hx => ?_, fun x _ => ?_, fun x hx => ?_⟩
    · rw [deriv.fun_neg, deriv_const_mul_field]
      simp [pi_pos]
    · rw [(hd' _ _ x).deriv]
      have := hsin x ⟨hx.1, by linarith [hx.2]⟩
      positivity
    · rw [deriv.fun_neg, deriv_const_mul_field]
      simp [pi_pos]
    · have := cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ 2 * π * (29 / 64))
        (by nlinarith [hx.2, pi_pos] : 2 * π * x ≤ π) (by nlinarith [hx.1, pi_pos])
      linarith
  have hρ : ∀ (l x : ℝ), l ∈ Icc (0 : ℝ) 1 →
      3 / 20 - (1 - l) / 20 * cos (2 * π * x) ∈ Icc (1 / 10 : ℝ) (1 / 5) := fun l x hl => by
    have := cos_le_one (2 * π * x)
    have := neg_one_le_cos (2 * π * x)
    constructor <;> nlinarith [hl.1, hl.2]
  have hcs : crossScale = 1 / 64 := rfl
  suffices hflat : ∃ L'' : Link V,
      Disjoint ((fun p => φ (tubeSquash p)) '' standardBall) L.1 ∧
      L''.1 = L.1 ∪ (fun p => φ (tubeSquash p)) '' standardAnnulus ∧
      LinkClass.mk L' = LinkClass.mk L'' by
    obtain ⟨L'', h1, h2, h3⟩ := hflat
    refine ⟨L'', ⟨fun p => φ (tubeSquash p), ⟨isOrientedBall_comp_tube hφ contDiff_tubeSquash
      tubeSquash_injective preserves_tubeSquash, ?_⟩, h1, h2⟩, h3⟩
    obtain ⟨ψ, h, hψ⟩ := hφ.exists_slab
    have hslab : ∀ t : ℝ, |compressLine 1 t / 8| ≤ 1 / 2 := fun t => by
      obtain ⟨a1, a2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos t)
      rw [abs_le]
      constructor <;> linarith
    have hax0 : ∀ t : ℝ, φ !₂[0, 0, compressLine 1 t / 8] =
        (ψ (0, 0), h (compressLine 1 t / 8)) := fun t => by
      simpa using hψ !₂[0, 0, compressLine 1 t / 8] (by simpa using hslab t)
    refine ⟨fun q => ψ (compressLine 1 q.1 / 10, compressLine 1 q.2 / 10),
      fun t => h (compressLine 1 t / 8), fun s t hst => ?_, ?_, fun p => ?_, fun p _ => ?_⟩
    · have := hφ.strictMono_axis (show compressLine 1 s / 8 < compressLine 1 t / 8 from
        div_lt_div_of_pos_right (strictMono_compressLine_one hst) (by norm_num))
      simpa only [hax0] using this
    · have h0 : compressLine 1 0 = 0 := compressLine_one_eq_zero_iff.2 rfl
      have := hφ.fst_axis (compressLine 1 0 / 8)
      rw [hax0] at this
      simpa [h0] using this
    · have hz : |tubeSquash p 2| ≤ 1 / 2 := by simpa [tubeSquash] using hslab (p 2)
      simpa [tubeSquash] using hψ (tubeSquash p) hz
    · exact (hφ.mem_iff _).trans (tubeSquash_axis p)
  refine exists_flatRing_union hφ hP hL hd hL' contDiff_tubeSquash
    tubeSquash_injective preserves_tubeSquash (fun q hq => tubeSquash_mem hq)
    (fun q h => fun h' => h ((tubeSquash_axis q).1 h')) (c' := loopBase 1)
    (F := fun u p => polarAt
      ((1 - familyTime u) * loopRadius p.1 + familyTime u * (3 / 20 - 1 / 20 * cos (2 * π * p.1)))
      (loopBase 1 + ((1 - familyTime u) * loopAngle 1 p.1 + familyTime u * -(2 * π * p.1)))
      ((1 - familyTime u) * loopHeight p.1 + p.2 / 4))
    (G := fun u p => polarAt (3 / 20 - (1 - familyTime u) / 20 * cos (2 * π * p.1))
      (loopBase 1 + -(2 * π * p.1)) ((fun _ => (0 : ℝ)) p.1 + p.2 / 4))
    ?_ (fun u => ?_) ?_ ?_ (fun u => ?_) ?_ ?_
  · have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => familyTime q.1 :=
      contDiff_familyTime.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hl := (contDiff_const (c := (1 : ℝ))).sub h0
    exact contDiff_polarAt
      ((hl.mul (contDiff_loopRadius.comp h1)).add (h0.mul (contDiff_const.sub
        (contDiff_const.mul ((contDiff_const.mul h1).cos)))))
      (contDiff_const.add ((hl.mul ((contDiff_loopAngle 1).comp h1)).add
        (h0.mul (contDiff_const.mul h1).neg)))
      ((hl.mul (contDiff_loopHeight.comp h1)).add
        ((contDiff_snd.comp contDiff_snd).div_const 4))
  · have hu := familyTime_mem u
    refine (((isHump_loop (e := 1) (by simp)).convex hT hu).isArch (by simp)
      ⟨by norm_num, by norm_num⟩).isLoopBand rfl
      (H := fun x => (1 - familyTime u) * loopHeight x) (contDiff_const.mul contDiff_loopHeight)
      (fun x z a hz => ?_) (fun x => ?_) ⟨-1, fun x => ?_⟩ (fun x => ?_)
    · have h := loopRadius_mem x
      rw [hcs] at h
      have h' := hρ 0 x ⟨le_rfl, zero_le_one⟩
      rw [sub_zero] at h'
      obtain ⟨y1, y2⟩ := abs_le.1 (abs_loopHeight_le x)
      obtain ⟨z1, z2⟩ := abs_le.1 hz
      have hm := polarAt_mem_loopRegion
        (r := (1 - familyTime u) * loopRadius x +
          familyTime u * (3 / 20 - 1 / 20 * cos (2 * π * x))) (z := z)
        (((isHump_loop (e := 1) (by simp)).convex hT hu).pos x)
        (by rw [hcs]; nlinarith [h.2, h'.2, hu.1, hu.2])
        (abs_le.2 ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩) a
      exact ⟨hm, hm.2⟩
    · simp only [periodic_loopRadius x, mul_add, mul_one, cos_add_two_pi]
    · simp only [loopAngle_add_one, loopShift]
      push_cast
      ring
    · simp only [periodic_loopHeight x]
  · funext p
    simp [innerLoop]
  · have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => familyTime q.1 :=
      contDiff_familyTime.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    exact contDiff_polarAt
      (contDiff_const.sub (((contDiff_const.sub h0).div_const 20).mul
        (contDiff_const.mul h1).cos))
      (contDiff_const.add (contDiff_const.mul h1).neg)
      (contDiff_const.add ((contDiff_snd.comp contDiff_snd).div_const 4))
  · have hu := familyTime_mem u
    have harch : IsArch (1 / 2) (-1) (fun x => 3 / 20 - (1 - familyTime u) / 20 * cos (2 * π * x))
        fun x => -(2 * π * x) := by
      refine ⟨by fun_prop, by fun_prop, by simp, fun x => by linarith [(hρ _ x hu).1],
        fun x => by simp, fun x => by ring,
        fun x hx => ⟨by nlinarith [hx.1, pi_pos], by nlinarith [hx.2, pi_pos]⟩,
        fun x hx => ⟨by nlinarith [hx.1, pi_pos], by nlinarith [hx.2, pi_pos]⟩,
        fun x _ y _ e => mul_left_cancel₀ h2π.ne' (neg_inj.1 (Prod.ext_iff.1 e).2),
        fun x _ => Or.inr ?_⟩
      rw [deriv.fun_neg, deriv_const_mul_field]
      simp [pi_ne_zero]
    refine harch.isLoopBand rfl contDiff_const (fun x z a hz => ?_) (fun x => ?_)
      ⟨-1, fun x => by push_cast; ring⟩ fun x => rfl
    · obtain ⟨z1, z2⟩ := abs_le.1 hz
      have hm := polarAt_mem_loopRegion (r := 3 / 20 - (1 - familyTime u) / 20 *
        cos (2 * π * x)) (z := z) (harch.pos x) (by rw [hcs]; linarith [(hρ _ x hu).2])
        (abs_le.2 ⟨by linarith, by linarith⟩) a
      exact ⟨hm, hm.2⟩
    · simp only [mul_add, mul_one, cos_add_two_pi]
  · funext p
    simp only [familyTime_one, familyTime_zero, sub_self, zero_mul, zero_add, sub_zero, one_mul]
  · rintro ⟨x, t⟩ ⟨-, ht⟩
    have hc : ∀ y : ℝ, |y| ≤ 1 → compressLine 1 (3 / 2 * y) = 3 / 2 * y := fun y hy =>
      compressLine_of_abs_le one_pos (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith)
    have ht2 : compressLine 1 (2 * t) = 2 * t := compressLine_of_abs_le one_pos
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ext k
    fin_cases k <;> simp [tiltRing, tubeSquash, hc _ (abs_cos_le_one _), hc _ (abs_sin_le_one _),
      ht2, ← sub_eq_add_neg] <;> ring

/-- **On the side `-1` the loop is a trivial loop.** -/
theorem exists_trivialLoopUnion (hφ : IsAxisBall o V v φ) (hP : IsLinkParam V c a) {L : Link V}
    (hL : L.1 = bandSystemSet c a) (hd : Disjoint L.1 (φ '' (loopRegion ∩ standardBall)))
    (L' : Link V) (hL' : L'.1 = L.1 ∪ φ '' (innerLoop (-1) '' (univ ×ˢ Icc (-1) 1))) :
    ∃ L'' : Link V, IsTrivialLoopUnion o L L'' ∧ LinkClass.mk L' = LinkClass.mk L'' := by
  have hd' : ∀ x, HasDerivAt (fun y => 1 / 4 - 3 / 64 * cos (2 * π * y))
      (3 / 64 * (2 * π * sin (2 * π * x))) x := fun x => by
    have := ((((hasDerivAt_id' x).const_mul (2 * π)).cos).const_mul (3 / 64 : ℝ)).const_sub
      (1 / 4 : ℝ)
    exact this.congr_deriv (by ring)
  have hs' : ∀ x, HasDerivAt (fun y => 3 / 64 * sin (2 * π * y))
      (3 / 64 * (2 * π * cos (2 * π * x))) x := fun x => by
    have := (((hasDerivAt_id' x).const_mul (2 * π)).sin).const_mul (3 / 64 : ℝ)
    exact this.congr_deriv (by ring)
  have hsin : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 < sin (2 * π * x) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1, pi_pos]) (by nlinarith [hx.2, pi_pos])
  have hT : IsHump (29 / 64) 1 (-1) (fun x => 1 / 4 - 3 / 64 * cos (2 * π * x))
      fun x => 3 / 64 * sin (2 * π * x) := by
    refine ⟨by fun_prop, by fun_prop, fun x => by linarith [cos_le_one (2 * π * x)],
      fun x => by simp, fun x => by simp, fun x hx => ⟨by linarith [hsin x hx],
      by linarith [sin_le_one (2 * π * x), pi_gt_three]⟩, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [show (2 : ℝ) * π * (1 / 2) = π by ring, sin_pi]
      simp [pi_pos.le]
    · rw [(hs' 0).deriv]
      simp [pi_pos]
    · rw [(hd' x).deriv]
      have := hsin x ⟨hx.1, by linarith [hx.2]⟩
      positivity
    · rw [(hs' x).deriv]
      have : cos (2 * π * x) < 0 := cos_neg_of_pi_div_two_lt_of_lt
        (by nlinarith [hx.1, pi_pos]) (by nlinarith [hx.2, pi_pos])
      have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 3 / 64 * (2 * π)) this
      linarith
    · have := cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ 2 * π * (29 / 64))
        (by nlinarith [hx.2, pi_pos] : 2 * π * x ≤ π) (by nlinarith [hx.1, pi_pos])
      linarith
  have hcs : crossScale = 1 / 64 := rfl
  have hF : ∀ u, IsLoopBand (loopRegion ∩ standardBall) fun p : ℝ × ℝ => polarAt
      ((1 - familyTime u) * loopRadius p.1 + familyTime u * (1 / 4 - 3 / 64 * cos (2 * π * p.1)))
      (loopBase (-1) +
        ((1 - familyTime u) * loopAngle (-1) p.1 + familyTime u * (3 / 64 * sin (2 * π * p.1))))
      ((1 - familyTime u) * loopHeight p.1 + p.2 / 4) := fun u => by
    have hu := familyTime_mem u
    have hh : IsHump (29 / 64) 1 (-1) loopRadius (loopAngle (-1)) := by
      simpa using isHump_loop (e := -1) (by simp)
    refine ((hh.convex hT hu).isArch (by simp) ⟨by norm_num, by norm_num⟩).isLoopBand rfl
      (H := fun x => (1 - familyTime u) * loopHeight x) (contDiff_const.mul contDiff_loopHeight)
      (fun x z a hz => ?_) (fun x => ?_) ⟨0, fun x => ?_⟩ (fun x => ?_)
    · have h := loopRadius_mem x
      rw [hcs] at h
      have h2 := neg_one_le_cos (2 * π * x)
      obtain ⟨y1, y2⟩ := abs_le.1 (abs_loopHeight_le x)
      obtain ⟨z1, z2⟩ := abs_le.1 hz
      have hm := polarAt_mem_loopRegion
        (r := (1 - familyTime u) * loopRadius x +
          familyTime u * (1 / 4 - 3 / 64 * cos (2 * π * x))) (z := z)
        ((hh.convex hT hu).pos x) (by rw [hcs]; nlinarith [h.2, hu.1, hu.2])
        (abs_le.2 ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩) a
      exact ⟨hm, hm.2⟩
    · simp only [periodic_loopRadius x, mul_add, mul_one, cos_add_two_pi]
    · simp only [loopAngle_add_one, loopShift, mul_add, mul_one, sin_add_two_pi]
      push_cast
      ring
    · simp only [periodic_loopHeight x]
  have hFs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => polarAt
      ((1 - familyTime q.1) * loopRadius q.2.1 +
        familyTime q.1 * (1 / 4 - 3 / 64 * cos (2 * π * q.2.1)))
      (loopBase (-1) + ((1 - familyTime q.1) * loopAngle (-1) q.2.1 +
        familyTime q.1 * (3 / 64 * sin (2 * π * q.2.1))))
      ((1 - familyTime q.1) * loopHeight q.2.1 + q.2.2 / 4) := by
    have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => familyTime q.1 :=
      contDiff_familyTime.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hl := (contDiff_const (c := (1 : ℝ))).sub h0
    exact contDiff_polarAt
      ((hl.mul (contDiff_loopRadius.comp h1)).add (h0.mul (contDiff_const.sub
        (contDiff_const.mul ((contDiff_const.mul h1).cos)))))
      (contDiff_const.add ((hl.mul ((contDiff_loopAngle (-1)).comp h1)).add
        (h0.mul (contDiff_const.mul (contDiff_const.mul h1).sin))))
      ((hl.mul (contDiff_loopHeight.comp h1)).add
        ((contDiff_snd.comp contDiff_snd).div_const 4))
  have hring : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
      polarAt (1 / 4 - 3 / 64 * cos (2 * π * p.1))
        (loopBase (-1) + 3 / 64 * sin (2 * π * p.1)) (p.2 / 4) =
      sideSquash (tiltRing π 0 p) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have hc : ∀ y : ℝ, |y| ≤ 1 → compressLine 1 (3 / 2 * y) = 3 / 2 * y := fun y hy =>
      compressLine_of_abs_le one_pos (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith)
    have ht2 : compressLine 1 (2 * t) = 2 * t := compressLine_of_abs_le one_pos
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have e0 : tiltRing π 0 (x, t) 0 = 3 / 2 * -cos (2 * π * x) := by simp [tiltRing]
    have e1 : tiltRing π 0 (x, t) 1 = 3 / 2 * sin (2 * π * x) := by simp [tiltRing]
    have e2 : tiltRing π 0 (x, t) 2 = 2 * t := by simp [tiltRing]
    rw [sideSquash, e0, e1, e2, hc _ (by rw [abs_neg]; exact abs_cos_le_one _),
      hc _ (abs_sin_le_one _), ht2]
    congr 1 <;> ring
  obtain ⟨L'', h1, h2, h3⟩ := exists_flatRing_union hφ hP hL hd hL' contDiff_sideSquash
    sideSquash_injective preserves_sideSquash (fun q hq => sideSquash_mem hq)
    (fun q _ => sideSquash_ne_axis q) (c' := π) hFs hF (by funext p; simp [innerLoop])
    (G := fun _ p => polarAt
      ((1 - familyTime 1) * loopRadius p.1 + familyTime 1 * (1 / 4 - 3 / 64 * cos (2 * π * p.1)))
      (loopBase (-1) +
        ((1 - familyTime 1) * loopAngle (-1) p.1 + familyTime 1 * (3 / 64 * sin (2 * π * p.1))))
      ((1 - familyTime 1) * loopHeight p.1 + p.2 / 4))
    (hFs.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_snd)) (fun _ => hF 1) rfl
    fun p hp => by simpa using hring p hp
  refine ⟨L'', ⟨fun p => φ (sideSquash p), isOrientedBall_comp_tube hφ contDiff_sideSquash
    sideSquash_injective preserves_sideSquash, fun p _ h => ?_, h1, h2⟩, h3⟩
  exact sideSquash_ne_axis p ((hφ.mem_iff _).1 h)

end Skein.RogerYang.Quantum
