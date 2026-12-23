/-
The covering of a collar of the outer circle of the thickened twice-punctured disc by `ℝ³`.
-/
import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace
import Canon.Skein.TwicePuncturedDisc.Loops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The collar covering of the thickened twice-punctured disc

The points of the twice-punctured disc at distance between `7 / 2` and `4` from the centre form
a collar of the outer boundary circle.  The map `Skein.TwicePuncturedDisc.collarCover` sends the
point `(z, q, x)` of `ℝ³` to the point of the thickened disc at the height `z` over the point of
the collar with polar radius `15 / 4 + arctan q / (2π)` and polar angle `2πx`.  It is an
orientation-preserving local diffeomorphism onto the thickened collar, and two points have the
same image exactly when they differ by an integer multiple of `(0, 0, 1)`.  Framed links which
run around the collar, such as the outer loop and its twisted and kinked versions, are written in
these coordinates.

## Main definitions and results

* `Skein.TwicePuncturedDisc.collarRadius`: the radius function.
* `Skein.TwicePuncturedDisc.collarCover`, `Skein.TwicePuncturedDisc.collarLattice`: the covering
  and its group of translations.
* `Skein.TwicePuncturedDisc.isLatticeCover_collarCover`: the covering is a smooth immersion
  with the cosets of the lattice as fibres.
* `Skein.TwicePuncturedDisc.preserves_collarCover`: it carries the standard orientation of `ℝ³`
  to the orientation of the thickened disc.
* `Skein.TwicePuncturedDisc.collarCover_straight`: the straight band along the third axis
  covers the band of the outer loop.
-/

open scoped Manifold ContDiff
open Set Real TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The radius -/

/-- The polar radius of the point of the collar with radial parameter `q`: a smooth increasing
function with values strictly between `7 / 2` and `4`, equal to `15 / 4`, the radius of the
outer loop, at `q = 0`. -/
def collarRadius (q : ℝ) : ℝ := 15 / 4 + arctan q / (2 * π)

/-- At the radial parameter `0` the radius is that of the outer loop. -/
theorem collarRadius_zero : collarRadius 0 = 15 / 4 := by
  simp [collarRadius]

/-- The radius of the collar is more than `7 / 2`. -/
theorem collarRadius_gt (q : ℝ) : 7 / 2 < collarRadius q := by
  have h := neg_pi_div_two_lt_arctan q
  have hpi := pi_pos
  have : -(1 / 4 : ℝ) < arctan q / (2 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  unfold collarRadius
  linarith

/-- The radius of the collar is less than `4`. -/
theorem collarRadius_lt (q : ℝ) : collarRadius q < 4 := by
  have h := arctan_lt_pi_div_two q
  have hpi := pi_pos
  have : arctan q / (2 * π) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold collarRadius
  linarith

/-- The radius of the collar is positive. -/
theorem collarRadius_pos (q : ℝ) : 0 < collarRadius q := by
  linarith [collarRadius_gt q]

/-- The radius of the collar is an injective function of the radial parameter. -/
theorem collarRadius_injective : Function.Injective collarRadius := by
  intro a b h
  have hpi := pi_pos
  unfold collarRadius at h
  have h' : arctan a / (2 * π) = arctan b / (2 * π) := add_left_cancel h
  exact arctan_injective ((div_left_inj' (by positivity)).1 h')

/-- The radius of the collar is a smooth function. -/
theorem contDiff_collarRadius : ContDiff ℝ ∞ collarRadius :=
  contDiff_const.add (contDiff_arctan.div_const _)

/-- The derivative of the radius of the collar. -/
theorem hasDerivAt_collarRadius (q : ℝ) :
    HasDerivAt collarRadius (1 / (1 + q ^ 2) / (2 * π)) q :=
  ((hasDerivAt_arctan q).div_const (2 * π)).const_add (15 / 4)

/-- The point of the plane with polar radius `collarRadius q` and polar angle `θ` lies in the
interior of the twice-punctured disc. -/
theorem collar_mem_interior (q θ : ℝ) :
    !₂[collarRadius q * cos θ, collarRadius q * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h1 := collarRadius_gt q
  have h2 := collarRadius_lt q
  have hcs := sin_sq_add_cos_sq θ
  have hc1 := neg_one_le_cos θ
  have hc2 := cos_le_one θ
  have hsq : (collarRadius q * cos θ) ^ 2 + (collarRadius q * sin θ) ^ 2 = collarRadius q ^ 2 := by
    linear_combination collarRadius q ^ 2 * hcs
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · rw [hsq]
    nlinarith
  · have : (collarRadius q * cos θ + 2) ^ 2 + (collarRadius q * sin θ) ^ 2 =
        collarRadius q ^ 2 + 4 * (collarRadius q * cos θ) + 4 := by
      linear_combination hsq
    rw [this]
    nlinarith
  · have : (collarRadius q * cos θ - 2) ^ 2 + (collarRadius q * sin θ) ^ 2 =
        collarRadius q ^ 2 - 4 * (collarRadius q * cos θ) + 4 := by
      linear_combination hsq
    rw [this]
    nlinarith

/-! ### The covering -/

/-- The collar covering, followed by the inclusion of the thickened disc in `ℝ³`: the point
`(z, q, x)` is sent to the point of height `z` over the point of the plane with polar radius
`collarRadius q` and polar angle `2πx`. -/
def collarSpace (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[collarRadius (p 1) * cos (2 * π * p 2), collarRadius (p 1) * sin (2 * π * p 2), p 0]

/-- The collar covering of the thickened twice-punctured disc by `ℝ³`: the point `(z, q, x)` is
sent to the point of height `z` over the point of the disc with polar radius `collarRadius q`
and polar angle `2πx`.  The first coordinate is the height, the second moves outwards, the third
runs around the collar counterclockwise, once when it increases by `1`. -/
def collarCover (p : EuclideanSpace ℝ (Fin 3)) : Opens.interior twicePuncturedDisc × ℝ :=
  (toDisc !₂[collarRadius (p 1) * cos (2 * π * p 2), collarRadius (p 1) * sin (2 * π * p 2)],
    p 0)

/-- The generator `(0, 0, 1)` of the group of translations of the collar covering. -/
def collarPeriod : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 1]

/-- The group of the translations under which the collar covering is invariant: the integer
multiples of `(0, 0, 1)`. -/
def collarLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples collarPeriod

/-- The point of the disc under a point of the collar covering, as a point of the plane. -/
theorem coe_collarCover_fst (p : EuclideanSpace ℝ (Fin 3)) :
    ((collarCover p).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[collarRadius (p 1) * cos (2 * π * p 2), collarRadius (p 1) * sin (2 * π * p 2)] :=
  coe_toDisc (collar_mem_interior _ _)

/-- The height of a point of the collar covering. -/
theorem collarCover_snd (p : EuclideanSpace ℝ (Fin 3)) : (collarCover p).2 = p 0 :=
  rfl

/-- The collar covering followed by the inclusion of the thickened disc in `ℝ³`. -/
theorem toSpace_collarCover (p : EuclideanSpace ℝ (Fin 3)) :
    toSpace (collarCover p) = collarSpace p := by
  unfold toSpace joinEuclidean
  rw [coe_collarCover_fst, collarCover_snd]
  rfl

/-- The first coordinate of the collar covering in `ℝ³`. -/
theorem collarSpace_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    collarSpace p 0 = collarRadius (p 1) * cos (2 * π * p 2) := by
  simp [collarSpace]

/-- The second coordinate of the collar covering in `ℝ³`. -/
theorem collarSpace_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    collarSpace p 1 = collarRadius (p 1) * sin (2 * π * p 2) := by
  simp [collarSpace]

/-- The third coordinate of the collar covering in `ℝ³` is the height. -/
theorem collarSpace_apply_two (p : EuclideanSpace ℝ (Fin 3)) : collarSpace p 2 = p 0 := by
  simp [collarSpace]

/-- A point of `ℝ³` lies in the lattice of the collar covering exactly when it is `(0, 0, k)`
for an integer `k`. -/
theorem mem_collarLattice_iff (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ collarLattice ↔ ∃ k : ℤ, γ 0 = 0 ∧ γ 1 = 0 ∧ γ 2 = k := by
  unfold collarLattice
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, ?_, ?_⟩ <;> simp [collarPeriod]
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · simp [collarPeriod, h0]
    · simp [collarPeriod, h1]
    · simp [collarPeriod, h2]

/-- The collar covering in `ℝ³` is smooth. -/
theorem contDiff_collarSpace : ContDiff ℝ ∞ collarSpace := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hR : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => collarRadius (p 1) :=
    contDiff_collarRadius.comp h1
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, collarSpace_apply_zero]
    exact hR.mul (contDiff_cos.comp (contDiff_const.mul h2))
  · simp only [Fin.mk_one, collarSpace_apply_one]
    exact hR.mul (contDiff_sin.comp (contDiff_const.mul h2))
  · simp only [Fin.reduceFinMk, collarSpace_apply_two]
    exact h0

/-- The matrix of the derivative of the collar covering in `ℝ³`. -/
def collarJacobian (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / (1 + p 1 ^ 2) / (2 * π) * cos (2 * π * p 2),
      -(collarRadius (p 1) * (2 * π) * sin (2 * π * p 2));
    0, 1 / (1 + p 1 ^ 2) / (2 * π) * sin (2 * π * p 2),
      collarRadius (p 1) * (2 * π) * cos (2 * π * p 2);
    1, 0, 0]

/-- The determinant of the derivative of the collar covering in `ℝ³` is positive. -/
theorem det_collarJacobian_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (collarJacobian p).det := by
  have hpi := pi_pos
  have hr := collarRadius_pos (p 1)
  have h : (collarJacobian p).det = collarRadius (p 1) / (1 + p 1 ^ 2) := by
    simp only [collarJacobian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have hcs := sin_sq_add_cos_sq (2 * π * p 2)
    have h1 : (1 + p 1 ^ 2) ≠ 0 := by positivity
    have h2 : (2 * π) ≠ 0 := by positivity
    have e : 1 / (1 + p 1 ^ 2) / (2 * π) * (2 * π) = 1 / (1 + p 1 ^ 2) := by
      field_simp
    linear_combination (collarRadius (p 1) * (1 / (1 + p 1 ^ 2) / (2 * π) * (2 * π))) * hcs +
      collarRadius (p 1) * e
  rw [h]
  positivity

/-- The derivative of the collar covering in `ℝ³`. -/
theorem hasFDerivAt_collarSpace (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt collarSpace (Matrix.toLpLin 2 2 (collarJacobian p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hR : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => collarRadius (x 1))
      ((1 / (1 + p 1 ^ 2) / (2 * π)) •
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := collarRadius) p (hasDerivAt_collarRadius (p 1)) h1
  have hV : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 2 * π * x 2)
      ((2 * π) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    h2.const_mul (2 * π)
  have hC := hV.cos
  have hS := hV.sin
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, collarSpace_apply_zero]
    refine (hR.fun_mul hC).congr_fderiv ?_
    ext v
    simp [collarJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.mk_one, collarSpace_apply_one]
    refine (hR.fun_mul hS).congr_fderiv ?_
    ext v
    simp [collarJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.reduceFinMk, collarSpace_apply_two]
    refine h0.congr_fderiv ?_
    ext v
    simp [collarJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The determinant of the derivative of the collar covering in `ℝ³` is positive. -/
theorem det_fderiv_collarSpace_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ collarSpace p).det := by
  rw [(hasFDerivAt_collarSpace p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 (collarJacobian p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (collarJacobian p) := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact det_collarJacobian_pos p

/-- Two points have the same image under the collar covering in `ℝ³` exactly when they differ
by an element of the lattice. -/
theorem collarSpace_eq_iff (p q : EuclideanSpace ℝ (Fin 3)) :
    collarSpace p = collarSpace q ↔ p - q ∈ collarLattice := by
  rw [mem_collarLattice_iff]
  have hpi := pi_pos
  constructor
  · intro h
    have e0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    have e2 := congrFun (congrArg WithLp.ofLp h) 2
    change collarSpace p 0 = collarSpace q 0 at e0
    change collarSpace p 1 = collarSpace q 1 at e1
    change collarSpace p 2 = collarSpace q 2 at e2
    rw [collarSpace_apply_zero, collarSpace_apply_zero] at e0
    rw [collarSpace_apply_one, collarSpace_apply_one] at e1
    rw [collarSpace_apply_two, collarSpace_apply_two] at e2
    have hRp := collarRadius_pos (p 1)
    have hRq := collarRadius_pos (q 1)
    have hsq : collarRadius (p 1) ^ 2 = collarRadius (q 1) ^ 2 := by
      have hp := sin_sq_add_cos_sq (2 * π * p 2)
      have hq := sin_sq_add_cos_sq (2 * π * q 2)
      have : collarRadius (p 1) ^ 2 = (collarRadius (p 1) * cos (2 * π * p 2)) ^ 2 +
          (collarRadius (p 1) * sin (2 * π * p 2)) ^ 2 := by
        linear_combination (-(collarRadius (p 1) ^ 2)) * hp
      rw [this, e0, e1]
      linear_combination (collarRadius (q 1) ^ 2) * hq
    have hR : collarRadius (p 1) = collarRadius (q 1) := by
      nlinarith
    have hq1 : p 1 = q 1 := collarRadius_injective hR
    rw [hR] at e0 e1
    have hC : cos (2 * π * p 2) = cos (2 * π * q 2) := mul_left_cancel₀ hRq.ne' e0
    have hS : sin (2 * π * p 2) = sin (2 * π * q 2) := mul_left_cancel₀ hRq.ne' e1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hC hS)
    have hV : p 2 - q 2 = k := by
      have : 2 * π * (p 2 - q 2) = 2 * π * k := by linear_combination hk
      exact mul_left_cancel₀ (by positivity) this
    refine ⟨k, ?_, ?_, ?_⟩
    · simp only [PiLp.sub_apply]; linarith
    · simp only [PiLp.sub_apply]; linarith
    · simp only [PiLp.sub_apply]; linarith
  · rintro ⟨k, h0, h1, h2⟩
    simp only [PiLp.sub_apply] at h0 h1 h2
    have hz : p 0 = q 0 := by linarith
    have hq1 : p 1 = q 1 := by linarith
    have hV : 2 * π * p 2 = 2 * π * q 2 + k * (2 * π) := by
      have : p 2 = q 2 + k := by linarith
      rw [this]; ring
    unfold collarSpace
    rw [hq1, hV, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hz]

/-- The collar covering is smooth. -/
theorem contMDiff_collarCover :
    ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ collarCover := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hR : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => collarRadius (p 1) :=
    contDiff_collarRadius.comp h1
  have hplane : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[collarRadius (p 1) * cos (2 * π * p 2), collarRadius (p 1) * sin (2 * π * p 2)] :
        EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hR.mul (contDiff_cos.comp (contDiff_const.mul h2))
    · exact hR.mul (contDiff_sin.comp (contDiff_const.mul h2))
  refine ContMDiff.prodMk ?_ h0.contMDiff
  refine (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1 ?_
  have e : (Subtype.val ∘ fun p : EuclideanSpace ℝ (Fin 3) =>
      toDisc !₂[collarRadius (p 1) * cos (2 * π * p 2), collarRadius (p 1) * sin (2 * π * p 2)]) =
      fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[collarRadius (p 1) * cos (2 * π * p 2), collarRadius (p 1) * sin (2 * π * p 2)] :
          EuclideanSpace ℝ (Fin 2)) :=
    funext fun p => coe_toDisc (collar_mem_interior _ _)
  rw [e]
  exact hplane.contMDiff

/-- The collar covering carries the standard orientation of `ℝ³` to the orientation of the
thickened twice-punctured disc. -/
theorem preserves_collarCover :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation orientation)
      collarCover := by
  intro p
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSpace) (preserves_toSpace _) ?_
    (contMDiff_toSpace.mdifferentiableAt (by simp))
    (contMDiff_collarCover.mdifferentiableAt (by simp))
  have e : toSpace ∘ collarCover = collarSpace := funext toSpace_collarCover
  rw [e]
  exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_collarSpace_pos p)

/-- The collar covering is a smooth immersion of `ℝ³` in the thickened twice-punctured disc
whose fibres are the cosets of the lattice. -/
theorem isLatticeCover_collarCover :
    IsLatticeCover ((𝓡 2).prod 𝓘(ℝ, ℝ)) collarCover collarLattice := by
  refine ⟨contMDiff_collarCover, fun p => injective_mfderiv_of_preserves preserves_collarCover p,
    fun p => BoundarylessManifold.isInteriorPoint, fun p q => ?_⟩
  rw [← collarSpace_eq_iff, ← toSpace_collarCover, ← toSpace_collarCover]
  exact injective_toSpace.eq_iff.symm

/-- A nonzero element of the lattice of the collar covering has third coordinate of absolute
value at least `1`, so that cubes of half-side less than `1 / 2` are embedded. -/
theorem collarLattice_coord_lt {l : ℝ} (hl : l < 1 / 6) (γ : EuclideanSpace ℝ (Fin 3))
    (hγ : γ ∈ collarLattice) (h0 : γ ≠ 0) : ∃ k, 6 * l < |γ k| := by
  obtain ⟨k, hk0, hk1, hk2⟩ := (mem_collarLattice_iff γ).1 hγ
  have hk : k ≠ 0 := by
    rintro rfl
    apply h0
    ext i
    fin_cases i
    · simpa using hk0
    · simpa using hk1
    · simpa using hk2
  refine ⟨2, ?_⟩
  rw [hk2]
  have : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  linarith

/-- The period `(0, 0, 1)` lies in the lattice of the collar covering. -/
theorem collarPeriod_mem : collarPeriod ∈ collarLattice :=
  AddSubgroup.mem_zmultiples _

/-! ### The outer loop -/

/-- The straight band along the third axis of `ℝ³`, of half-width `1 / 4` in the direction of
the first axis, covers the band of the outer loop. -/
theorem collarCover_straight (x : ℝ × ℝ) :
    collarCover !₂[x.2 / 4, 0, x.1] = outerLoop x := by
  unfold collarCover outerLoop verticalBand angle
  refine Prod.ext ?_ ?_
  · simp [collarRadius_zero]
  · simp
    ring

end Skein.TwicePuncturedDisc
