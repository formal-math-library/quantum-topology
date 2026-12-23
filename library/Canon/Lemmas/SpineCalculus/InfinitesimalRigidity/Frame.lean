/-
The triangular frame of hyperbolic space and its covariance under the isometries.
-/
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Algebra
import Canon.Torsion.Adjoint
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# The triangular frame and its covariance

At a point `y = (z, t)` of upper half-space a traceless matrix is read in the frame of the upper
triangular matrix that carries the base point to `y`, and a tangent vector is divided by `t`.
An orientation preserving isometry changes the two readings by one and the same unitary matrix,
so the squared norm of a one-form with values in the adjoint bundle and its flux are invariant.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.frameAd`: the reading of a traceless matrix.
* `SpineCalculus.InfinitesimalRigidity.frameForm`: the reading of a one-form.
* `SpineCalculus.InfinitesimalRigidity.formDensity`: the squared norm of a one-form.
-/

noncomputable section

open Matrix ComplexConjugate Filter Topology
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The conjugation of a traceless matrix by a matrix of determinant one. -/
def adVec (g : SL(2, ℂ)) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  adjointMatrixHom g *ᵥ v

/-- A traceless matrix read in the triangular frame at `y`. -/
def frameAd (y : ℂ × ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(v 0 + 2 * y.1 * v 1 - y.1 ^ 2 * v 2) / y.2, v 1 - y.1 * v 2, y.2 * v 2]

/-- The inverse of `frameAd y`. -/
def frameAdInv (y : ℂ × ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![y.2 * v 0 - 2 * y.1 * v 1 - y.1 ^ 2 * v 2 / y.2, v 1 + y.1 * v 2 / y.2, v 2 / y.2]

/-- A one-form at `y` read in the triangular frame. -/
def frameForm (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (v : ℂ × ℝ) : Fin 3 → ℂ :=
  frameAd y (A (y.2 • v))

/-- The components of a one-form in the orthonormal frame. -/
def frameTriple (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (i : Fin 3) : Fin 3 → ℂ :=
  frameForm y A (tangentBasis i)

/-- The pointwise squared norm of a one-form with values in the adjoint bundle. -/
def formDensity (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) : ℝ :=
  ∑ i, frobInner (frameTriple y A i) (frameTriple y A i)

/-- The flux of a one-form in the direction `v`. -/
def formFlux (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (v : ℂ × ℝ) : ℝ :=
  fluxForm (frameForm y A v) v (frameTriple y A) (frameTriple y A)

/-- Reading in the frame at `y` is undone by `frameAdInv y`. -/
theorem frameAd_frameAdInv {y : ℂ × ℝ} (hy : y.2 ≠ 0) (v : Fin 3 → ℂ) :
    frameAd y (frameAdInv y v) = v := by
  have : (y.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  ext i
  fin_cases i <;> simp [frameAd, frameAdInv] <;> field_simp <;> ring

/-- Reading in the frame has `frameAdInv` as left inverse. -/
theorem frameAdInv_frameAd {y : ℂ × ℝ} (hy : y.2 ≠ 0) (v : Fin 3 → ℂ) :
    frameAdInv y (frameAd y v) = v := by
  have : (y.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  ext i
  fin_cases i <;> simp [frameAd, frameAdInv] <;> field_simp <;> ring

/-- The frame at a point is the conjugation by the matrix of that point. -/
theorem frameAd_coords (p : UpperHalfSpace) (v : Fin 3 → ℂ) :
    frameAd (coords p) v = adVec (toPointMatrix p)⁻¹ v := by
  have hs : ((Real.sqrt p.t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.t_pos).ne'
  have hsq : ((Real.sqrt p.t : ℝ) : ℂ) ^ 2 = p.t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt p.t_pos.le]
  have hinv : (((toPointMatrix p)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((Real.sqrt p.t : ℝ) : ℂ)⁻¹, -(p.z / (Real.sqrt p.t : ℝ));
        0, ((Real.sqrt p.t : ℝ) : ℂ)] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [toPointMatrix]
  ext i
  fin_cases i <;>
    simp [frameAd, adVec, adjointMatrixHom, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hinv,
      coords, ← hsq] <;>
    field_simp <;> ring

/-- Conjugation respects commutators. -/
theorem bracket_adVec (g : SL(2, ℂ)) (X v : Fin 3 → ℂ) :
    bracket (adVec g X) (adVec g v) = adVec g (bracket X v) := by
  have hg := g.det_coe
  rw [Matrix.det_fin_two] at hg
  ext i
  fin_cases i <;>
    simp [bracket, adVec, adjointMatrixHom, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    grobner

/-- Conjugation is an action. -/
theorem adVec_mul (g h : SL(2, ℂ)) (v : Fin 3 → ℂ) : adVec (g * h) v = adVec g (adVec h v) := by
  rw [adVec, map_mul, ← Matrix.mulVec_mulVec, ← adVec, ← adVec]

/-- Conjugation by one is the identity. -/
@[simp] theorem adVec_one (v : Fin 3 → ℂ) : adVec 1 v = v := by simp [adVec]

/-- The rotation of the tangent space at the base point by a unitary matrix. -/
def tangentRot (k : SL(2, ℂ)) (v : ℂ × ℝ) : ℂ × ℝ :=
  ((k 0 0 * v.2 + k 0 1 * conj v.1) * conj (k 1 0) +
      (k 0 0 * v.1 - k 0 1 * v.2) * conj (k 1 1),
    -((k 1 0 * v.2 + k 1 1 * conj v.1) * conj (k 1 0) +
      (k 1 0 * v.1 - k 1 1 * v.2) * conj (k 1 1)).re)

/-- The entries of a matrix that fixes the base point. -/
theorem entries_of_fix {k : SL(2, ℂ)} (hk : moebius k basePoint = basePoint) :
    k 0 0 = conj (k 1 1) ∧ k 0 1 = -conj (k 1 0) ∧
      k 1 0 * conj (k 1 0) + k 1 1 * conj (k 1 1) = 1 := by
  have hden : denom k basePoint = Complex.normSq (k 1 1) + Complex.normSq (k 1 0) := by
    simp [denom, basePoint_z, basePoint_t]
  have ht : Complex.normSq (k 1 1) + Complex.normSq (k 1 0) = 1 := by
    have h1 : (k • basePoint).t = basePoint.t := congrArg UpperHalfSpace.t hk
    rw [smul_t, hden, basePoint_t, one_div, inv_eq_one] at h1
    exact h1
  have hz : k 0 1 * conj (k 1 1) + k 0 0 * conj (k 1 0) = 0 := by
    have h1 : (k • basePoint).z = basePoint.z := congrArg UpperHalfSpace.z hk
    rw [smul_z, hden, ht] at h1
    simpa [basePoint_z, basePoint_t] using h1
  have hn : k 1 0 * conj (k 1 0) + k 1 1 * conj (k 1 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, add_comm, ht, Complex.ofReal_one]
  have hdet := k.det_coe
  rw [Matrix.det_fin_two] at hdet
  refine ⟨?_, ?_, hn⟩
  · linear_combination conj (k 1 1) * hdet - k 0 0 * hn + k 1 0 * hz
  · linear_combination -conj (k 1 0) * hdet - k 0 1 * hn + k 1 1 * hz

/-- Conjugation by a unitary matrix preserves the inner product. -/
theorem frobInner_adVec {k : SL(2, ℂ)} (hk : moebius k basePoint = basePoint)
    (v w : Fin 3 → ℂ) : frobInner (adVec k v) (adVec k w) = frobInner v w := by
  obtain ⟨ha, hb, hn⟩ := entries_of_fix hk
  have key : conj (adVec k v 0) * adVec k w 0 + 2 * (conj (adVec k v 1) * adVec k w 1) +
      conj (adVec k v 2) * adVec k w 2 =
        conj (v 0) * w 0 + 2 * (conj (v 1) * w 1) + conj (v 2) * w 2 := by
    simp [adVec, adjointMatrixHom, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha, hb,
      map_ofNat]
    grobner
  have := congrArg Complex.re key
  simpa [frobInner] using this

/-- The self-adjoint actions rotate with the tangent vectors. -/
theorem symAct_tangentRot {k : SL(2, ℂ)} (hk : moebius k basePoint = basePoint) (v : ℂ × ℝ)
    (w : Fin 3 → ℂ) : symAct (tangentRot k v) (adVec k w) = adVec k (symAct v w) := by
  obtain ⟨ha, hb, hn⟩ := entries_of_fix hk
  have key : ![(tangentRot k v).1 / 2, ((tangentRot k v).2 : ℂ) / 2,
      conj (tangentRot k v).1 / 2] = adVec k ![v.1 / 2, (v.2 : ℂ) / 2, conj v.1 / 2] := by
    have him : ((k 1 0 * v.2 + k 1 1 * conj v.1) * conj (k 1 0) +
        (k 1 0 * v.1 - k 1 1 * v.2) * conj (k 1 1)).im = 0 := by
      simp [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im]
      ring
    have hre := Complex.re_add_im ((k 1 0 * v.2 + k 1 1 * conj v.1) * conj (k 1 0) +
        (k 1 0 * v.1 - k 1 1 * v.2) * conj (k 1 1))
    rw [him, Complex.ofReal_zero, zero_mul, add_zero] at hre
    have h2 : ((tangentRot k v).2 : ℂ) = -((k 1 0 * v.2 + k 1 1 * conj v.1) * conj (k 1 0) +
        (k 1 0 * v.1 - k 1 1 * v.2) * conj (k 1 1)) := by
      rw [tangentRot, Complex.ofReal_neg, hre]
    have h1 : (tangentRot k v).1 = (k 0 0 * v.2 + k 0 1 * conj v.1) * conj (k 1 0) +
      (k 0 0 * v.1 - k 0 1 * v.2) * conj (k 1 1) := rfl
    ext i
    fin_cases i <;>
      simp [h1, h2, adVec, adjointMatrixHom, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ha, hb] <;>
      ring
  rw [symAct, key, bracket_adVec]
  rfl

/-- The matrix of a point is changed by an isometry into the matrix of its image up to a matrix
fixing the base point. -/
theorem exists_fix_toPointMatrix (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    ∃ k : SL(2, ℂ), moebius k basePoint = basePoint ∧
      g * toPointMatrix p = toPointMatrix (moebius g p) * k := by
  refine ⟨(toPointMatrix (moebius g p))⁻¹ * (g * toPointMatrix p), ?_, by group⟩
  rw [map_mul, map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
    moebius_toPointMatrix, ← IsometryEquiv.symm_apply_apply (moebius (toPointMatrix (moebius g p)))
      basePoint, moebius_toPointMatrix]
  rfl

/-- The Hermitian matrix of a point: its entry `(0, 1)`, its entry `(1, 1)`, its entry
`(0, 0)`. -/
def hermitianMatrix (y : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Complex.normSq y.1 / y.2 + y.2 : ℝ) : ℂ), y.1 / y.2; conj y.1 / y.2, ((y.2⁻¹ : ℝ) : ℂ)]

/-- The matrix of a point times its conjugate transpose is its Hermitian matrix. -/
theorem toPointMatrix_mul_conjTranspose (p : UpperHalfSpace) :
    (toPointMatrix p : Matrix (Fin 2) (Fin 2) ℂ) * (toPointMatrix p :
      Matrix (Fin 2) (Fin 2) ℂ)ᴴ = hermitianMatrix (coords p) := by
  have hs : ((Real.sqrt p.t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.t_pos).ne'
  have hsq : ((Real.sqrt p.t : ℝ) : ℂ) ^ 2 = p.t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt p.t_pos.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, toPointMatrix, coords, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_eq_conj_mul_self, ← hsq] <;>
    field_simp <;> ring

/-- The Hermitian matrices are carried into each other by congruence. -/
theorem hermitianMatrix_moebius (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    hermitianMatrix (coords (moebius g p)) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * hermitianMatrix (coords p) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  obtain ⟨k, hk, hg⟩ := exists_fix_toPointMatrix g p
  obtain ⟨ha, hb, hn⟩ := entries_of_fix hk
  have hkk : (k : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;> grobner
  have hg' := congrArg (fun m : SL(2, ℂ) => (m : Matrix (Fin 2) (Fin 2) ℂ)) hg
  simp only [Matrix.SpecialLinearGroup.coe_mul] at hg'
  rw [← toPointMatrix_mul_conjTranspose, ← toPointMatrix_mul_conjTranspose, ← mul_assoc,
    mul_assoc, ← Matrix.conjTranspose_mul, hg', Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (k : Matrix (Fin 2) (Fin 2) ℂ), hkk, one_mul]

/-- The differential of an isometry fixing the base point is the rotation by its matrix. -/
theorem fderiv_moebius_basePoint {k : SL(2, ℂ)} (hk : moebius k basePoint = basePoint)
    (v : ℂ × ℝ) :
    fderiv ℝ (coordinateMap (moebius k)) (coords basePoint) v = tangentRot k v := by
  set w := fderiv ℝ (coordinateMap (moebius k)) (coords basePoint) v
  set c : ℝ → ℂ × ℝ := fun s => coords basePoint + s • v with hc
  set d : ℝ → ℂ × ℝ := fun s => coordinateMap (moebius k) (c s) with hd
  have hd' : HasDerivAt d w 0 :=
    (differentiableAt_coordinateMap (moebius k) basePoint).hasFDerivAt.hasLineDerivAt v
  have hc' : HasDerivAt c v 0 := by
    simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (coords basePoint)
  have hb : coords basePoint = (0, 1) := by simp [coords, basePoint_z, basePoint_t]
  have hd0 : d 0 = (0, 1) := by
    simp only [hd, hc, zero_smul, add_zero]
    rw [coordinateMap_coords, hk, hb]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), hermitianMatrix (d s) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * hermitianMatrix (c s) *
        (k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have hcont : Tendsto (fun s => (c s).2) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have := (continuous_snd.comp (continuous_const.add
        (continuous_id.smul continuous_const)) : Continuous fun s => (c s).2).tendsto 0
      simpa [hc, hb, Function.comp_def] using this
    filter_upwards [hcont.eventually (lt_mem_nhds one_pos)] with s hs
    have h1 : d s = coords (moebius k (UpperHalfSpace.mk (c s).1 (c s).2 hs)) := dif_pos hs
    rw [h1, hermitianMatrix_moebius]
    rfl
  have hlin : ∀ {q : ℝ → ℂ × ℝ} {q' : ℂ × ℝ}, HasDerivAt q q' 0 → q 0 = (0, 1) →
      HasDerivAt (fun s => hermitianMatrix (q s) 0 1) q'.1 0 ∧
      HasDerivAt (fun s => hermitianMatrix (q s) 1 0) (conj q'.1) 0 ∧
      HasDerivAt (fun s => hermitianMatrix (q s) 1 1) (-(q'.2 : ℂ)) 0 ∧
      HasDerivAt (fun s => hermitianMatrix (q s) 0 0) (q'.2 : ℂ) 0 := by
    intro q q' hq h0
    have h1 : HasDerivAt (fun s => (q s).1) q'.1 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
    have h2 : HasDerivAt (fun s => (q s).2) q'.2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
    have h3 : HasDerivAt (fun s => conj (q s).1) (conj q'.1) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (fun s => ((q s).2 : ℂ)) (q'.2 : ℂ) 0 := h2.ofReal_comp
    have hne : ((q 0).2 : ℂ) ≠ 0 := by simp [h0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hermitianMatrix, h0] using h1.fun_div h4 hne
    · simpa [hermitianMatrix, h0] using h3.fun_div h4 hne
    · simpa [hermitianMatrix, h0] using h4.fun_inv hne
    · simpa [hermitianMatrix, Complex.normSq_eq_conj_mul_self, h0] using
        ((h3.fun_mul h1).fun_div h4 hne).fun_add h4
  obtain ⟨c01, c10, c11, c00⟩ := hlin hc' (by simp [hc, hb])
  obtain ⟨d01, -, d11, -⟩ := hlin hd' hd0
  have hent : ∀ i j, ∀ᶠ s in 𝓝 (0 : ℝ), hermitianMatrix (d s) i j =
      (k i 0 * hermitianMatrix (c s) 0 0 + k i 1 * hermitianMatrix (c s) 1 0) * conj (k j 0) +
      (k i 0 * hermitianMatrix (c s) 0 1 + k i 1 * hermitianMatrix (c s) 1 1) * conj (k j 1) :=
    fun i j => hev.mono fun s hs => by rw [hs]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hR : ∀ i j, HasDerivAt (fun s =>
      (k i 0 * hermitianMatrix (c s) 0 0 + k i 1 * hermitianMatrix (c s) 1 0) * conj (k j 0) +
      (k i 0 * hermitianMatrix (c s) 0 1 + k i 1 * hermitianMatrix (c s) 1 1) * conj (k j 1))
      ((k i 0 * v.2 + k i 1 * conj v.1) * conj (k j 0) +
        (k i 0 * v.1 + k i 1 * -(v.2 : ℂ)) * conj (k j 1)) 0 := fun i j =>
    (((c00.const_mul _).fun_add (c10.const_mul _)).mul_const _).fun_add
      (((c01.const_mul _).fun_add (c11.const_mul _)).mul_const _)
  have e01 := d01.unique ((hR 0 1).congr_of_eventuallyEq (hent 0 1))
  have e11 := d11.unique ((hR 1 1).congr_of_eventuallyEq (hent 1 1))
  refine Prod.ext ?_ ?_
  · simp only [tangentRot]; rw [e01]; ring
  · simp only [tangentRot]
    have := congrArg Complex.re e11
    simp only [mul_neg, ← sub_eq_add_neg, Complex.neg_re, Complex.ofReal_re] at this
    linear_combination -this

/-- The differential of the matrix of a point at the base point multiplies by its height. -/
theorem fderiv_toPointMatrix (p : UpperHalfSpace) (v : ℂ × ℝ) :
    fderiv ℝ (coordinateMap (moebius (toPointMatrix p))) (coords basePoint) v = p.t • v := by
  have hs : ((Real.sqrt p.t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.t_pos).ne'
  have hsq : ((Real.sqrt p.t : ℝ) : ℂ) ^ 2 = p.t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt p.t_pos.le]
  have hpos : (0 : ℝ) < (coords basePoint).2 := basePoint.t_pos
  have h : coordinateMap (moebius (toPointMatrix p)) =ᶠ[𝓝 (coords basePoint)]
      fun y => coords p - (0, p.t) + p.t • y := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with y hy
    rw [coordinateMap, dif_pos hy]
    refine Prod.ext ?_ ?_
    · show (toPointMatrix p • UpperHalfSpace.mk y.1 y.2 hy).z = _
      rw [smul_z]
      simp [toPointMatrix, denom, coords, Complex.normSq_ofReal, ← hsq]
      field_simp
      ring
    · show (toPointMatrix p • UpperHalfSpace.mk y.1 y.2 hy).t = _
      rw [smul_t]
      simp [toPointMatrix, denom, coords, Complex.normSq_ofReal,
        Real.mul_self_sqrt p.t_pos.le, mul_comm]
  rw [h.fderiv_eq]
  have h1 : HasFDerivAt (fun y : ℂ × ℝ => coords p - (0, p.t) + p.t • y)
      (p.t • ContinuousLinearMap.id ℝ (ℂ × ℝ)) (coords basePoint) :=
    ((hasFDerivAt_id _).const_smul p.t).const_add _
  rw [h1.fderiv]
  rfl

/-- An isometry changes the readings of matrices and of tangent vectors by one unitary
matrix. -/
theorem exists_frame_covariant (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    ∃ k : SL(2, ℂ), moebius k basePoint = basePoint ∧
      (∀ v, frameAd (coords (moebius g p)) (adVec g v) = adVec k (frameAd (coords p) v)) ∧
      ∀ v, fderiv ℝ (coordinateMap (moebius g)) (coords p) (p.t • v) =
        (moebius g p).t • tangentRot k v := by
  obtain ⟨k, hk, hg⟩ := exists_fix_toPointMatrix g p
  refine ⟨k, hk, fun v => ?_, fun v => ?_⟩
  · rw [frameAd_coords, frameAd_coords, ← adVec_mul, ← adVec_mul]
    refine congrArg (fun m => adVec m v) ?_
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hg, inv_mul_cancel_left]
  · have h1 := fderiv_coordinateMap_mul (moebius g) (moebius (toPointMatrix p)) basePoint
    have h2 :=
      fderiv_coordinateMap_mul (moebius (toPointMatrix (moebius g p))) (moebius k) basePoint
    rw [← map_mul, moebius_toPointMatrix] at h1
    rw [← map_mul, ← hg, hk] at h2
    have := DFunLike.congr_fun (h1.symm.trans h2) v
    simpa [fderiv_toPointMatrix, fderiv_moebius_basePoint hk] using this

end SpineCalculus.InfinitesimalRigidity

end
