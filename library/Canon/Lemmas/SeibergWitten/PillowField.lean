/-
The pillowcase field on the flat three-torus, a nowhere vanishing vector field whose spin-c
structure has a non-zero class.
-/
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# The pillowcase field on the flat three-torus

A nowhere vanishing vector field on a closed three-manifold whose spin-c structure has a
non-zero class, with everything needed to test the reference curvature in the Seiberg-Witten
equations.

With `X = 2 π q₀` and `Y = 2 π q₁` the field is `cos X • e 0 + cos Y • e 1 + (sin X sin Y) • e 2`
in the coordinate frame of the flat three-torus.  The vector `(cos X, cos Y, sin X sin Y)` is
invariant under `(X, Y) ↦ (-X, -Y)` and has length `√(1 + cos² X cos² Y)`, and the Jacobian
`n · (e 0 n × e 1 n)` of its direction `n` is `4 π² (1 - w²) / (1 + w²) ^ (3/2)` with
`w = cos X cos Y`: it is nowhere negative and not identically zero.  So its integral over the
torus is positive, with no degree theory and no explicit integration, and the curvature of the
base gauge field, whose component on `e 0, e 1` is minus that Jacobian, is not exact.

## Main definitions and results

* `Manifold.FlatTorus.frameDeriv_torusFrame_comp`: the chain rule for the derivatives along the
  coordinate fields; `Manifold.FlatTorus.isOpenPosMeasure_haar`.
* `SeibergWitten.pillowField`: the field; `SeibergWitten.direction_pillowField`: its direction.
* `SeibergWitten.pillowJacobian`, `SeibergWitten.curvature_pillowField`: the Jacobian of the
  direction and the curvature of the gauge fields `A₀ + i a`.
* `SeibergWitten.integral_pillowJacobian_pos`: the integral of the Jacobian is positive.
* `SeibergWitten.pillowCurvature`: the components of the curvature form of the base gauge field;
  `SeibergWitten.exists_curvature_pillowField_add_mul_iff`: the form `-s F_{A₀}` is the
  curvature of a gauge field of class `L²_1` exactly when `s = -1`.
* `SeibergWitten.memFrameL2Sobolev_smul_frameTwoForm_pillowCurvature`,
  `SeibergWitten.integral_sum_frameDeriv_mul_smul_frameTwoForm_pillowCurvature`: the multiples of
  the curvature form are of every Sobolev class and closed in the weak sense.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold Manifold.FlatTorus Matrix

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The chain rule on the flat torus: the derivative along a coordinate field of the composite
of a function on the torus with a differentiable map. -/
theorem frameDeriv_torusFrame_comp {Φ : V' → V} {g : FlatTorus d → V'}
    (hg : ContDiff ℝ 1 (g ∘ proj)) (i : Fin d) (q : FlatTorus d)
    (hΦ : DifferentiableAt ℝ Φ (g q)) :
    frameDeriv torusFrame i (fun q => Φ (g q)) q =
      fderiv ℝ Φ (g q) (frameDeriv torusFrame i g q) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj]
  have h : fderiv ℝ ((fun q => Φ (g q)) ∘ proj) x =
      (fderiv ℝ Φ (g (proj x))).comp (fderiv ℝ (g ∘ proj) x) :=
    fderiv_comp x hΦ ((hg.differentiable one_ne_zero) x)
  rw [h]
  rfl

/-- The Haar measure of the flat torus is positive on non-empty open sets. -/
theorem isOpenPosMeasure_haar : (haar d).IsOpenPosMeasure :=
  inferInstanceAs (Measure.pi fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle)).IsOpenPosMeasure

end FlatTorus

end Manifold

namespace SeibergWitten

/-- The pair of the characters `exp (2 π i q₀)` and `exp (2 π i q₁)` of the flat three-torus. -/
def pillowPhase (q : FlatTorus 3) : ℂ × ℂ :=
  (torusPhase (Pi.single 0 1) q, torusPhase (Pi.single 1 1) q)

/-- The vector `(Re z, Re w, Im z * Im w)` of a pair of complex numbers: for `z = exp (i X)` and
`w = exp (i Y)` it is `(cos X, cos Y, sin X * sin Y)`. -/
def pillowVec (p : ℂ × ℂ) : Fin 3 → ℝ :=
  ![p.1.re, p.2.re, p.1.im * p.2.im]

/-- The inverse of the length of `SeibergWitten.pillowVec` at a pair of complex numbers of modulus
one, `1 / √(1 + (Re z)² (Re w)²)`. -/
def pillowScale (p : ℂ × ℂ) : ℝ :=
  (Real.sqrt (1 + p.1.re ^ 2 * p.2.re ^ 2))⁻¹

/-- The derivative of `SeibergWitten.pillowVec` at `p` in the direction `v`. -/
def pillowVecDeriv (p v : ℂ × ℂ) : Fin 3 → ℝ :=
  ![v.1.re, v.2.re, v.1.im * p.2.im + p.1.im * v.2.im]

/-- The pillowcase field on the flat three-torus: with `X = 2 π q₀` and `Y = 2 π q₁` it is
`cos X • e 0 + cos Y • e 1 + (sin X * sin Y) • e 2` in the coordinate frame `e`, the cosines and
sines being the real and imaginary parts of the characters `exp (i X)` and `exp (i Y)`.  It
vanishes nowhere, its length being `√(1 + cos² X cos² Y)`.  The vector of its coordinates is
invariant under `(X, Y) ↦ (-X, -Y)`: it maps the two-torus of the first two coordinates onto a
sphere with four corners around the origin, twice. -/
def pillowField (q : FlatTorus 3) : TangentSpace (𝓡 3) q :=
  (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
    (torusPhase (Pi.single 1 1) q).re • torusFrame 1 q +
    ((torusPhase (Pi.single 0 1) q).im * (torusPhase (Pi.single 1 1) q).im) • torusFrame 2 q

/-- The characters of the torus have modulus one: the squares of the real and imaginary parts add
up to one. -/
theorem torusPhase_re_sq_add_im_sq {d : ℕ} (n : Fin d → ℤ) (q : FlatTorus d) :
    (torusPhase n q).re ^ 2 + (torusPhase n q).im ^ 2 = 1 := by
  have h := norm_torusPhase n q
  have h2 := Complex.sq_norm (torusPhase n q)
  rw [h, Complex.normSq_apply] at h2
  linarith

/-- The coordinates of the pillowcase field in the coordinate frame. -/
theorem coeff_pillowField (j : Fin 3) (q : FlatTorus 3) :
    (isLocalFrameOn_torusFrame (d := 3)).coeff j q (pillowField q) =
      pillowVec (pillowPhase q) j := by
  have hx : q ∈ (univ : Set (FlatTorus 3)) := mem_univ q
  unfold pillowField
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx,
    (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx,
    (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx]
  fin_cases j <;> simp [pillowVec, pillowPhase]

/-- The square of the length of `SeibergWitten.pillowVec` on the torus. -/
theorem sum_pillowVec_sq (q : FlatTorus 3) :
    ∑ j, pillowVec (pillowPhase q) j ^ 2 =
      1 + (pillowPhase q).1.re ^ 2 * (pillowPhase q).2.re ^ 2 := by
  have h0 := torusPhase_re_sq_add_im_sq (Pi.single 0 1 : Fin 3 → ℤ) q
  have h1 := torusPhase_re_sq_add_im_sq (Pi.single 1 1 : Fin 3 → ℤ) q
  simp only [Fin.sum_univ_three, pillowVec, pillowPhase, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [h0, h1]

/-- The direction of the pillowcase field: the vector `(cos X, cos Y, sin X * sin Y)` divided by
its length `√(1 + cos² X cos² Y)`. -/
theorem direction_pillowField (q : FlatTorus 3) :
    direction (isLocalFrameOn_torusFrame (d := 3)) pillowField q =
      pillowScale (pillowPhase q) • pillowVec (pillowPhase q) := by
  unfold direction
  simp only [coeff_pillowField, sum_pillowVec_sq]
  rfl

/-- The pair of characters is smooth. -/
theorem contDiff_pillowPhase : ContDiff ℝ ∞ (pillowPhase ∘ proj) :=
  (contDiff_torusPhase (Pi.single 0 1 : Fin 3 → ℤ)).prodMk
    (contDiff_torusPhase (Pi.single 1 1 : Fin 3 → ℤ))

/-- The pair of characters is continuously differentiable. -/
theorem contDiff_one_pillowPhase : ContDiff ℝ 1 (pillowPhase ∘ proj) :=
  contDiff_pillowPhase.of_le (by simp)

/-- The derivatives of the pair of characters along the coordinate fields. -/
theorem frameDeriv_pillowPhase (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i pillowPhase q =
      ((2 * Real.pi * ((Pi.single 0 1 : Fin 3 → ℤ) i) * Complex.I) * (pillowPhase q).1,
        (2 * Real.pi * ((Pi.single 1 1 : Fin 3 → ℤ) i) * Complex.I) * (pillowPhase q).2) := by
  have h1 := frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    contDiff_one_pillowPhase i q
  have h2 := frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    contDiff_one_pillowPhase i q
  exact Prod.ext (h1.symm.trans (frameDeriv_torusPhase _ i q))
    (h2.symm.trans (frameDeriv_torusPhase _ i q))

/-- The map `p ↦ pillowScale p • pillowVec p` is differentiable, and its derivative at `p` in
the direction `v` is `pillowScale p • pillowVecDeriv p v` plus a multiple of `pillowVec p`. -/
theorem hasFDerivAt_pillowScale_smul_pillowVec (p : ℂ × ℂ) :
    ∃ D : ℂ × ℂ →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (fun p => pillowScale p • pillowVec p) D p ∧
      ∀ v, ∃ s : ℝ, D v = pillowScale p • pillowVecDeriv p v + s • pillowVec p := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : ℂ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have hV := ((h1.smul_const (Pi.single 0 1 : Fin 3 → ℝ)).add
    (h2.smul_const (Pi.single 1 1 : Fin 3 → ℝ))).add
    ((h3.mul h4).smul_const (Pi.single 2 1 : Fin 3 → ℝ))
  have hV' := hV.congr_of_eventuallyEq (f₁ := pillowVec) (Filter.Eventually.of_forall fun y => by
    funext j
    fin_cases j <;> simp [pillowVec])
  have hpos : ∀ p : ℂ × ℂ, 0 < 1 + p.1.re ^ 2 * p.2.re ^ 2 := fun p => by positivity
  have hS : DifferentiableAt ℝ pillowScale p := by
    unfold pillowScale
    exact ((((h1.pow 2).mul (h2.pow 2)).const_add 1).differentiableAt.sqrt (hpos p).ne').inv
      (Real.sqrt_ne_zero'.2 (hpos p))
  refine ⟨_, hS.hasFDerivAt.smul hV', fun v => ⟨fderiv ℝ pillowScale p v, ?_⟩⟩
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
    Complex.imCLM_apply]
  congr 1
  congr 1
  funext j
  fin_cases j <;> simp [pillowVecDeriv]
  ring

/-- The derivatives of the direction of the pillowcase field along the coordinate fields: up to
a multiple of the direction, they are the derivatives of `(cos X, cos Y, sin X * sin Y)` divided
by the length of that vector. -/
theorem frameDeriv_direction_pillowField (i : Fin 3) (q : FlatTorus 3) :
    ∃ s : ℝ, frameDeriv torusFrame i
        (direction (isLocalFrameOn_torusFrame (d := 3)) pillowField) q =
      pillowScale (pillowPhase q) •
          pillowVecDeriv (pillowPhase q) (frameDeriv torusFrame i pillowPhase q) +
        s • pillowVec (pillowPhase q) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_pillowScale_smul_pillowVec (pillowPhase q)
  have hfun : direction (isLocalFrameOn_torusFrame (d := 3)) pillowField =
      fun q => (fun p => pillowScale p • pillowVec p) (pillowPhase q) :=
    funext direction_pillowField
  rw [hfun, frameDeriv_torusFrame_comp contDiff_one_pillowPhase i q hD.differentiableAt,
    hD.fderiv]
  exact hDv _

/-- The triple product of `g • N` with two vectors of the form `g • A + s • N` is `g ^ 3` times
the triple product of `N`, `A`, `B`. -/
theorem smul_dotProduct_crossProduct_add_smul (g s s' : ℝ) (N A B : Fin 3 → ℝ) :
    (g • N) ⬝ᵥ crossProduct (g • A + s • N) (g • B + s' • N) =
      g ^ 3 * (N ⬝ᵥ crossProduct A B) := by
  rw [cross_apply, cross_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- The Jacobian of the direction of the pillowcase field on the two-torus of the first two
coordinates, `4 π² (1 - w²) / (1 + w²) ^ (3/2)` with `w = cos X * cos Y`: the triple product
`n · (e 0 n × e 1 n)` of the direction `n` with its derivatives along the first two coordinate
fields. -/
def pillowJacobian (q : FlatTorus 3) : ℝ :=
  4 * Real.pi ^ 2 * pillowScale (pillowPhase q) ^ 3 *
    (1 - ((pillowPhase q).1.re * (pillowPhase q).2.re) ^ 2)

/-- The direction of the pillowcase field is differentiable. -/
theorem mdifferentiableAt_direction_pillowField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (q : FlatTorus 3) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction he pillowField) q := by
  obtain ⟨D, hD, -⟩ := hasFDerivAt_pillowScale_smul_pillowVec (pillowPhase q)
  have hfun : direction he pillowField =
      (fun p => pillowScale p • pillowVec p) ∘ pillowPhase :=
    funext direction_pillowField
  have hphase : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) pillowPhase q :=
    ((contMDiff_iff_contDiff_comp_proj pillowPhase).2 contDiff_one_pillowPhase).mdifferentiableAt
      one_ne_zero
  rw [hfun]
  exact hD.differentiableAt.mdifferentiableAt.comp q hphase

/-- **The curvature of the gauge fields of the pillowcase field.**  On the flat three-torus, for
the spin-c structure of the pillowcase field, the curvature of `A₀ + i a` on the coordinate
fields `e 0, e 1` is `(d a) (e 0, e 1)` minus the Jacobian of the direction, and on the other two
pairs it is the component of `d a`. -/
theorem curvature_pillowField (q : FlatTorus 3) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (i : Fin 3) :
    curvature (isLocalFrameOn_torusFrame (d := 3)) pillowField q a da (i + 1) (i + 2) =
      da (i + 1) (i + 2) - da (i + 2) (i + 1) - if i = 2 then pillowJacobian q else 0 := by
  obtain ⟨s1, h1⟩ := frameDeriv_direction_pillowField (i + 1) q
  obtain ⟨s2, h2⟩ := frameDeriv_direction_pillowField (i + 2) q
  have h0 := torusPhase_re_sq_add_im_sq (Pi.single 0 1 : Fin 3 → ℤ) q
  have h1' := torusPhase_re_sq_add_im_sq (Pi.single 1 1 : Fin 3 → ℤ) q
  unfold curvature
  rw [h1, h2, direction_pillowField, smul_dotProduct_crossProduct_add_smul,
    frameDeriv_pillowPhase, frameDeriv_pillowPhase]
  simp only [structureFunction_torusFrame, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  fin_cases i
  · simp [pillowVecDeriv, pillowVec, cross_apply, dotProduct, Fin.sum_univ_three]
  · simp [pillowVecDeriv, pillowVec, cross_apply, dotProduct, Fin.sum_univ_three]
  · simp [pillowVecDeriv, pillowVec, cross_apply, dotProduct, Fin.sum_univ_three,
      pillowJacobian, pillowPhase]
    generalize pillowScale (torusPhase (Pi.single 0 1) q, torusPhase (Pi.single 1 1) q) = g
    generalize torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q = z at h0 ⊢
    generalize torusPhase (Pi.single 1 1 : Fin 3 → ℤ) q = w at h1' ⊢
    linear_combination (4 * Real.pi ^ 2 * g ^ 3 * (w.re ^ 2 + w.im ^ 2)) * h0 +
      (4 * Real.pi ^ 2 * g ^ 3) * h1'

/-- The pair of characters is continuous. -/
theorem continuous_pillowPhase : Continuous pillowPhase :=
  isQuotientMap_proj.continuous_iff.2 contDiff_pillowPhase.continuous

/-- The Jacobian of the direction of the pillowcase field is continuous. -/
theorem continuous_pillowJacobian : Continuous pillowJacobian := by
  have hpos : ∀ p : ℂ × ℂ, 0 < 1 + p.1.re ^ 2 * p.2.re ^ 2 := fun p => by positivity
  have h1 : Continuous fun q => (pillowPhase q).1.re :=
    Complex.continuous_re.comp (continuous_fst.comp continuous_pillowPhase)
  have h2 : Continuous fun q => (pillowPhase q).2.re :=
    Complex.continuous_re.comp (continuous_snd.comp continuous_pillowPhase)
  have hs : Continuous fun q => pillowScale (pillowPhase q) :=
    (Real.continuous_sqrt.comp (continuous_const.add ((h1.pow 2).mul (h2.pow 2)))).inv₀
      fun q => Real.sqrt_ne_zero'.2 (hpos _)
  exact (continuous_const.mul (hs.pow 3)).mul (continuous_const.sub ((h1.mul h2).pow 2))

/-- The Jacobian of the direction of the pillowcase field is nowhere negative: the direction
preserves the orientation wherever it is a local diffeomorphism. -/
theorem pillowJacobian_nonneg (q : FlatTorus 3) : 0 ≤ pillowJacobian q := by
  have h0 := torusPhase_re_sq_add_im_sq (Pi.single 0 1 : Fin 3 → ℤ) q
  have h1 := torusPhase_re_sq_add_im_sq (Pi.single 1 1 : Fin 3 → ℤ) q
  have hs : 0 ≤ pillowScale (pillowPhase q) := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hw : 1 - ((pillowPhase q).1.re * (pillowPhase q).2.re) ^ 2 =
      (pillowPhase q).1.im ^ 2 + (pillowPhase q).1.re ^ 2 * (pillowPhase q).2.im ^ 2 := by
    simp only [pillowPhase]
    linear_combination (-1 : ℝ) * h0 - (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q).re ^ 2 * h1
  unfold pillowJacobian
  rw [hw]
  positivity

/-- The Jacobian of the direction of the pillowcase field is `4 π²` at the point with
`X = π / 2` and `Y = 0`. -/
theorem exists_pillowJacobian_pos : ∃ q : FlatTorus 3, 0 < pillowJacobian q := by
  refine ⟨proj (EuclideanSpace.single 0 (1 / 4 : ℝ)), ?_⟩
  have hz : (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)
      (proj (EuclideanSpace.single 0 (1 / 4 : ℝ)))).re = 0 := by
    rw [torusPhase_proj]
    have h : (2 * Real.pi * Complex.I * ∑ j : Fin 3, (((Pi.single 0 1 : Fin 3 → ℤ) j : ℤ) : ℂ) *
        (((EuclideanSpace.single 0 (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      simp [Fin.sum_univ_three]
      ring
    rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  unfold pillowJacobian pillowScale
  simp only [pillowPhase, hz]
  norm_num
  positivity

/-- **The degree of the direction of the pillowcase field is not zero**: the integral of its
Jacobian over the torus is positive, the Jacobian being continuous, nowhere negative and not
identically zero. -/
theorem integral_pillowJacobian_pos : 0 < ∫ q, pillowJacobian q ∂haar 3 := by
  have := isOpenPosMeasure_haar (d := 3)
  obtain ⟨q, hq⟩ := exists_pillowJacobian_pos
  exact continuous_pillowJacobian.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) pillowJacobian_nonneg hq.ne'

/-- The Jacobian of the direction of the pillowcase field is smooth. -/
theorem contDiff_pillowJacobian : ContDiff ℝ ∞ (pillowJacobian ∘ proj) := by
  have hpos : ∀ p : ℂ × ℂ, 0 < 1 + p.1.re ^ 2 * p.2.re ^ 2 := fun p => by positivity
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ pillowScale :=
    ((contDiff_const.add ((h1.pow 2).mul (h2.pow 2))).sqrt fun p => (hpos p).ne').inv
      fun p => Real.sqrt_ne_zero'.2 (hpos p)
  have hG : ContDiff ℝ ∞ fun p : ℂ × ℂ =>
      4 * Real.pi ^ 2 * pillowScale p ^ 3 * (1 - (p.1.re * p.2.re) ^ 2) :=
    (contDiff_const.mul (hs.pow 3)).mul (contDiff_const.sub ((h1.mul h2).pow 2))
  exact hG.comp contDiff_pillowPhase

/-- The Jacobian of the direction of the pillowcase field does not depend on the third
coordinate. -/
theorem frameDeriv_pillowJacobian_two (q : FlatTorus 3) :
    frameDeriv torusFrame 2 pillowJacobian q = 0 := by
  have hpos : ∀ p : ℂ × ℂ, 0 < 1 + p.1.re ^ 2 * p.2.re ^ 2 := fun p => by positivity
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ pillowScale :=
    ((contDiff_const.add ((h1.pow 2).mul (h2.pow 2))).sqrt fun p => (hpos p).ne').inv
      fun p => Real.sqrt_ne_zero'.2 (hpos p)
  have hG : ContDiff ℝ ∞ fun p : ℂ × ℂ =>
      4 * Real.pi ^ 2 * pillowScale p ^ 3 * (1 - (p.1.re * p.2.re) ^ 2) :=
    (contDiff_const.mul (hs.pow 3)).mul (contDiff_const.sub ((h1.mul h2).pow 2))
  have h := frameDeriv_torusFrame_comp contDiff_one_pillowPhase 2 q
    ((hG.differentiable (by simp)) (pillowPhase q))
  have h0 : frameDeriv torusFrame 2 pillowPhase q = 0 := by
    rw [frameDeriv_pillowPhase]
    simp
  rw [h0, map_zero] at h
  exact h

/-- **Stokes' theorem on the flat three-torus, for one-forms of class `L²_1`.**  Each derivative
along a coordinate field of each component of a one-form of class `L²_1` is integrable with
integral zero. -/
theorem integral_frameSobolevJets_snd_apply_torusFrame
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3)))) (m l : Fin 3) :
    Integrable (fun q => (a.1 q).2 m l) (frameVolume (torusFrame (d := 3))) ∧
      ∫ q, (a.1 q).2 m l ∂frameVolume (torusFrame (d := 3)) = 0 := by
  obtain ⟨h1, h2⟩ := integral_frameSobolevJets_snd_torusFrame
    (frameSobolevJetsMap isLocalFrameOn_torusFrame
      (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a) m
  have hcongr : (fun q => ((frameSobolevJetsMap isLocalFrameOn_torusFrame
      (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a).1 q).2 m)
      =ᵐ[frameVolume (torusFrame (d := 3))] fun q => (a.1 q).2 m l := by
    filter_upwards [frameSobolevJetsMap_ae isLocalFrameOn_torusFrame
      (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a] with q hq
    rw [hq]
    rfl
  exact ⟨h1.congr hcongr, by rw [← integral_congr_ae hcongr]; exact h2⟩

/-- The components, in the coordinate frame of the flat three-torus, of the curvature form
`F_{A₀} / i` of the base gauge field of the spin-c structure of the pillowcase field: the
`i`-th component is the value on the coordinate fields `e (i + 1), e (i + 2)`. -/
def pillowCurvature (x : FlatTorus 3) (i : Fin 3) : ℝ :=
  curvature (isLocalFrameOn_torusFrame (d := 3)) pillowField x 0 0 (i + 1) (i + 2)

/-- The curvature form of the base gauge field of the pillowcase field has the single component
minus the Jacobian of the direction, on the coordinate fields `e 0, e 1`. -/
theorem pillowCurvature_apply (x : FlatTorus 3) (i : Fin 3) :
    pillowCurvature x i = if i = 2 then -pillowJacobian x else 0 := by
  unfold pillowCurvature
  rw [curvature_pillowField]
  by_cases hi : i = 2 <;> simp [hi]

/-- **The curvature of the base gauge field of the pillowcase field is not exact.**  On the flat
three-torus, for the spin-c structure of the pillowcase field, there is a gauge field
`A₀ + i a` with `a` of class `L²_1` and curvature `-s F_{A₀}` exactly when `s = -1`: the integral
of `d a` over the torus vanishes, that of `F_{A₀} (e 0, e 1)`, minus the Jacobian of the
direction, does not. -/
theorem exists_curvature_pillowField_add_mul_iff (s : ℝ) :
    (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i : Fin 3,
        curvature isLocalFrameOn_torusFrame pillowField x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
          + s * pillowCurvature x i = 0) ↔ s = -1 := by
  constructor
  · rintro ⟨a, ha⟩
    have key := integral_frameSobolevJets_snd_apply_torusFrame a
    have h0 : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
        (a.1 q).2 0 1 - (a.1 q).2 1 0 = (1 + s) * pillowJacobian q := by
      filter_upwards [ha] with q hq
      have h1 := hq 2
      rw [curvature_pillowField, pillowCurvature_apply] at h1
      simp only [if_true] at h1
      have e1 : (2 : Fin 3) + 1 = 0 := rfl
      have e2 : (2 : Fin 3) + 2 = 1 := rfl
      rw [e1, e2] at h1
      linarith
    have h2 := integral_congr_ae h0
    rw [integral_sub (key _ _).1 (key _ _).1, (key _ _).2, (key _ _).2, sub_zero,
      integral_const_mul, frameVolume_torusFrame_eq_haar] at h2
    have h3 := integral_pillowJacobian_pos
    rcases mul_eq_zero.1 h2.symm with h | h
    · linarith
    · exact absurd h h3.ne'
  · rintro rfl
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2
      (frameVolume (torusFrame (d := 3)))] with x hx i
    have h1 :
        ((0 : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3)))).1 x) = 0 := hx
    rw [h1]
    simp [pillowCurvature]

/-- The values on the coordinate fields of a multiple of the curvature form of the base gauge
field of the pillowcase field. -/
theorem smul_frameTwoForm_pillowCurvature_apply_succ (t : ℝ) (x : FlatTorus 3) (i : Fin 3) :
    (t • frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) pillowCurvature) x
        ![torusFrame (i + 1) x, torusFrame (i + 2) x] = t * pillowCurvature x i := by
  rw [← frameTwoForm_smul, frameTwoForm_apply_succ]
  rfl

/-- **Multiples of the curvature form as minus a curvature.**  On the flat three-torus, for the
spin-c structure of the pillowcase field, there is a gauge field `A₀ + i a` with `a` of class
`L²_1` and `F_A + i t F = 0`, where `i F = F_{A₀}`, exactly when `t = -1`. -/
theorem exists_curvature_pillowField_add_smul_frameTwoForm_iff (t : ℝ) :
    (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i : Fin 3,
        curvature isLocalFrameOn_torusFrame pillowField x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
          + (t • frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) pillowCurvature) x
            ![torusFrame (i + 1) x, torusFrame (i + 2) x] = 0) ↔ t = -1 := by
  simp only [smul_frameTwoForm_pillowCurvature_apply_succ]
  exact exists_curvature_pillowField_add_mul_iff t

/-- The components in the coordinate frame of the multiples of the curvature form of the base
gauge field of the pillowcase field are of every Sobolev class. -/
theorem memFrameL2Sobolev_smul_frameTwoForm_pillowCurvature (k : ℕ) (t : ℝ) (i j : Fin 3) :
    MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) k fun x =>
      (t • frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) pillowCurvature) x
        ![torusFrame i x, torusFrame j x] := by
  rw [← frameTwoForm_smul]
  refine memFrameL2Sobolev_frameTwoForm _ (fun l => ?_) i j
  simp only [Pi.smul_apply, smul_eq_mul, pillowCurvature_apply]
  by_cases hl : l = 2
  · simp only [hl, if_true]
    exact memFrameL2Sobolev_torusFrame k (f := fun x => t * -pillowJacobian x)
      (contDiff_const.mul (contDiff_pillowJacobian.of_le (by exact_mod_cast le_top)).neg)
  · simp only [hl, if_false, mul_zero]
    exact memFrameL2Sobolev_torusFrame k (f := fun _ => (0 : ℝ)) contDiff_const

/-- The multiples of the curvature form of the base gauge field of the pillowcase field are
closed in the weak sense: the only component, on `e 0, e 1`, is smooth and does not depend on
the third coordinate. -/
theorem integral_sum_frameDeriv_mul_smul_frameTwoForm_pillowCurvature (t : ℝ)
    {w : FlatTorus 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w) (hcs : HasCompactSupport w) :
    Integrable (fun x => ∑ i : Fin 3, frameDeriv torusFrame i w x *
        (t • frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) pillowCurvature) x
          ![torusFrame (i + 1) x, torusFrame (i + 2) x]) (frameVolume (torusFrame (d := 3))) ∧
      ∫ x, ∑ i : Fin 3, frameDeriv torusFrame i w x *
        (t • frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) pillowCurvature) x
          ![torusFrame (i + 1) x, torusFrame (i + 2) x] ∂frameVolume (torusFrame (d := 3)) = 0 := by
  simp only [smul_frameTwoForm_pillowCurvature_apply_succ, pillowCurvature_apply]
  have hJ1 : ContDiff ℝ 1 (pillowJacobian ∘ proj) := contDiff_pillowJacobian.of_le (by simp)
  obtain ⟨-, h2, h3⟩ := isWeakFrameDeriv_torusFrame hJ1 2 w hw hcs
  have hfun : (fun x => ∑ i : Fin 3, frameDeriv torusFrame i w x *
      (t * if i = 2 then -pillowJacobian x else 0)) = fun x => -t *
      ((frameDeriv torusFrame 2 w x +
        frameDivergence (isLocalFrameOn_torusFrame (d := 3)) 2 x * w x) • pillowJacobian x) := by
    funext x
    rw [Fin.sum_univ_three, frameDivergence_torusFrame]
    simp
    ring
  rw [hfun]
  refine ⟨h2.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h4 : ∫ x, w x • frameDeriv torusFrame 2 pillowJacobian x
      ∂frameVolume (torusFrame (d := 3)) = 0 := by
    simp [frameDeriv_pillowJacobian_two]
  rw [h4] at h3
  rw [neg_eq_zero.1 h3.symm, mul_zero]

end SeibergWitten
